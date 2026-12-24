import T20.Rank.BulkLinesCover
namespace T20.Rank.Bulk.Block
open FaceControl Finset FaceBanks
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

/-- A block carries its full coefficient bound independently of its sign.
This allows disjoint blocks to be joined before the single mask test. -/
def Witness (n : Nat) (code : ℤ) (p : Prop) : Prop :=
  ∃ v : ℕ → ℤ, code = packed n (fun j => v j + 2^70) ∧
    (∀ j<n, |v j| ≤ 2^69) ∧ ((∀ j<n, 0 ≤ v j) → p)

theorem Witness.finish {n code p} (w : Witness n code p) (ok : FaceControl.mask n code = true) : p :=
  let ⟨_,e,b,q⟩ := w
  q (lower e b ok)

theorem Witness.concat {n m x y p q} (u : Witness n x p) (v : Witness m y q) :
    Witness (n+m) (x + (y <<< (80*n))) (p ∧ q) := by
  obtain ⟨a,hx,h1,pa⟩ := u
  obtain ⟨b,hy,h2,pb⟩ := v
  let w (j : ℕ) := if j<n then a j else b (j-n)
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hx,hy,Int.shiftLeft_eq]
    unfold packed
    rw [sum_range_add,sum_mul]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      simp only [w,if_pos (mem_range.mp hj)]
    · refine sum_congr rfl fun j _ => ?_
      have le : ¬ (n+j<n) := by omega
      simp only [w,if_neg le,Nat.add_sub_cancel_left,Nat.mul_add,pow_add]
      ring
  · intro j hj
    unfold w
    split
    · exact h1 _ (by omega)
    · exact h2 _ (by omega)
  · intro nonnegative
    exact ⟨pa (fun j hj => by simpa only [w,if_pos hj] using nonnegative j (by omega)),
      pb (fun j hj => by
        simpa only [w,if_neg (show ¬(n+j<n) by omega),Nat.add_sub_cancel_left] using
          nonnegative (n+j) (by omega))⟩

def allAt (d : Part) (z : Col → ℤ) (w : Nat) :=
  ∀ i, i < bins d → Tile.checkLine (knotAt d i) z (Sliced.field (row w d) i) = true

theorem witness_at (d : Part) (w : ℕ) (z : Col → ℤ)
    (h : Scatter.smallRow (row w d) = true) (mag : (∑ k, |z k|) ≤ 12*2^28) :
    Witness (rows d) (full d z (Sliced.field (row w d))) (allAt d z w) := by
  let r := row w d
  let L := Sliced.field r
  have cap := length d
  have entries (q : Fin (bins d)) (b : Bool) : |L q.val b| ≤ 2^45 := by
    have inc : b.toNat ≤ 1 := by cases b <;> decide
    let j : Fin 128 := ⟨2*q.val+b.toNat,by omega⟩
    have e := Scatter.valid_slot r j h
    change |FaceQueue.signed64 (Scatter.field64 r b q.val)| ≤ 2^45 at e
    rw [Scatter.field_eq] at e
    exact e
  refine ⟨actual d z L, packed_full d z L, actual_bound d z L mag entries, ?_⟩
  intro positive i hi
  apply decide_eq_true
  intro k
  let j := 7*i+k.val
  have v := positive j (by dsimp [j,rows];omega)
  have div : j/7=i := by dsimp [j];omega
  have md : j%7=k.val := by dsimp [j];omega
  have m : Fin.ofNat 7 k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  have c : ((6-k.val:Nat):ℤ) = 6-(k.val:ℤ) := by omega
  simp only [actual,mix,sample,div,md,m,c,loss] at v
  change ((6-(k.val:ℤ))*L i false+k.val*L i true)*262144 ≤ 6*Tile.lineNumerator (knotAt d i) k z
  unfold Tile.lineNumerator
  linarith only [v]
structure Strip where
  len : Nat
  coefficients : Col → ℤ
  unitWord : ℤ
  bot : ℤ
  top : ℤ

def Strip.weight (s : Strip) (z : Col → ℤ) :=
  2^70*s.unitWord + 6*((∑ k,z k*s.coefficients k)-loss z*s.unitWord) -
    262144*(low7*s.bot+high7*s.top)

def Strip.link (a b : Strip) : Strip where
  len := a.len+b.len
  coefficients k := a.coefficients k + (b.coefficients k <<< (80*a.len))
  unitWord := a.unitWord + (b.unitWord <<< (80*a.len))
  bot := a.bot + (b.bot <<< (80*a.len))
  top := a.top + (b.top <<< (80*a.len))

theorem Strip.weight_link (a b z) :
    (Strip.link a b).weight z = a.weight z + (b.weight z <<< (80*a.len)) := by
  simp only [Strip.link,Strip.weight,Int.shiftLeft_eq,mul_add,← mul_assoc,
    Finset.sum_add_distrib,← Finset.sum_mul]
  ring

def Single (w : ℕ) (d : Part) : Strip where
  len := rows d
  coefficients := constants d
  unitWord := flags d
  bot := Aligned.packed (row w d) false
  top := Aligned.packed (row w d) true

theorem Single.weight (w d z) :
    (Single w d).weight z = full d z (Sliced.field (row w d)) := by
  have hi : row w d < 2^(128*bins d) := Scatter.row_limit _ _ _
  simp only [Single,Strip.weight,Aligned.packed_eq,Scatter.packed _ _ (length d) hi,
    full,FaceControl.lineWord]

theorem combine {a b : Strip} {p q : Prop} {z : Col → ℤ}
    (u : Witness a.len (a.weight z) p) (v : Witness b.len (b.weight z) q) :
    Witness (a.link b).len ((a.link b).weight z) (p ∧ q) := by
  rw [Strip.weight_link]
  exact u.concat v

theorem single_ok {w d z} (ok : Scatter.smallRow (row w d) = true)
    (mag : (∑ k, |z k|) ≤ 12*2^28) :
    Witness (Single w d).len ((Single w d).weight z) (allAt d z w) := by
  rw [Single.weight]
  exact witness_at d w z ok mag

def shortStrip (w) := ((Single w 0).link (Single w 1)).link ((Single w 2).link (Single w 3))
def longStrip (w) := (shortStrip w).link ((Single w 4).link (Single w 5))

#print axioms combine
#print axioms witness_at
end
end T20.Rank.Bulk.Block
