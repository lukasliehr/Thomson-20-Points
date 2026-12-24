import T20.CensusCutWord
import T20.GlobalSplit
namespace T20.CensusAssociation
open T20.Hull20 CAP
noncomputable section
def cols24 (g a b : Nat) :=
  frcN (((g >>> a) ^^^ (g >>> b)) &&& (ones 24)) fun d => g ^^^ ((d <<< a) ^^^ (d <<< b))
def rows24 (g a b : Nat) :=
  frcN (((g >>> (24*a)) ^^^ (g >>> (24*b))) &&& 1048575) fun d =>
    g ^^^ ((d <<< (24*a)) ^^^ (d <<< (24*b)))
def transpose (g a b : Nat) := frcN (cols24 g a b) fun t => rows24 t a b

theorem colStripe (w : Nat) (b r c : Vertex) :
    (((w &&& ones 24) <<< b.val).testBit (24*r.val+c.val)) =
    ((c==b) && w.testBit (24*r.val)) := by
  rw [Nat.shiftLeft_and_distrib,Nat.testBit_and,stripe]
  by_cases e : c=b
  · subst c
    simp [Nat.testBit_shiftLeft]
  · rw [show (c==b)=false from beq_eq_false_iff_ne.mpr e]; simp

theorem exchange_bool (f : Vertex → Bool) (a b c : Vertex) :
    (f c ^^ (((c==a) && (f a ^^ f b)) ^^ ((c==b) && (f a ^^ f b)))) = f ((Equiv.swap a b) c) := by
  by_cases ab : a=b
  · subst b; simp
  by_cases ac : c=a
  · subst c; rw [show (a==b)=false from beq_eq_false_iff_ne.mpr ab]
    cases ha : f a <;> cases hb : f b <;> simp [ha,hb]
  by_cases bc : c=b
  · subst c; rw [show (b==a)=false from beq_eq_false_iff_ne.mpr (Ne.symm ab)]
    cases ha : f a <;> cases hb : f b <;> simp [ha,hb]
  rw [show (c==a)=false from beq_eq_false_iff_ne.mpr ac,show (c==b)=false from beq_eq_false_iff_ne.mpr bc,
    Equiv.swap_apply_of_ne_of_ne ac bc]
  simp

theorem cols24_bit (g : Nat) (a b r c : Vertex) :
    laneGraph 24 (cols24 g a.val b.val) r c = laneGraph 24 g r ((Equiv.swap a b) c) := by
  change (cols24 g a.val b.val).testBit (24*r.val+c.val) = _
  simp only [cols24,CAP.frcN,Nat.testBit_xor,colStripe,Nat.testBit_shiftRight,laneGraph]
  simpa only [laneGraph,Nat.add_comm] using exchange_bool (laneGraph 24 g r) a b c

theorem rows24_bit (g : Nat) (a b r c : Vertex) :
    laneGraph 24 (rows24 g a.val b.val) r c = laneGraph 24 g ((Equiv.swap a b) r) c := by
  let d := ((g >>> (24*a.val)) ^^^ (g >>> (24*b.val))) &&& 1048575
  have hd : d < 2^20 := Nat.and_le_right.trans_lt (by decide)
  have e : d.testBit c.val = (laneGraph 24 g a c ^^ laneGraph 24 g b c) := by
    rw [show d = ((g >>> (24*a.val)) ^^^ (g >>> (24*b.val))) &&& (2^20-1) by rfl,
      Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true c.isLt,Bool.and_true,Nat.testBit_xor]
    simp [laneGraph,Nat.testBit_shiftRight,Nat.add_comm]
  change (g ^^^ ((d <<< (24*a.val)) ^^^ (d <<< (24*b.val)))).testBit (24*r.val+c.val) = _
  simp only [Nat.testBit_xor,row_placed d hd,e]
  exact exchange_bool (fun i => laneGraph 24 g i c) a b r

theorem transpose_bit (g : Nat) (a b r c : Vertex) :
    laneGraph 24 (transpose g a.val b.val) r c =
    laneGraph 24 g ((Equiv.swap a b) r) ((Equiv.swap a b) c) :=
  (rows24_bit _ a b r c).trans (cols24_bit _ a b _ c)

def permute : Nat → Nat → Nat → Nat
 | 0, g, _ => g
 | n+1, g, code =>
   let a := vertex n
   let b := vertex (code &&& 31)
   let next := if a.val == b.val then g else transpose g a.val b.val
   frcN next fun z => permute n z (code >>> 5)

theorem permute_sound (n g code : Nat) : Same (laneGraph 24 (permute n g code)) (laneGraph 24 g) := by
  induction n generalizing g code with
  | zero => exact ⟨Equiv.refl _,fun _ _ => rfl⟩
  | succ n ih =>
    unfold permute
    dsimp only [CAP.frcN]
    split
    · exact ih _ _
    · obtain ⟨p,hp⟩ := ih (transpose g (vertex n).val (vertex (code &&& 31)).val) (code >>> 5)
      exact ⟨p.trans (Equiv.swap _ _),fun i j => (hp i j).trans (transpose_bit g _ _ _ _)⟩

end
end T20.CensusAssociation
