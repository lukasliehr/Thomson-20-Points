import T20.CensusPackedCore
import T20.CensusTestCut
namespace T20.PackedCensus
open T20.Hull20 CAP CAP.Enum
open T20.Hull20.Census (Ring Code pos)
noncomputable section

theorem permute_eq (n g code : Nat) :
    permute n g code = CensusAssociation.permute n g code := by
  induction n generalizing g code with
  | zero => rfl
  | succ n ih => exact ih _ _

theorem testCut_eq (g t i n m a k p : Nat) :
    testCut g t i n m a k p = CensusAssociation.testCut g t i n m a k p := by
  exact congrArg (fun x => Nat.beq x t) (permute_eq k (cutWord g i n m a) p)

theorem prefix_spec (p : Nat) (k j : Nat) :
    (prefixBit p k).testBit j = true ↔ ∃ i < k, digit p i = j := by
  induction k with
  | zero => simp [prefixBit]
  | succ k ih =>
    rw [prefixBit,Nat.testBit_or,Bool.or_eq_true,ih,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun ⟨i,hi,he⟩ => ⟨i,by omega,he⟩) (fun he => ⟨k,by omega,he⟩),
      fun ⟨i,hi,he⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (fun lt => Or.inl ⟨_,lt,he⟩)
        (fun eq => Or.inr (eq ▸ he))⟩

theorem prefix_pos (R : Ring) (hp : R.order.valid = true) {k : Nat} (hk : k ≤ 20)
    (z : Vertex) : (prefixBit R.order.fwd k).testBit z.val = Nat.blt (pos R z) k := by
  let f := R.order.perm hp
  have fn (a : Vertex) : (f a).val = digit R.order.fwd a.val := by
    have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Census.allV_sound hp a)).1).1
    change (Census.digit _ a)%20 = _
    rw [Nat.mod_eq_of_lt (Nat.blt_eq.mp h)]
    exact Nat.and_comm _ _
  apply Bool.eq_iff_iff.mpr
  rw [prefix_spec,Nat.blt_eq]
  constructor
  · rintro ⟨i,hi,eq⟩
    let a : Vertex := ⟨i,by omega⟩
    have e : f a = z := Fin.ext ((fn a).trans eq)
    change (f.symm z).val < k
    rwa [←e,f.symm_apply_apply]
  · intro h
    exact ⟨(f.symm z).val,h,(fn _).symm.trans (congrArg Fin.val (f.apply_symm_apply z))⟩

def prefixesValid (R : Ring) (prefixes : Nat) : Bool :=
  allBelow (fun k => Nat.beq (CAP.slot 20 prefixes k) (prefixBit R.order.fwd k)) (R.d+1)

theorem prefix_at {R : Ring} {prefixes : Nat} (h : prefixesValid R prefixes = true)
    {k : Nat} (hk : k ≤ R.d) : CAP.slot 20 prefixes k = prefixBit R.order.fwd k :=
  Nat.eq_of_beq_eq_true ((allBelow_iff _ _).mp h k (by omega))

private theorem arc_bool (s r x : Vertex) (c : Bool) (h : s.val < r.val) :
    (Nat.blt x.val r.val ^^ Nat.blt x.val (s.val+1)) = (Nat.blt s.val x.val && Nat.blt x.val r.val) ∧
    ((Nat.blt x.val (r.val+1) ^^ Nat.blt x.val s.val) || c) = (c || (Nat.ble s.val x.val && Nat.ble x.val r.val)) := by
  revert s r x c h
  decide +kernel

theorem arc_exact {R : Ring} (hp : R.order.valid = true) (hd : R.d ≤ 20)
    {prefixes : Nat} (h : prefixesValid R prefixes = true) {s r : Nat} (hs : s < r) (hr : r < R.d)
    (i z : Vertex) :
    (arcWord prefixes s r i.val).1.testBit z.val = (Nat.blt s (pos R z) && Nat.blt (pos R z) r) ∧
    (arcWord prefixes s r i.val).2.testBit z.val =
      ((z==i) || (Nat.ble s (pos R z) && Nat.ble (pos R z) r)) := by
  simp only [arcWord,Nat.testBit_xor,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]
  rw [prefix_at h (by omega : r ≤ R.d),prefix_at h (by omega : s+1 ≤ R.d),
      prefix_at h (by omega : r+1 ≤ R.d),prefix_at h (by omega : s ≤ R.d)]
  simp only [prefix_pos R hp (by omega : r≤20),prefix_pos R hp (by omega : s+1≤20),
    prefix_pos R hp (by omega : r+1≤20),prefix_pos R hp (by omega : s≤20)]
  have ze : decide (i.val=z.val) = (z==i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq,Fin.val_inj]
    exact eq_comm
  rw [ze]
  exact arc_bool ⟨s,by omega⟩ ⟨r,by omega⟩ ⟨pos R z,(Census.applyCode _ z).isLt⟩ (z==i) hs
end
end T20.PackedCensus
