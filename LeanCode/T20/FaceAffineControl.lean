import T20.FaceAffineSigned
import T20.FaceAffineSignBound
namespace T20.FaceBanks.Scatter
open FaceTile Routing Finset
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl
theorem row_sound (s : Seed) (lines : Nat) (f : Fin 36) (a : Axis) (d : Fin 4) (z : Fin 11 → ℤ)
    (h : let n := 8 <<< d.val
         test d z (bytes lines (16*Sliced.arm s f a n) (16*n))=true) :
    FaceBanks.check d z (FaceSparse.endpoint s lines f a (8 <<< d.val))=true := by
  let n := 8 <<< d.val
  let row := bytes lines (16*Sliced.arm s f a n) (16*n)
  have sz : (bank d).bins=n := by fin_cases d <;> rfl
  have cap : n≤64 := by fin_cases d <;> decide
  change test d z row=true at h
  simp only [test,Bool.and_eq_true_iff,FaceGuarded.product_eq,Pair.forceInt_eq] at h
  have entry (q : Nat) (hq : q<n) (b : Bool) : |FaceSparse.endpoint s lines f a n q b|≤2^45 := by
    have inc : b.toNat≤1 := by cases b <;> decide
    let j : Fin 128 := ⟨2*q+b.toNat,by omega⟩
    have e := valid_slot row j h.1.2
    change |FaceQueue.signed64 (field64 row b q)|≤2^45 at e
    rw [field_eq] at e
    rwa [Sliced.field_eq _ _ _ _ _ _ _ hq] at e
  have projection (b : Bool) : pack row b=ep n (FaceSparse.endpoint s lines f a n) b := by
    rw [packed _ _ cap (row_limit ..)]
    simp only [FaceControl.endpoints,ep,FaceEnum.sumNat_spec,Int.shiftLeft_eq]
    apply sum_congr rfl;intro q hq
    rw [Sliced.field_eq _ _ _ _ _ _ _ (mem_range.mp hq)]
  simp only [FaceBanks.check,sz,Bool.and_eq_true_iff,Pair.forceInt_eq]
  refine ⟨⟨h.1.1,(CAP.Enum.allBelow_iff _ _).mpr ?_⟩,?_⟩
  · intro q hq
    apply Bool.and_eq_true_iff.mpr
    constructor <;> apply decide_eq_true
    · have ok := entry q hq false;rw [Int.abs_eq_natAbs] at ok;exact_mod_cast ok
    · have ok := entry q hq true;rw [Int.abs_eq_natAbs] at ok;exact_mod_cast ok
  · simpa only [projection] using h.2
theorem accepted (p i) (h : leaf p i=true) : FaceEnum.all (perLeaf p i)=true := by
  apply (FaceEnum.all_spec _).mpr;intro d
  simp only [leaf,frcE,freeze_eq,FaceEnum.all_spec] at h
  simp only [perLeaf,frcE]
  split
  · rfl
  · rename_i active
    apply (FaceEnum.all_spec _).mpr;intro f;unfold perFace
    apply (FaceEnum.all_spec _).mpr;intro a
    rw [freeze_eq]
    exact row_sound _ _ _ _ _ _ (by simpa only [if_neg active] using h f a d)
#print axioms accepted
end
end T20.FaceBanks.Scatter
