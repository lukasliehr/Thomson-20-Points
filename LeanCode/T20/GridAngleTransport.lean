import T20.GridAngleCanonical
import T20.FaceBinning
namespace T20.GridAngle
noncomputable section

def lift32 (i : Fin 33) : Fin 65 := ⟨2*i.val,by have := i.isLt; omega⟩
theorem knot32 (i : Fin 33) : knot 16 (lift32 i).val = knot 8 i.val := by
  have q : ∀ i : Fin 33, FaceBinning.qk 16 (lift32 i).val=FaceBinning.qk 8 i.val := by decide +kernel
  simp only [←FaceBinning.grid_real,q]
theorem transported32 (i j k : Fin 33) :
    physical 16 (lift32 i).val (lift32 j).val (lift32 k).val = physical 8 i.val j.val k.val := by
  simp only [physical,knot32]

theorem fromLinked {m z : ℕ} (bank : ℕ → ℕ → ℕ) (r : Fin (4*m+1) → ℕ → ℕ)
    (lift : Fin (4*m+1) → Fin 65) (index : ∀ i : Fin (4*m+1), (lift i).val = z*i.val)
    (same : ∀ i j k, physical 16 (lift i).val (lift j).val (lift k).val = physical m i.val j.val k.val)
    (bound : ∀ i j k : Fin 65, Bound (canonical bank i.val j.val k.val) (physical 16 i.val j.val k.val))
    (links : ∀ i j : Fin (4*m+1), linkedRow bank m z i.val j.val (r i j.val)=true) (i j k : Fin (4*m+1)) :
    actualBounds m i.val j.val k.val (r i j.val) := by
  have w := readLink (links i j) k.isLt
  have q (a b c : Fin (4*m+1)) : Bound (canonical bank (z*a.val) (z*b.val) (z*c.val)) (physical m a.val b.val c.val) := by
    have e := bound (lift a) (lift b) (lift c)
    rw [same] at e
    simpa only [index] using e
  change Bound _ _ ∧ Bound _ _ ∧ Bound _ _
  rw [w.1,w.2.1,w.2.2]
  exact ⟨q i j k,q j k i,q k i j⟩
#print axioms fromLinked
end
end T20.GridAngle
