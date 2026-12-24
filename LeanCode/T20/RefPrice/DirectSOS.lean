import T20.RefPrice.Preferred
namespace T20.ReferenceStage.Price.Direct
open T20.Separation.Poly CAP CAP.Bernstein
noncomputable section
def verify (P : Params) (data c : ℕ) (e : Expr) :=
  Nat.ble 1 P.V && dataOk P data &&
    (Nat.blt (total e) P.n.succ ||
      (Nat.blt (degree 0 e) P.n.succ && Nat.blt (degree 1 e) P.n.succ &&
      Nat.blt (degree 2 e) P.n.succ)) &&
    Nat.blt (Nat.add (mass e) (Nat.mul c (Nat.shiftLeft 1 P.aH))) (Nat.shiftLeft 1 P.V) &&
    decide (signed (kpt P.V P.n.succ) e = (c:ℤ)*((data:ℤ) - (bias P:ℤ)))

theorem checked {P data c e} (h : verify P data c e = true) :
    signedCheck P data c e = true := by
  simp only [verify,Bool.and_eq_true,Bool.or_eq_true_iff,Nat.blt_eq,mass_eq,signed_eq] at h
  simp only [signedCheck,degOK,bitsOK,signedWord,Bool.and_eq_true,Nat.blt_eq,←degree_eq]
  obtain ⟨⟨⟨a,b⟩,m⟩,z⟩ := h
  refine ⟨⟨⟨a,?_⟩,m⟩,z⟩
  rcases b with hit|ok
  · exact ⟨⟨lt_of_le_of_lt (bounded _ _) hit,lt_of_le_of_lt (bounded _ _) hit⟩,
      lt_of_le_of_lt (bounded _ _) hit⟩
  · exact ok

#print axioms checked
end
end T20.ReferenceStage.Price.Direct
