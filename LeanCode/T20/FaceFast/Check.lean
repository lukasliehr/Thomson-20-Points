import T20.FaceFast.Small
namespace T20.FaceWide.Fast
open FaceTile FaceSparse
open T20.FaceWide.Algebra Kernel
noncomputable section

def calculate (F : Face) (ls : Axis → Nat) (t : Table) (gs : List Group) :=
  small F ls && CAP.Enum.allList validGroup gs &&
  let w := total (stripe ls 0 false) (stripe ls 1 false) (stripe ls 2 false)
     (stripe ls 0 true) (stripe ls 1 true) (stripe ls 2 true) (F.threshold*unit)
  let z := 16384*w +
    three (fun a => FaceGuarded.product (F.mu a) (if 0<F.mu a then t ⟨a.val,by omega⟩ else t ⟨3+a.val,by omega⟩)) +
    twelve (fun j => FaceGuarded.product (F.lam j) (t ⟨6+j.val,by omega⟩))
  CAP.Enum.allList (fun g => g.mask<2^(step-88) &&
      checkWord (2^88*bigUnit+(g.den:ℤ)*z-FaceGuarded.product g.num (t 18)) (repeated g.mask)) gs

theorem calculate_ok {F : Face} {ls : Axis → Nat} {t : Table} {gs : List Group}
    (h : calculate F ls t gs=true) :
    Kernel.check (patched F ls) t gs=true := by
  obtain ⟨fast,checks⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sm,groups⟩ := Bool.and_eq_true_iff.mp fast
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨small_ok sm,groups⟩,?_⟩
  have v := total_eq (fun a => stripe ls a false) (fun a => stripe ls a true) (F.threshold*unit)
  simp only [Kernel.values,freeze_eq,Pair.forceInt_eq,patched,←stripe_eq]
  dsimp only at checks
  rw [v,three_eq,twelve_eq] at checks
  exact checks

#print axioms calculate_ok
end
end T20.FaceWide.Fast
