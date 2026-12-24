import T20.SepBernLeaf

namespace T20.Bern
open CAP CAP.Bernstein

inductive Cut where
  | leaf (p q : ℕ)
  | split (a : ℕ) (l r : Cut)

/-- Process the same split in both arrays. -/
noncomputable def valid (P : Params) : Cut → ℕ → ℕ → Bool :=
  Cut.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun p q X Y => leafOk P p q X Y)
    (fun a _ _ il ir X Y =>
      il (child P a 0 X) (child P a 0 Y) && ir (child P a 1 X) (child P a 1 Y))

theorem split_safe (P : Params) (hp : Pre P) (a X Y : ℕ)
    (hl : Safe P (child P a 0 X) (child P a 0 Y))
    (hr : Safe P (child P a 1 X) (child P a 1 Y)) : Safe P X Y :=
  fun u v hu hv hx hy =>
    have hx' := descend P hp a _ hu hv hx
    have hy' := descend P hp a _ hu hv hy
    if he : u (min a 2) ≤ v (min a 2) then
      have l := (if_pos he).mp hx'
      hl _ _ hu l.1 l.2 ((if_pos he).mp hy').2
    else
      have r := (if_neg he).mp hx'
      hr _ _ r.1 r.2.1 r.2.2 ((if_neg he).mp hy').2.2

theorem valid_safe (P : Params) (hp : Pre P) : ∀ T X Y, valid P T X Y = true → Safe P X Y :=
  Cut.rec (motive := fun T => ∀ X Y, valid P T X Y = true → Safe P X Y)
    (fun p q X Y h => leaf_sound P hp p q X Y h)
    (fun a l r il ir X Y h =>
      have h₁ : (valid P l (child P a 0 X) (child P a 0 Y) &&
        valid P r (child P a 1 X) (child P a 1 Y)) = true := h
      have h₂ := Bool.and_eq_true_iff.mp h₁
      split_safe P hp a X Y (il _ _ h₂.1) (ir _ _ h₂.2))

noncomputable def check (P : Params) (X Y : ℕ) (t : Cut) : Bool :=
  rootOk P X && rootOk P Y && valid P t (rootX P X) (rootX P Y)

end T20.Bern

