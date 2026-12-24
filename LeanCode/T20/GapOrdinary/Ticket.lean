import T20.GapOrdinary.Trilinear

namespace T20.GapOrdinary.Boxes
open CAP CAP.Bernstein Bern Bern.Sorted
noncomputable section

inductive Ticket where
  | outside
  | scalar (p q : ℕ)
  | raised (p word : ℕ)
  | split (axis : ℕ) (low high : Ticket)

def check (P : Params) : Ticket → Region → ℕ → ℕ → Bool
  | .outside, s, _, _ => decide (¬allowed s)
  | .scalar p q, _, X, Y => activeLeaf P p q X Y
  | .raised p word, _, X, Y =>
      Nat.ble 1 p && Raise.test P (fun _ => p) (slot 64 word) X Y
  | .split a l r, s, X, Y =>
      check P l (step s a 0) (child P a 0 X) (child P a 0 Y) &&
      check P r (step s a 1) (child P a 1 X) (child P a 1 Y)

theorem sound {P : Params} (hp : Pre P) (t : Ticket) (s : Region) (X Y : ℕ)
    (h : check P t s X Y = true) : SafeAt P s X Y := by
  induction t generalizing s X Y with
  | outside => exact Boxes.empty (of_decide_eq_true h)
  | scalar p q => exact Boxes.keep (active_valid_safe P hp (.leaf p q) X Y h)
  | raised p word =>
    exact
      let c := Bool.and_eq_true_iff.mp h
      Raise.safe (q:=slot 64 word) hp (Nat.le_of_ble_eq_true c.1) c.2
  | split a l r ih jh =>
    exact
      let c := Bool.and_eq_true_iff.mp h
      Boxes.join hp a (ih _ _ _ c.1) (jh _ _ _ c.2)

theorem restore {P : Params} {s : Region} {x y a b : ℕ} (hx : a=x) (hy : b=y)
    (h : SafeAt P s a b) : SafeAt P s x y :=
  hx ▸ hy ▸ h

#print axioms sound
end
end T20.GapOrdinary.Boxes
