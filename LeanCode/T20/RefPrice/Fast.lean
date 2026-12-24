import T20.RefPrice.Fold
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)

def reduced (W : Certificate) (s : T) (ρ : A → A) : List SOS.Word → R
  | [] => R.nat 0
  | b::bs => mult W s ρ b.form.w * compressed b ρ + reduced W s ρ bs


theorem reduced_at (W : Certificate) (Y : Config) (s : T) (ρ : A → A)
    (bs : List SOS.Word) : value W Y s (reduced W s ρ bs) =
    value W Y s (payments W s ρ bs) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have a := same_value W Y s b ρ
    unfold value at ih a ⊢
    rw [reduced,payments,R.val_add,R.val_add,R.val_mul,R.val_mul,a,ih]

def residual (W : Certificate) (D : Matrices) (B : Bank) (E : T → R) (s : T) (b : Packet) :=
  before W D B s - term s (W.line s) - E s - reduced W s b.rot b.blocks

def quick (W : Certificate) (D : Matrices) (B : Bank) (E : T → R)
    (s : T) (b : Packet) (n bits : ℕ) :=
  aligned s (W.line s) && allowed s b.blocks &&
    Separation.Poly.signedCheck (cube n bits) 0 0 (residual W D B E s b).num

def QuickTriple (W : Certificate) (D : Matrices) (B : Bank) (E : T → R) (s : T) :=
  ∃ b n bits, quick W D B E s b n bits = true

theorem short_objective {t : Task} {W : Certificate} {D : Matrices} {B : Bank} {E : T → R}
    (bound : Fits t W) (bank : B.Valid D) (cost : ledger t W D)
    (two : pairs t W D) (give : Shared t W E)
    (three : ∀ s,QuickTriple W D B E s) : Witness t := by
  refine ⟨W,D,bound,cost,two,?_⟩
  intro Y hy hull box
  let Z := relabel Y
  have localLe (s : T) : W.piece Z s + value W Z s (E s) ≤ (D.factors W Z).three Z s := by
    obtain ⟨b,n,bits,h⟩ := three s
    simp only [quick,Bool.and_eq_true] at h
    have q := T20.Separation.Poly.check_sound (Separation.Poly.signed_sound h.2)
      (arg W Z s 0) (arg W Z s 1) (arg W Z s 2)
    have z : value W Z s (residual W D B E s b) = 0 := by
      rw [value,R.val,q]
      simp
    have sub (x y : R) : value W Z s (x-y) = value W Z s x - value W Z s y := R.val_sub ..
    rw [residual,sub,sub,sub,before_value bank,term_value W Z s h.1.1,reduced_at] at z
    have paid : 0 ≤ value W Z s (payments W s b.rot b.blocks) :=
      payments_ok bound hy hull box b.rot h.1.2
    linarith only [z,paid]
  have all := sum_le_sum (s:=univ) fun s _ => localLe s
  rw [sum_add_distrib] at all
  exact (le_add_of_nonneg_right (give Y hy hull box)).trans all

#print axioms short_objective
end
end T20.ReferenceStage.Price
