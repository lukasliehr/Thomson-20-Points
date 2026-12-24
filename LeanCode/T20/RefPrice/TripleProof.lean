import T20.RefPrice.Support
import T20.RefPrice.ShortTest
namespace T20.ReferenceStage.Price
open TerminalDomain Finset T20.CaseGeometry T20.ReferenceHull T20.Chamber T20.Chamber.Price T20.Marked
noncomputable section

open T20.Chamber.Price.Tri
open T20.Crossing (R)


structure Packet where
  rot : A → A
  blocks : List SOS.Word

def payments (W : Certificate) (s : T) (ρ : A → A) : List SOS.Word → R
  | [] => R.nat 0
  | b::bs => mult W s ρ b.form.w * squarePoly b ρ + payments W s ρ bs

def allowed (s : T) (bs : List SOS.Word) : Bool :=
  bs.all (fun b => b.form.w != 2 || decide (sourceFace s))

theorem payments_ok {t : Task} {W : Certificate} {Y : Config} {s : T}
    (bounds : Fits t W) (hy : admissible Y) (hull : Hull mask0 Y)
    (box : InBox (domain t) (relabel Y)) (ρ : A → A)
    {bs : List SOS.Word} (h : allowed s bs = true) :
    0 ≤ value W (relabel Y) s (payments W s ρ bs) := by
  induction bs with
  | nil => simp [payments,value]
  | cons b bs ih =>
    simp only [allowed,List.all_cons,Bool.and_eq_true] at h
    have h0 : b.form.w=2 → sourceFace s := by
      intro e
      simpa [e] using h.1
    rw [payments,value,R.val_add,R.val_mul]
    refine add_nonneg (mul_nonneg (safe_mult bounds hy hull box ρ h0) ?_) (ih h.2)
    change 0 ≤ value W (relabel Y) s (squarePoly b ρ)
    rw [square_eval]
    exact b.nonnegative ..

def errorTerm (W : Certificate) (D : Matrices) (B : Bank) (E : T → R) (s : T) (b : Packet) :=
  before W D B s - term s (W.line s) - E s - payments W s b.rot b.blocks

def triTest (W : Certificate) (D : Matrices) (B : Bank) (E : T → R)
    (s : T) (b : Packet) (n bits : ℕ) :=
  aligned s (W.line s) && allowed s b.blocks &&
    Separation.Poly.signedCheck (cube n bits) 0 0 (errorTerm W D B E s b).num

def CheckedTriple (W : Certificate) (D : Matrices) (B : Bank) (E : T → R) (s : T) :=
  ∃ b n bits, triTest W D B E s b n bits = true

def Shared (t : Task) (W : Certificate) (E : T → R) :=
  ∀ Y : Config, admissible Y → Hull mask0 Y → InBox (domain t) (relabel Y) →
    0 ≤ ∑ s, value W (relabel Y) s (E s)

theorem objective {t : Task} {W : Certificate} {D : Matrices} {B : Bank} {E : T → R}
    (bound : Fits t W) (bank : B.Valid D) (cost : ledger t W D)
    (two : pairs t W D) (give : Shared t W E)
    (three : ∀ s,CheckedTriple W D B E s) : Witness t := by
  refine ⟨W,D,bound,cost,two,?_⟩
  intro Y hy hull box
  let Z := relabel Y
  have localLe (s : T) : W.piece Z s + value W Z s (E s) ≤ (D.factors W Z).three Z s := by
    obtain ⟨b,n,bits,h⟩ := three s
    simp only [triTest,Bool.and_eq_true] at h
    have q := T20.Separation.Poly.check_sound (Separation.Poly.signed_sound h.2)
      (arg W Z s 0) (arg W Z s 1) (arg W Z s 2)
    have z : value W Z s (errorTerm W D B E s b) = 0 := by
      rw [value,R.val,q]
      simp
    have sub (x y : R) : value W Z s (x-y) = value W Z s x - value W Z s y := R.val_sub ..
    rw [errorTerm,sub,sub,sub,before_value bank,term_value W Z s h.1.1] at z
    have paid : 0 ≤ value W Z s (payments W s b.rot b.blocks) :=
      payments_ok bound hy hull box b.rot h.1.2
    linarith only [z,paid]
  have all := sum_le_sum (s:=univ) fun s _ => localLe s
  rw [sum_add_distrib] at all
  exact (le_add_of_nonneg_right (give Y hy hull box)).trans all

def zeroEdge : T → R := fun _ => R.nat 0

theorem noEdges (t W) : Shared t W zeroEdge := by
  intro Y _ _ _
  simp [zeroEdge,value]

#print axioms objective
end
end T20.ReferenceStage.Price
