import T20.Chamber.TriSides
namespace T20.Chamber.Price.Tri
open T20.Crossing (R)
open T20.Crossing.Code (sigma sigma_val)
open Finset CaseGeometry TerminalChebyshev Separation.Poly
noncomputable section

variable {N : ℕ} [NeZero N]

def diff (W : Certificate) (D : Matrices) (B : Bank) (E : Fin N → Edge) (t : T) (b : Bundle) :=
  before W D B t - term t (W.line t) - sides W t E N - bundle W t b.ρ b.blocks

def cube (n bits : ℕ) : CAP.Bernstein.Params := ⟨n,bits,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1⟩

def check (r : Chamber.Row) (W : Certificate) (D : Matrices) (B : Bank)
    (E : Fin N → Edge) (t : T) (b : Bundle) (n bits : ℕ) :=
  aligned t (W.line t) && accepts r t b.blocks &&
    signedCheck (cube n bits) 0 0 (diff W D B E t b).num

def Receipt (r : Chamber.Row) (W : Certificate) (D : Matrices) (B : Bank)
    (E : Fin N → Edge) (t : T) := ∃ b n bits, check r W D B E t b n bits = true

theorem sound {r : Chamber.Row} {W : Certificate} {D : Matrices} {B : Bank}
    {E : Fin N → Edge} (rangeOK : W.rangeOK r) (bankOK : B.Valid D)
    (valid : ∀ j,(E j).valid r) (hedge : edgeOK E) (h : ∀ t, Receipt r W D B E t) :
    Triples r W D E := by
  intro Y hy box t
  obtain ⟨b,n,bits,good⟩ := h t
  simp only [check,Bool.and_eq_true] at good
  have p := T20.Separation.Poly.check_sound (signed_sound good.2)
    (arg W Y t 0) (arg W Y t 1) (arg W Y t 2)
  have z : value W Y t (diff W D B E t b) = 0 := by
    rw [value,R.val,p]
    simp
  have s (x y : R) : value W Y t (x-y) = value W Y t x - value W Y t y := R.val_sub ..
  rw [diff,s,s,s,before_value bankOK,term_value W Y t good.1.1,sides_value valid hedge] at z
  linarith only [z,bundle_lower rangeOK hy box b.ρ good.1.2]

theorem edges0 : edgeOK Source0.edges := by unfold edgeOK; decide +kernel
theorem edges1 : edgeOK Source1.edges := by unfold edgeOK; decide +kernel
#print axioms sound
#print axioms edges0
#print axioms edges1
end
end T20.Chamber.Price.Tri
