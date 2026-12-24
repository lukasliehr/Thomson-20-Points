import T20.FacePilotData
import T20.GridSupport
import Mathlib.Tactic
namespace T20.Support8
noncomputable section
open scoped BigOperators
abbrev C := Fin 8
abbrev Axis := Fin 3
abbrev Node := Fin 9
def knots : Fin 9 → ℚ := ![273608/1000000,349304/1000000,0.425,0.4925,0.56,0.6175,0.675,0.7265,0.778]
def low (a : C) : ℚ := knots a.castSucc
def high (a : C) : ℚ := knots a.succ
def errQ (a b c : C) : ℚ := ((high a-low a)^2 + (high b-low b)^2 + (high c-low c)^2)/4
def readI32 (n off : ℕ) : ℤ :=
  let v : Nat := (n >>> (32*off)) &&& (2^32-1)
  if v < 2^31 then v else (v:ℤ)-2^32
def S := 16777216
def q : ℚ := 2*(805/1000)^2/(1-(805/1000)^2)
def rnode (i j k : Node) := readI32 (FacePilot.Data.node i) ((j.val*9+k.val)*16+3)
def err (i j k : C) := readI32 (FacePilot.Data.err i) ((j.val*8+k.val)*19)
def supportQ (x y z : ℚ) := 1-x^2-y^2-z^2+2*x*y*z-q*(1-x)*(1-y)*(1-z)
def nodePass (i j k : Node) : Prop := supportQ (knots i) (knots j) (knots k) ≤ (rnode i j k : ℚ)/S
instance (i j k) : Decidable (nodePass i j k) := by unfold nodePass; infer_instance
def subnode (a : C) (t : Bool) : Node := if t then a.succ else a.castSucc
def nodeAt (i j k c : C) := rnode (subnode i (c.val.testBit 0)) (subnode j (c.val.testBit 1)) (subnode k (c.val.testBit 2))
def weak (i j k : C) : Prop := (i.val<2 ∧ j.val<2) ∨ (i.val<2 ∧ k.val<2) ∨ (j.val<2 ∧ k.val<2)
instance (i j k) : Decidable (weak i j k) := by unfold weak; infer_instance
def cellPass (i j k : C) : Prop :=
  if err i j k < 0 then weak i j k ∨ ∀ c : C, (nodeAt i j k c : ℚ)/S+errQ i j k < 0
  else errQ i j k ≤ (err i j k:ℚ)/S
instance (i j k) : Decidable (cellPass i j k) := by unfold cellPass; infer_instance

theorem vertex_real {i j k : Node} (h : nodePass i j k) :
    GridSupport.support (q:ℝ) (knots i) (knots j) (knots k) ≤ (rnode i j k:ℝ)/S := by
  change supportQ _ _ _ ≤ _ at h
  have hh := (Rat.cast_le (K := ℝ)).mpr h
  simpa only [supportQ,GridSupport.support,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast] using hh
end
end T20.Support8
