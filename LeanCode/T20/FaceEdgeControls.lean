import T20.FaceEdgeData
import T20.FacePilot
import Mathlib.Tactic
namespace T20.FaceEdge
open Finset
def level (x : Nat) := if x<8 then 8 else if x<24 then 16 else if x<56 then 32 else 64
def cell (x : Nat) := if x<8 then x else if x<24 then x-8 else if x<56 then x-24 else x-56
def endp : Nat → ℚ | 0 => 273608/1000000 | 1 => 425/1000 | 2 => 56/100 | 3 => 675/1000 | _ => 778/1000
def knot (n j : Nat) : ℚ := endp (j/(n/4))+(endp (j/(n/4)+1)-endp (j/(n/4)))*(j%(n/4):Nat)/(n/4:Nat)
def left (x : Fin 120) := knot (level x) (cell x)
def right (x : Fin 120) := knot (level x) (cell x+1)
def center (x : Fin 120) := (left x+right x)/2
def root (x : Fin 120) : ℚ := (rootWord x:ℚ)/2^50
def coord (x : Fin 120) (l : Fin 11) (t : ℚ) : ℚ :=
  if l.val=0 then (t-center x)/(1-center x) else if l.val≤6 then t else (2*t-endp 0-endp 4)/(endp 4-endp 0)
def scale (x : Fin 120) (l : Fin 11) : ℚ := if l.val=0 then root x/2 else 1
def powers (l : Fin 11) : Fin 7 → ℚ := (![
  ![1,1/2,3/8,5/16,0,0,0], ![0,-1,0,0,0,0,0], ![1/2,0,-3/2,0,0,0,0],
  ![0,3/2,0,-5/2,0,0,0], ![-3/8,0,30/8,0,-35/8,0,0],
  ![0,-15/8,0,70/8,0,-63/8,0], ![5/16,0,-105/16,0,315/16,0,-231/16],
  ![0,1,0,0,0,0,0], ![-1,0,2,0,0,0,0], ![0,-3,0,4,0,0,0], ![1,0,-8,0,8,0,0]] : Fin 11 → Fin 7 → ℚ) l

def monomial (a b : ℚ) (k j : Nat) : ℚ :=
  ∑ h ∈ range (min k j+1), (Nat.choose k h:ℚ)*a^(k-h)*(b-a)^h*(Nat.choose j h:ℚ)/(Nat.choose 6 h:ℚ)

def exactControl (x : Fin 120) (j : Fin 7) (l : Fin 11) : ℚ :=
  let a := coord x l (left x)
  let b := coord x l (right x)
  scale x l * ∑ k : Fin 7, powers l k * monomial a b k j

noncomputable def stored (x : Fin 120) (j : Fin 7) (l : Fin 11) : ℤ := FacePilot.signed (raw x) 64 (11*j.val+l.val)
def CellFloors (x : Fin 120) : Prop := ∀ (j : Fin 7) (l : Fin 11),
  (stored x j l:ℚ) ≤ 2^26*exactControl x j l ∧ 2^26*exactControl x j l < (stored x j l:ℚ)+1
noncomputable instance (x : Fin 120) : Decidable (CellFloors x) := by unfold CellFloors; infer_instance
end T20.FaceEdge
