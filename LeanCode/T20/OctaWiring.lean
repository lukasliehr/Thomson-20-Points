import T20.OctaShapeLabels
import T20.OctaAccounting
namespace T20.Octa.Shapes
open Accounting
noncomputable section
set_option maxRecDepth 20000

def faceAxis (t : Fin 1140) (r : Fin 96) :=
  let z := sourceEdgeLabels r
  if axisPair t 0 = (z.1,z.2.1) then 0 else if axisPair t 1 = (z.1,z.2.1) then 1 else 2
def expected (t : Fin 1140) : List (Nat × Nat) := (List.range 96).flatMap fun n =>
  let r := Fin.ofNat 96 n
  (if triangleOf r false = t then [(n,faceAxis t r)] else []) ++
  (if triangleOf r true = t then [(n,faceAxis t r)] else [])

def incident (t : Fin 1140) (u : Nat × Nat) : Prop :=
  let r := Fin.ofNat 96 u.1
  let (i,j,k,l) := sourceEdgeLabels r
  let a := invAxis t u.2
  let side := triangleOf r false ≠ t
  let z := if side then l else k
  u.1<96 ∧ u.2<3 ∧ a<3 ∧ e t a = (i,j) ∧ triangleOf r false ≠ triangleOf r true ∧
    (triangleOf r false=t ∨ triangleOf r true=t) ∧
    ((e t ((a+1)%3) = ordPair i z ∧ e t ((a+2)%3) = ordPair j z) ∨
     (e t ((a+1)%3) = ordPair j z ∧ e t ((a+2)%3) = ordPair i z))
instance (t u) : Decidable (incident t u) := by unfold incident; dsimp only; infer_instance

def wiring (t : Fin 1140) : Prop :=
  [axis t 0,axis t 1,axis t 2].Perm [0,1,2] ∧
  (∀ a : Fin 3, sourceAxis t a < 3 ∧ axis t a <3) ∧
  ((sortedAttachments[t.val]!).Perm (expected t)) ∧
  ∀ u ∈ sortedAttachments[t.val]!, incident t u
instance (t) : Decidable (wiring t) := by unfold wiring; infer_instance

end
end T20.Octa.Shapes
