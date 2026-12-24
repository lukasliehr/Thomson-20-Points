import T20.Rank.EdgeData
import T20.FaceEdgeControls
import T20.FaceBinning
namespace T20.Rank.Edge128
open Finset
def left (x : Fin 128) := FaceBinning.qk 32 x.val
def right (x : Fin 128) := FaceBinning.qk 32 (x.val+1)
def center (x : Fin 128) := (left x+right x)/2
def root (x : Fin 128) : ℚ := (rootWord x:ℚ)/2^50
def coord (x : Fin 128) (l : Fin 11) (t : ℚ) : ℚ :=
  if l.val=0 then (t-center x)/(1-center x) else if l.val≤6 then t else (2*t-FaceEdge.endp 0-FaceEdge.endp 4)/(FaceEdge.endp 4-FaceEdge.endp 0)
def scale (x : Fin 128) (l : Fin 11) : ℚ := if l.val=0 then root x/2 else 1
def exactControl (x : Fin 128) (j : Fin 7) (l : Fin 11) : ℚ :=
  scale x l * ∑ k : Fin 7, FaceEdge.powers l k * FaceEdge.monomial (coord x l (left x)) (coord x l (right x)) k.val j.val
noncomputable def stored (x : Fin 128) (j : Fin 7) (l : Fin 11) : ℤ := FacePilot.signed (raw x) 64 (11*j.val+l.val)
def Floors (x : Fin 128) : Prop := ∀ (j : Fin 7) (l : Fin 11), (stored x j l:ℚ) ≤ 2^26*exactControl x j l ∧
   2^26*exactControl x j l < (stored x j l:ℚ)+1
noncomputable instance (x : Fin 128) : Decidable (Floors x) := by unfold Floors; infer_instance
end T20.Rank.Edge128
