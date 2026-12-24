import T20.Chamber.MoveMargins
import T20.Rank.Incidence
namespace T20.Chamber.Move
open Finset CaseGeometry Routing FaceBinning FaceQueue
noncomputable section
def mask (g : Fin 2) := matrix g
def maskFor (r : Id) := mask (kind r)
def fileFor (r : Id) := r
def graphId (r : Id) := kind r
def tape := fileSlice% "work/chamber/move/mesh.bin" 0 17080
def edgeWords (g : Fin 2) := bytes tape (108*g.val) 108
def left (g : Fin 2) (e : Fin 54) : Label := Fin.ofNat 20 (bytes (edgeWords g) (2*e.val) 1)
def right (g : Fin 2) (e : Fin 54) : Label := Fin.ofNat 20 (bytes (edgeWords g) (2*e.val+1) 1)
def sides := bytes tape 648 216
def inverseEdges := bytes tape 864 216
def inverseCorners := bytes tape 1080 16000
namespace Access
def u8 (w i : ℕ) := bytes w i 1
def edgeNo (g : Fin 2) (f a : ℕ) := u8 tape (216+108*g.val+3*f+a)
def vertexNo (g : Fin 2) (f a : ℕ) := u8 tape (432+108*g.val+3*f+a)
end Access
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option Elab.async false
theorem mask_ready : ∀ t : Fin 2, Pair.FitsRows (mask t) ∧
    (∀ e, left t e < right t e ∧ adjacent (mask t) (left t e) (right t e) = true) ∧
    ∀ i j : Label, i < j → (adjacent (mask t) i j = true ↔ ∃ e,left t e=i ∧ right t e=j) := by
  unfold Pair.FitsRows
  decide +kernel

def edges (t : Fin 2) : EdgeList (mask t) :=
  ⟨left t,right t,fun e => ((mask_ready t).2.1 e).1,fun e => ((mask_ready t).2.1 e).2⟩


#print axioms mask_ready
end
end T20.Chamber.Move
