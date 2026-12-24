import T20.FaceTileLayer8
import T20.FaceTileLayer16
import T20.FaceTileLayer32
import T20.FaceTileLayer64
import T20.FacePanelMap8
import T20.FacePanelMap16
import T20.FacePanelMap32
import T20.FacePanelMap64
import T20.FaceRouteSelection
namespace T20.FaceSparse
open FaceTile FaceBinning
noncomputable section
def tables : Level → Layer := ![layer8,layer16,layer32,layer64]
def panelMap : Level → Nat → Panel := ![panels8,panels16,panels32,panels64]
structure BankProofs : Prop where
  models : ∀ v,CellEstimate (tables v) v
  columns : ∀ v,∀ x : Fin (1 <<< v.val),∀ k : Fin ((1 <<< v.val)*(1 <<< v.val)),Columns ((panelMap v x).payload k) (original (tables v) (pos (panelMap v x) k))
  live : ∀ v,∀ x y z : Fin (1 <<< v.val),FacePlan.liveTest (tables v) v.val ⟨x.val,y.val,z.val⟩=true
def resources (p : BankProofs) : FaceRoute.Sources where
  data := tables
  model := p.models
  panel := fun v x => panelMap v x.val
  stage v x := by fin_cases v <;> fin_cases x <;> rfl
  startX v x := by fin_cases v <;> fin_cases x <;> rfl
  columns := p.columns
  live := p.live
end
end T20.FaceSparse
