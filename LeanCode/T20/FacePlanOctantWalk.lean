import T20.FaceOctantNetwork
import T20.FacePlanEnum
namespace T20.FacePlan.OctantWalk
open FaceTile Routing
noncomputable section
def netChild (x : Nat) (o : Fin 8) := if blank x o then 0 else Octants.child x o
theorem net_eq (x o) : netChild x o=fastChild x o := by simp only [netChild,fastChild,Octants.child_eq]
def walkTiles (x : Input) (cuts : Cuts) : Nat → Nat → Position → Nat → Bool
  | 0,d,p,need => if need=0 then true else
    CAP.frcN (fastAllow (x.valid d p) cuts (8 <<< d) p &&& need) fun req =>
      req==0 || (req &&& (x.tile d p).priceMask == req)
  | fuel+1,d,p,need => if need=0 then true else
    CAP.frcN (fastAllow (x.valid d p) cuts (8 <<< d) p &&& need) fun actual =>
    actual==0 || CAP.frcN ((x.tile d p).splitMask &&& actual) fun split =>
        (actual &&& ((x.tile d p).priceMask ||| split) == actual) &&
        (split==0 || CAP.Enum.allBelow (fun o => let c := Fin.ofNat 8 o
          CAP.frcN (netChild split c) (fun n => walkTiles x cuts fuel (d+1) (nextPos p c) n)) 8)
theorem same (x c) (fuel d p need) : walkTiles x c fuel d p need=walkFast x c fuel d p need := by
  induction fuel generalizing d p need with
  | zero => rfl
  | succ k ih => simp only [walkTiles,walkFast,net_eq,ih]
def check (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) :=
  CAP.frcN (faceRecord p i f) fun raw => CAP.frcN (directory p i f) fun dir =>
    fixedCuts (bounds b p i f) (fun cuts => walkTiles (inputs raw dir) cuts (depthFor (bytes p.source.address (126*i+16) 1)) 0 rootPos allCells)
theorem check_eq (b p i f) : check b p i f=passFast b p i f := by simp only [check,passFast,same]
theorem accepted (b p i) (h : FaceEnum.all (check b p i)=true) : FaceEnum.all (pass b p i)=true := by
  apply enum_sound; simpa only [show check b p i=passFast b p i from funext (fun f => check_eq b p i f)] using h
#print axioms accepted
end
end T20.FacePlan.OctantWalk
