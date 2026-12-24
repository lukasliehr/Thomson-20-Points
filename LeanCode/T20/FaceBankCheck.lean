import T20.FaceBankConstants
import T20.FaceSparsePlane
namespace T20.FaceBanks
open FaceTile Routing
noncomputable section
def ep (n : Nat) (L : Nat → Bool → ℤ) (v : Bool) := FaceEnum.sumNat (fun j => (L j v) <<< (560*j)) n
private theorem ep_eq (n L v) : ep n L v=FaceControl.endpoints n L v := by simp only [ep,FaceEnum.sumNat_spec,Int.shiftLeft_eq,FaceControl.endpoints]
def check (d : Fin 4) (z : Fin 11 → Int) (L : Nat → Bool → Int) :=
  let n := (bank d).bins
  decide (FaceEnum.sumF (fun k => |z k|) ≤12*(2:ℤ)^28) &&
    CAP.Enum.allBelow (fun q => (L q false).natAbs ≤ 2^45 && (L q true).natAbs ≤2^45) n &&
    Pair.forceInt ((2^70*units d)+6*(FaceEnum.sumF (fun k => z k*columns d k)-
      (6*2^26-FaceEnum.sumF (fun k => min 0 (z k)))*units d)-262144*(FaceRoot.Control.low*ep n L false+FaceRoot.Control.high*ep n L true))
      (fun v => FaceMask.passed v (units d).toNat)
theorem test_eq (d z L) : check d z L=FaceControl.check (bank d) z L := by
  apply Bool.eq_iff_iff.mpr
  simp only [check,FaceControl.check,FaceControl.small,Bool.and_eq_true_iff,decide_eq_true_eq,FaceEnum.sumF_spec,
    CAP.Enum.allBelow_iff,Pair.forceInt_eq,source,FaceRoot.Control.layout.2.2.1,FaceRoot.Control.layout.2.2.2.1,ep_eq,
    FaceControl.fullWord,FaceControl.loss,FaceControl.lineWord,FaceControl.mask]
  constructor
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨⟨a,fun q t => ?_⟩,h⟩
    rw [Int.abs_eq_natAbs];cases t
    · exact_mod_cast (b q.val q.isLt).1
    · exact_mod_cast (b q.val q.isLt).2
  · rintro ⟨⟨a,b⟩,h⟩
    refine ⟨⟨a,fun q hq => ?_⟩,h⟩
    have p := b ⟨q,hq⟩ false;have k := b ⟨q,hq⟩ true
    rw [Int.abs_eq_natAbs] at p k
    exact ⟨by exact_mod_cast p,by exact_mod_cast k⟩
def perFace (s : Seed) (lines : Nat) (f : Fin 36) (d : Fin 4) :=
  FaceEnum.all (fun a : Axis => freeze (fun k : Fin 11 => originals s f a k.val) (fun z =>
    check d z (fun q v => FaceSparse.endpoint s lines f a (8 <<< d.val) q v)))
def perLeaf (p : FaceSparse.Page) (i : Nat) (d : Fin 4) :=
  let s := FaceSparse.seed p i
  if FacePlan.depthFor s.grid < d.val then true else CAP.frcN s.root fun u => CAP.frcN s.topology fun top =>
    CAP.frcN (FaceSparse.leafLines p i) fun lines => FaceEnum.all (perFace {s with root:=u,topology:=top} lines · d)
end
end T20.FaceBanks
