import T20.FaceLocalPrice
import T20.FaceSparsePlane
import CAP.Enum.Sound
namespace T20.FaceRoute
open FaceGraph FaceBinning Routing FaceQueue
noncomputable section
def nonnegative (s : FaceTile.Seed) := FaceTile.seedCode s<4 ||
    CAP.Enum.allHigh (FaceTile.seedDegree s+2) 216 ((s.root >>> 16) >>> (736*(FaceTile.seedDegree s+2)))
private theorem slot_cap (v w j : Nat) : FacePilot.slot v w j=CAP.slot w v j := by
  rw [FacePilot.slot,CAP.slot_eq,Nat.shiftRight_eq_div_pow,Nat.mul_comm j w]
theorem lambda_nonnegative (s : FaceTile.Seed) (ok : nonnegative s=true) (e : E) (k : Fin 4) :
    0≤FaceTile.weight s (736+4*e.val+k.val) := by
  let w := FaceTile.seedDegree s+2
  let z := s.root >>> 16
  let i := 4*e.val+k.val
  have small : i<216 := by dsimp [i];omega
  simp only [nonnegative,Bool.or_eq_true_iff,decide_eq_true_eq] at ok
  by_cases omitted : FaceTile.seedCode s<4
  · simp only [FaceTile.weight,if_pos omitted,if_pos (by omega : 736 ≤ 736+4*e.val+k.val)];decide
  · have h := CAP.Enum.allHigh_sound w 216 (z >>> (736*w)) (by dsimp [w];omega) (ok.resolve_left omitted) i small
    have shift : CAP.slot w (z >>> (736*w)) i=CAP.slot w z (736+i) := by
      rw [CAP.slot_eq,CAP.slot_eq,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,←pow_add];congr 3;ring
    rw [shift] at h
    have hn : 0≤(FacePilot.slot z w (736+i):ℤ)-(2:ℤ)^(w-1) := by rw [slot_cap];exact sub_nonneg.mpr (by exact_mod_cast h)
    simp only [FaceTile.weight,if_neg omitted,if_neg (by omega : ¬952≤736+4*e.val+k.val)]
    apply mul_nonneg _ (by positivity)
    simpa only [Nat.add_assoc] using hn

def layerBank : Level → FaceControl.Bank := ![FaceControl.bank8,FaceControl.bank16,FaceControl.bank32,FaceControl.bank64]
theorem bankSource (v : Level) : FaceControl.Bound (layerBank v) := by fin_cases v <;> first
  | exact FaceControl.data8
  | exact FaceControl.data16
  | exact FaceControl.data32
  | exact FaceControl.data64
theorem bankSize (v : Level) : (layerBank v).bins=4*sub v ∧ (layerBank v).first=4*sub v-8 := by fin_cases v <;> decide
def lineCheck (s : FaceTile.Seed) (ls : Nat) (f : Facet) (v : Level) := FaceEnum.all (fun a : Axis =>
  FaceTile.freeze (fun k : Fin 11 => FaceTile.originals s f a k.val) (fun z => FaceControl.check (layerBank v) z
    (fun q hi => FaceSparse.endpoint s ls f a (4*sub v) q hi)))
private theorem frc_factors (s ls f v) (h : lineCheck s ls f v=true) (a : Axis) :
    FaceControl.check (layerBank v) (fun k : Fin 11 => FaceTile.originals s f a k.val)
      (fun q hi => FaceSparse.endpoint s ls f a (4*sub v) q hi)=true := by simpa only [FaceTile.freeze_eq] using (FaceEnum.all_spec _).mp h a
private theorem tile_index (c : LocalCase) (f : Facet) (v : Level) (a : Axis) :
    8*FacePlan.origin (tilePos c f v) a+(FaceTile.index (lane c f v) a).val=axisBin (certified c) c.hull f v a := by
  have e := FacePlan.coordinate_on (certified c) c.hull f v a;dsimp only at e
  rw [(pos_real c f v).1,(pos_real c f v).2] at e
  simpa only [FaceTile.cubeIndex,FacePlan.origin,Nat.mul_comm _ 8] using e

theorem aligned_of_check (c : LocalCase) (lines : Nat) (f : Facet) (v : Level)
    (positive : nonnegative (rawSeed c)=true) (valid : lineCheck (rawSeed c) lines f v=true) :
    Aligned c f v (FaceSparse.physicalFace (rawSeed c) lines (minimum c f) f (4*sub v) (tilePos c f v)) := by
  constructor
  · rfl
  · intro a; simp only [FaceSparse.physicalFace,face_vertices,cornerV]
  · intro k
    let a := Fin.ofNat 3 (k.val/4)
    let r := Fin.ofNat 4 (k.val%4)
    have eq : a.val=k.val/4 := Nat.mod_eq_of_lt (by have := k.isLt;omega)
    have er : (FaceTile.edgeId (rawSeed c) f (k.val/4)) = (eAt c f a).val := by simpa only [eq,eAt] using face_edge c f a
    have r0 : r.val=k.val%4 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    have pos := lambda_nonnegative (rawSeed c) positive (eAt c f a) r
    rw [r0] at pos
    change FaceTile.weight (rawSeed c) (736+4*FaceTile.edgeId (rawSeed c) f (k.val/4)+k.val%4) = max 0 (FaceTile.weight (rawSeed c) (736+4*(eAt c f a).val+k.val%4))
    rw [er,max_eq_right pos]
  · intro a j
    let x := axisBin (certified c) c.hull f v a
    let q : Fin (layerBank v).bins := ⟨x,by rw [(bankSize v).1];exact (grids v _).1⟩
    have bound := FaceControl.controls _ (bankSource v) _ _ (frc_factors _ _ _ _ valid a) q j
    rw [(bankSize v).2] at bound
    have zEq : zVal c f a=(fun k : Fin 11 => FaceTile.originals (rawSeed c) f a k.val) := rfl
    simpa only [FaceSparse.physicalFace,tile_index,edgeKnot,zEq,FaceEdge.stored,q,x] using bound
#print axioms aligned_of_check
end
end T20.FaceRoute
