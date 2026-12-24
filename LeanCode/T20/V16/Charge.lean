import T20.V16.Power
import T20.V16.TileJoin
namespace T20.V16
open Real GeometryC12Weights GeometryC12Radials CaseGeometry T20.Inner
open scoped RealInnerProductSpace
noncomputable section

theorem charge_major {t x y : ℝ} (ht : t∈Set.Icc (0.2736:ℝ) 0.778)
    (hx : x∈Set.Icc (0.2736:ℝ) 0.778) (hy : y∈Set.Icc (0.2736:ℝ) 0.778)
    (hc : |chi t x y|≤1) : tiltPart t x y ≤ charge t x y := by
  have a := (abs_le.mp (power_error 1 approx1 hx hy hc (reciprocal1 hx) (reciprocal1 hy))).2
  have b := (abs_le.mp (power_error 3 approx3 hx hy hc (reciprocal3 hx) (reciprocal3 hy))).1
  have c := (abs_le.mp (power_error 5 approx5 hx hy hc (reciprocal5 hx) (reciprocal5 hy))).2
  have d := (abs_le.mp (power_error 7 approx7 hx hy hc (reciprocal7 hx) (reciprocal7 hy))).1
  rw [pow_one] at a
  let z := (0.778-t)/(0.778-0.2736)
  have hz : z∈Set.Icc (0:ℝ) 1 := by
    exact ⟨div_nonneg (sub_nonneg.mpr ht.2) (by norm_num),
      (div_le_one (by norm_num : (0:ℝ)<0.778-0.2736)).mpr (by linarith only [ht.1])⟩
  have bank := delaunay hz
  dsimp only [tiltPart,charge,edgeF]
  exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [a]) bank.1)
    (mul_le_mul_of_nonneg_left (by linarith only [a,b,c,d]) bank.2.1)

def fullCharge (t x y : ℝ) :=
  defect 0.798 t x y * faceWeight t x y + charge t x y + charge x t y + charge y t x

theorem pieces {a b c : V} (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1)
    (ht : ⟪a,b⟫∈Set.Icc (0.2736:ℝ) 0.778)
    (hx : ⟪a,c⟫∈Set.Icc (0.2736:ℝ) 0.778)
    (hy : ⟪b,c⟫∈Set.Icc (0.2736:ℝ) 0.778) :
    let t := ⟪a,b⟫
    let x := ⟪a,c⟫
    let y := ⟪b,c⟫
    piece t x y + piece x t y + piece y t x ≤ fullCharge t x y := by
  intro t x y
  have lt : ⟪a,b⟫<1 := ht.2.trans_lt (by norm_num)
  have lx : ⟪a,c⟫<1 := hx.2.trans_lt (by norm_num)
  have ly : ⟪b,c⟫<1 := hy.2.trans_lt (by norm_num)
  have rt : tiltPart t x y ≤ charge t x y := charge_major ht hx hy (chi_abs ha hb hc lx ly)
  have rx : tiltPart x t y ≤ charge x t y :=
    charge_major hx ht hy (by dsimp only [y]; rw [real_inner_comm c b];exact chi_abs ha hc hb lt (by rw [real_inner_comm b c];exact ly))
  have ry : tiltPart y t x ≤ charge y t x :=
    charge_major hy ht hx (by dsimp only [t,x]; rw [real_inner_comm b a,real_inner_comm c a];exact chi_abs hb hc ha (by rw [real_inner_comm a b];exact lt) (by rw [real_inner_comm a c];exact lx))
  rw [piece,piece,piece,face_flip x t y,←face_turn t x y,face_turn y t x]
  unfold fullCharge facePart
  linarith only [rt,rx,ry]

#print axioms charge_major
#print axioms pieces
end
end T20.V16
