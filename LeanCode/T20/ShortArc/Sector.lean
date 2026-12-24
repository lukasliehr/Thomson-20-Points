import T20.ShortArc.Projection
import T20.Common.WideDet
namespace T20.ShortArc
open CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- If U is in the open tangent sector XY at Z, every V is either in that
sector or forms a nonnegative combination with U along a boundary ray. -/
theorem splitRay {U V' X Y Z : V} (hu : ‖U‖=1) (hv : ‖V'‖=1)
    (hx : ‖X‖=1) (hy : ‖Y‖=1) (hz : ‖Z‖=1)
    (indep : sideMap X Y Z ≠ 0)
    (inTest : Clear ⟪X,Y⟫ ⟪X,V'⟫ ⟪Y,V'⟫ ⟪X,Z⟫ ⟪Y,Z⟫ ⟪V',Z⟫)
    (xTest : Clear ⟪U,V'⟫ ⟪U,X⟫ ⟪V',X⟫ ⟪U,Z⟫ ⟪V',Z⟫ ⟪X,Z⟫)
    (yTest : Clear ⟪U,V'⟫ ⟪U,Y⟫ ⟪V',Y⟫ ⟪U,Z⟫ ⟪V',Z⟫ ⟪Y,Z⟫)
    {r s g K : ℝ} (rp : 0 < r) (sp : 0 < s) (kp : 0 < K)
    (eq : r • X + s • Y + g • Z = K • U) : False := by
  let d := sideMap V' Y Z / sideMap X Y Z
  let e := sideMap X V' Z / sideMap X Y Z
  let f := sideMap X Y V' / sideMap X Y Z
  have ev : V' = d • X + e • Y + f • Z := basis_expand X Y Z V' indep
  have inner (nd : 0 ≤ d) (ne : 0 ≤ e) : False :=
    inTest.exclude hx hy hv hz nd ne (by norm_num : (0:ℝ) ≤ 1) (by linarith only [ne])
      (by rw [one_smul];exact ev.symm : d • X + e • Y + f • Z = (1:ℝ) • V')
  rcases le_total (d*s) (r*e) with le|le
  · rcases le_total 0 d with nd|nd
    · exact inner nd (nonneg_of_mul_nonneg_right ((mul_nonneg nd sp.le).trans le) rp)
    · apply yTest.exclude hu hv hy hz (mul_nonneg (neg_nonneg.mpr nd) kp.le)
        rp.le (sub_nonneg.mpr le) (add_pos_of_pos_of_nonneg rp (sub_nonneg.mpr le)) (c:=d*g-r*f)
      rw [mul_smul,←eq,ev]
      module
  · rcases le_total 0 e with ne|ne
    · exact inner (nonneg_of_mul_nonneg_left ((mul_nonneg rp.le ne).trans le) sp) ne
    · apply xTest.exclude hu hv hx hz (mul_nonneg (neg_nonneg.mpr ne) kp.le)
        sp.le (sub_nonneg.mpr le) (add_pos_of_pos_of_nonneg sp (sub_nonneg.mpr le)) (c:=e*g-s*f)
      rw [mul_smul,←eq,ev]
      module
#print axioms splitRay
end
end T20.ShortArc
