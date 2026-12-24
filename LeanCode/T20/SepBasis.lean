import T20.SepHarmonicBase
open scoped RealInnerProductSpace
noncomputable section
namespace T20.Separation

theorem first_planar (x y : V) : ⟪x,y⟫ = x 0 * y 0 + planar x y := by
  rw [Packed.inner_xyz, planar, add_assoc]

theorem phase0 {x y : V} (_hx : ‖x‖ = 1) (_hy : ‖y‖ = 1) : phase 0 x y = 1 := phase_zero x y

theorem phase1 {x y : V} (_hx : ‖x‖ = 1) (_hy : ‖y‖ = 1) : phase 1 x y = (1*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^0) := (phase_one x y).trans (by ring)

theorem phase2 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 2 x y = (2*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^0 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^1) := by
  rw [show phase 2 x y = 2 * planar x y * phase 1 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 0 x y from phase_rec_unit hx hy 0,
      phase1 hx hy, phase0 hx hy]
  ring

theorem phase3 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 3 x y = (4*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^0 + -3*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^1) := by
  rw [show phase 3 x y = 2 * planar x y * phase 2 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 1 x y from phase_rec_unit hx hy 1,
      phase2 hx hy, phase1 hx hy]
  ring

theorem phase4 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 4 x y = (8*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^0 + -8*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^1 + 1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^2) := by
  rw [show phase 4 x y = 2 * planar x y * phase 3 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 2 x y from phase_rec_unit hx hy 2,
      phase3 hx hy, phase2 hx hy]
  ring

theorem phase5 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 5 x y = (16*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^0 + -20*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^1 + 5*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^2) := by
  rw [show phase 5 x y = 2 * planar x y * phase 4 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 3 x y from phase_rec_unit hx hy 3,
      phase4 hx hy, phase3 hx hy]
  ring

theorem phase6 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 6 x y = (32*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^0 + -48*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^1 + 18*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^2 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^3) := by
  rw [show phase 6 x y = 2 * planar x y * phase 5 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 4 x y from phase_rec_unit hx hy 4,
      phase5 hx hy, phase4 hx hy]
  ring

theorem phase7 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 7 x y = (64*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^0 + -112*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^1 + 56*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^2 + -7*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^3) := by
  rw [show phase 7 x y = 2 * planar x y * phase 6 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 5 x y from phase_rec_unit hx hy 5,
      phase6 hx hy, phase5 hx hy]
  ring

theorem phase8 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 8 x y = (128*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^0 + -256*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^1 + 160*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^2 + -32*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^3 + 1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^4) := by
  rw [show phase 8 x y = 2 * planar x y * phase 7 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 6 x y from phase_rec_unit hx hy 6,
      phase7 hx hy, phase6 hx hy]
  ring

theorem phase9 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 9 x y = (256*(planar x y)^9*((1-x 0^2)*(1-y 0^2))^0 + -576*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^1 + 432*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^2 + -120*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^3 + 9*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^4) := by
  rw [show phase 9 x y = 2 * planar x y * phase 8 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 7 x y from phase_rec_unit hx hy 7,
      phase8 hx hy, phase7 hx hy]
  ring

theorem phase10 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 10 x y = (512*(planar x y)^10*((1-x 0^2)*(1-y 0^2))^0 + -1280*(planar x y)^8*((1-x 0^2)*(1-y 0^2))^1 + 1120*(planar x y)^6*((1-x 0^2)*(1-y 0^2))^2 + -400*(planar x y)^4*((1-x 0^2)*(1-y 0^2))^3 + 50*(planar x y)^2*((1-x 0^2)*(1-y 0^2))^4 + -1*(planar x y)^0*((1-x 0^2)*(1-y 0^2))^5) := by
  rw [show phase 10 x y = 2 * planar x y * phase 9 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 8 x y from phase_rec_unit hx hy 8,
      phase9 hx hy, phase8 hx hy]
  ring

theorem phase11 {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    phase 11 x y = (1024*(planar x y)^11*((1-x 0^2)*(1-y 0^2))^0 + -2816*(planar x y)^9*((1-x 0^2)*(1-y 0^2))^1 + 2816*(planar x y)^7*((1-x 0^2)*(1-y 0^2))^2 + -1232*(planar x y)^5*((1-x 0^2)*(1-y 0^2))^3 + 220*(planar x y)^3*((1-x 0^2)*(1-y 0^2))^4 + -11*(planar x y)^1*((1-x 0^2)*(1-y 0^2))^5) := by
  rw [show phase 11 x y = 2 * planar x y * phase 10 x y -
      ((1-x 0^2)*(1-y 0^2)) * phase 9 x y from phase_rec_unit hx hy 9,
      phase10 hx hy, phase9 hx hy]
  ring

end T20.Separation
