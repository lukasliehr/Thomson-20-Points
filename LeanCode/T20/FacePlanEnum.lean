import T20.FacePlanFaster
import T20.FaceEnum
namespace T20.FacePlan
theorem enum_sound (b p i) (h : FaceEnum.all (passFast b p i)=true) : FaceEnum.all (pass b p i)=true := by
  have eq : passFast b p i=pass b p i := funext fun f => passFast_eq b p i f
  rw [←eq]; exact h
end T20.FacePlan
