import T20.FaceGuarded
namespace T20.FaceWide.Algebra
open FaceTile Finset
noncomputable section
set_option maxRecDepth 512
def step := 49152
def join (f : Corner → ℤ) := FaceEnum.sumF (fun c => f c <<< (step*c.val))
theorem join_spec (f : Corner → ℤ) : join f=∑ c,f c*2^(step*c.val) := by simp only [join,FaceEnum.sumF_spec,Int.shiftLeft_eq]
theorem join_add (f g : Corner → ℤ) : join (fun c => f c+g c)=join f+join g := by simp only [join_spec,add_mul,sum_add_distrib]
theorem join_sub (f g : Corner → ℤ) : join (fun c => f c-g c)=join f-join g := by simp only [join_spec,sub_mul,sum_sub_distrib]
theorem join_scale (x : ℤ) (f : Corner → ℤ) : join (fun c => x*f c)=x*join f := by simp only [join_spec,mul_sum,mul_assoc]
theorem join_sum {n} (F : Fin n → Corner → ℤ) : join (fun c => ∑ a,F a c)=∑ a,join (F a) := by
  simp only [join_spec,sum_mul];exact sum_comm
end
end T20.FaceWide.Algebra
