import T20.FactorDot
import T20.RoutingCore
namespace T20.Octa
noncomputable section
theorem slice_slot (g a n j : Nat) (hj : j<n) :
    CAP.slot 80 (Routing.bytes g (10*a) (10*n)) j = CAP.slot 80 g (a+j) := by
  apply Nat.eq_of_testBit_eq
  intro b
  have hm : (CAP.mask 80).testBit b = decide (b < 80) := by
    change (2^80-1:Nat).testBit b = _
    rw [Nat.testBit_two_pow_sub_one]
  simp only [CAP.slot,hm,Routing.bytes,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]
  by_cases hb : b<80
  · have hi : 80*j+b < 8*(10*n) := by omega
    have he : 8*(10*a)+(80*j+b) = 80*(a+j)+b := by omega
    simp [hb,hi,he]
  · simp [hb,hm]

end
end T20.Octa
