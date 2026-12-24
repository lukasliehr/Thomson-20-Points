import T20.Independent12.Minimum
namespace T20.Hull20.Census
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option Elab.async false
def min18 : HistSet := (.cut 131458 (.cut 42085 (.cut 12294 (.cut 9411 (.cut 7489 (.leaf 6528) (.cut 8450 (.leaf 7489) (.leaf 8450))) (.cut 10372 (.leaf 9411) (.cut 11333 (.leaf 10372) (.leaf 11333)))) (.cut 39202 (.cut 37280 (.leaf 12294) (.cut 38241 (.leaf 37280) (.leaf 38241))) (.cut 40163 (.leaf 39202) (.cut 41124 (.leaf 40163) (.leaf 41124))))) (.cut 71876 (.cut 68993 (.cut 43046 (.leaf 42085) (.cut 68032 (.leaf 43046) (.leaf 68032))) (.cut 69954 (.leaf 68993) (.cut 70915 (.leaf 69954) (.leaf 70915)))) (.cut 99745 (.cut 72837 (.leaf 71876) (.cut 98784 (.leaf 72837) (.leaf 98784))) (.cut 101667 (.cut 100706 (.leaf 99745) (.leaf 100706)) (.cut 102628 (.leaf 101667) (.leaf 102628)))))) (.cut 1116483 (.cut 1082848 (.cut 1053057 (.cut 132419 (.leaf 131458) (.cut 1052096 (.leaf 132419) (.leaf 1052096))) (.cut 1054018 (.leaf 1053057) (.cut 1054979 (.leaf 1054018) (.leaf 1054979)))) (.cut 1085731 (.cut 1083809 (.leaf 1082848) (.cut 1084770 (.leaf 1083809) (.leaf 1084770))) (.cut 1114561 (.leaf 1085731) (.cut 1115522 (.leaf 1114561) (.leaf 1115522))))) (.cut 33556960 (.cut 2098625 (.cut 1147235 (.leaf 1116483) (.cut 2097664 (.leaf 1147235) (.leaf 2097664))) (.cut 2099586 (.leaf 2098625) (.cut 2130338 (.leaf 2099586) (.leaf 2130338)))) (.cut 33587712 (.cut 33557921 (.leaf 33556960) (.cut 33558882 (.leaf 33557921) (.leaf 33558882))) (.cut 33589634 (.cut 33588673 (.leaf 33587712) (.leaf 33588673)) (.cut 33620386 (.leaf 33589634) (.leaf 33620386)))))))
def min19 : HistSet := (.cut 72900 (.cut 39265 (.cut 11396 (.cut 9474 (.cut 8513 (.leaf 7552) (.leaf 8513)) (.cut 10435 (.leaf 9474) (.leaf 10435))) (.cut 13318 (.cut 12357 (.leaf 11396) (.leaf 12357)) (.cut 38304 (.leaf 13318) (.leaf 38304)))) (.cut 43109 (.cut 41187 (.cut 40226 (.leaf 39265) (.leaf 40226)) (.cut 42148 (.leaf 41187) (.leaf 42148))) (.cut 70017 (.cut 69056 (.leaf 43109) (.leaf 69056)) (.cut 70978 (.leaf 70017) (.cut 71939 (.leaf 70978) (.leaf 71939)))))) (.cut 1054081 (.cut 102691 (.cut 100769 (.cut 99808 (.leaf 72900) (.leaf 99808)) (.cut 101730 (.leaf 100769) (.leaf 101730))) (.cut 132482 (.cut 131521 (.leaf 102691) (.leaf 131521)) (.cut 1053120 (.leaf 132482) (.leaf 1053120)))) (.cut 1085794 (.cut 1083872 (.cut 1055042 (.leaf 1054081) (.leaf 1055042)) (.cut 1084833 (.leaf 1083872) (.leaf 1084833))) (.cut 1115585 (.cut 1114624 (.leaf 1085794) (.leaf 1114624)) (.cut 1116546 (.leaf 1115585) (.cut 1147298 (.leaf 1116546) (.leaf 1147298)))))))

theorem contract20 : h20.every (minimumTest 20 min19.contains) = true := by decide +kernel
theorem contract19 : min19.every (minimumTest 19 min18.contains) = true := by decide +kernel
#print axioms contract20
#print axioms contract19
end
end T20.Hull20.Census
