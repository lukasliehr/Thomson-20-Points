import T20.GeometryPoleStrongT2Part006S11
namespace T20.Bern.PoleStrongT2
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem node00111011001 : Safe small (child small 1 1 (child small 0 0 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 lo))))))))))) (child small 1 1 (child small 0 0 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 aux))))))))))) :=
  valid_safe small cap.pre (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 5097277924301 80665031016) (.split 0 (.split 1 (.split 2 (.leaf 469932014835 746188996) (.leaf 4191480935157 14745102496)) (.leaf 3424531366157 11036671104)) (.split 1 (.split 2 (.split 0 (.leaf 63818486056 86600575) (.split 1 (.split 2 (.leaf 27715180309 19807424) (.leaf 2753120794907 4234169696)) (.leaf 3613632237409 5113923168))) (.leaf 6554515026617 22010926208)) (.split 2 (.leaf 281383118849 358047380) (.leaf 8339422305939 25642231904))))) (.leaf 24886133152675 496077190688)) (.split 1 (.split 2 (.leaf 16339869788115 200490464608) (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.leaf 4153759632421 11374720352)) (.split 2 (.leaf 2659821728471 2117030048) (.leaf 4806913380707 13089120704))) (.split 1 (.split 2 (.leaf 2537883032105 2852756512) (.leaf 604751633693 1884977920)) (.split 2 (.leaf 899047118347 1009283808) (.leaf 203662356251 597098115))))) (.split 2 (.leaf 20389111697199 265653244576) (.split 0 (.split 1 (.split 2 (.leaf 885498129689 711258592) (.leaf 1619968943369 3887100720)) (.split 2 (.leaf 1737014228523 1448456944) (.leaf 6492315648985 16794942688))) (.split 1 (.leaf 8289662803847 19668327904) (.split 2 (.leaf 4455480368387 4411735104) (.leaf 8308322617147 22077561472))))))) (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.leaf 1751498206801 215686144)) (.leaf 1 0)) (.leaf 1 0)))
      (child small 1 1 (child small 0 0 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 lo))))))))))) (child small 1 1 (child small 0 0 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 aux))))))))))) (by decide +kernel)

theorem node0011101100 : Safe small (child small 0 0 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 lo)))))))))) (child small 0 0 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 0 (child small 1 1 (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 0 aux)))))))))) :=
  split_safe small cap.pre 1 _ _ node00111011000 node00111011001


end T20.Bern.PoleStrongT2
