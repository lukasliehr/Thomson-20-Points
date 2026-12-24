import T20.GeometryCrossSXXPart000S14
import T20.SepActiveLeaf
namespace T20.Bern.CrossSXX
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem node101000 : Safe small (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo)))))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux)))))) :=
  active_valid_safe small cap.pre (.split 0 (.split 1 (.leaf 4447202762673 34178652265) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 1 0) (.leaf 249238257845 606553243)) (.leaf 318366620944 272092975))) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 3664443436339 17764329340) (.leaf 502638753410 1946669017)) (.leaf 4917854296465 21296060212)))) (.split 1 (.leaf 1803260582881 418352742) (.leaf 5467963105964 21863446569))) (.split 0 (.split 1 (.split 2 (.leaf 7501209516845 5758522256) (.split 0 (.split 1 (.leaf 591347984055 1016154256) (.leaf 640216646462 1842372581)) (.leaf 3400335573717 6928646039))) (.leaf 6274897983299 27627365504)) (.leaf 1055188394847 3934619782))) (.split 2 (.split 0 (.split 1 (.leaf 7544693778387 57144015847) (.split 2 (.split 0 (.split 1 (.leaf 2598909220252 13605502409) (.leaf 5539552877699 36321062603)) (.leaf 6100217277431 37740546498)) (.leaf 6002968312669 39398887327))) (.leaf 9613891790323 68072028938)) (.leaf 10481507159665 50071642093))) (.split 1 (.split 2 (.split 0 (.leaf 7718017651916 24355081073) (.split 1 (.leaf 1 0) (.leaf 6584905601230 22899474591))) (.leaf 8513909100016 27650653409)) (.leaf 864785910720 5906520281))))) (.split 1 (.leaf 14552250324448 96577356535) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 5823511911146 18811738105) (.leaf 16684873253873 108149675639)) (.split 1 (.leaf 2946570999998 9858911141) (.leaf 13636315536420 88512422077))))))
      (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo)))))) (child small 2 0 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux)))))) (by decide +kernel)

theorem node101001 : Safe small (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo)))))) (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux)))))) :=
  active_valid_safe small cap.pre (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 10464446657135 25760488844) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 7092806589721 53515341019) (.leaf 4390210045802 29087951169)) (.leaf 8584439736949 57697508749)) (.leaf 9151929584425 64378954393)) (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.leaf 1 0) (.leaf 2043160138463 9175428642))) (.leaf 676187812534 2129901139)))) (.split 1 (.leaf 12783141460898 23569699231) (.split 2 (.leaf 2579515273253 17299055816) (.leaf 5166010149371 13215183420))))) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 5295174200127 38893444778) (.leaf 1 0)) (.leaf 1 0)) (.split 1 (.leaf 6425181554739 42695415377) (.leaf 1 0))) (.leaf 1 0))) (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.leaf 8733704930302 53056427891) (.split 1 (.leaf 7571358464811 47400870383) (.leaf 1 0))) (.leaf 1 0)))))) (.split 1 (.split 2 (.leaf 1 0) (.leaf 8344906566419 54888275168)) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.leaf 14787980589383 94557648822) (.leaf 1 0))) (.split 1 (.leaf 1 0) (.split 2 (.leaf 12317761659438 75646032695) (.leaf 1 0)))))))
      (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo)))))) (child small 2 1 (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux)))))) (by decide +kernel)

theorem node10100 : Safe small (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo))))) (child small 1 0 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux))))) :=
  split_safe small cap.pre 2 _ _ node101000 node101001

theorem node10101 : Safe small (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo))))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux))))) :=
  active_valid_safe small cap.pre (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.leaf 1 0)) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 1247241785272 482353681) (.leaf 1 0)) (.leaf 1 0))) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)))) (.leaf 1 0)))) (.leaf 1 0)) (.leaf 1 0))
      (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo))))) (child small 1 1 (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux))))) (by decide +kernel)

theorem node1010 : Safe small (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 lo)))) (child small 0 0 (child small 2 1 (child small 1 0 (child small 0 1 aux)))) :=
  split_safe small cap.pre 1 _ _ node10100 node10101

theorem node1011 : Safe small (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 1 lo)))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 1 aux)))) :=
  active_valid_safe small cap.pre (.split 1 (.split 2 (.split 0 (.leaf 21753285276075 171531530966) (.split 1 (.leaf 19546807543846 131288865535) (.leaf 18951864517585 128098888999))) (.split 0 (.split 1 (.split 2 (.leaf 10691646303383 28922805959) (.leaf 20447197389002 147766626693)) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.split 2 (.leaf 12223879459988 44412108535) (.leaf 1 0)) (.split 2 (.leaf 19854964474136 139905267435) (.leaf 12225417991214 63214950359))) (.split 1 (.leaf 9681190562515 25059614627) (.split 2 (.leaf 19191767429453 134598295042) (.leaf 1613802151906 6153972289)))))) (.split 1 (.split 2 (.leaf 1241598625181 158818875) (.leaf 18975138735539 133351423855)) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.leaf 1 0) (.split 2 (.leaf 16844298903454 111797395621) (.leaf 1 0))) (.split 1 (.leaf 7203179886798 5413062275) (.split 2 (.leaf 17995312787787 123425916542) (.leaf 7204886053415 11774351161)))))))) (.split 2 (.leaf 5789921367631 1643134604) (.leaf 1 0)))
      (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 1 lo)))) (child small 0 1 (child small 2 1 (child small 1 0 (child small 0 1 aux)))) (by decide +kernel)

theorem node101 : Safe small (child small 2 1 (child small 1 0 (child small 0 1 lo))) (child small 2 1 (child small 1 0 (child small 0 1 aux))) :=
  split_safe small cap.pre 0 _ _ node1010 node1011

theorem node10 : Safe small (child small 1 0 (child small 0 1 lo)) (child small 1 0 (child small 0 1 aux)) :=
  split_safe small cap.pre 2 _ _ node100 node101

end T20.Bern.CrossSXX
