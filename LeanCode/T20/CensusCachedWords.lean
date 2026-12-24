import T20.CensusCacheCert17At000
import T20.CensusCacheCert17At060
import T20.CensusCacheCert17At120
import T20.CensusCacheCert17At180
import T20.CensusCacheCert17At240
import T20.CensusCacheCert18At000
import T20.CensusCacheCert18At060
import T20.CensusCacheCert18At120
import T20.CensusCacheCert18At180
import T20.CensusCacheCert19At000
import T20.CensusCacheCert19At060
import T20.CensusThinProof
namespace T20.PackedCensus.ProfileCache
theorem valid17 : Valid 17 table17 := (branch (pivot:=1073841319) (branch (pivot:=33593415) (branch (pivot:=1151016) (branch (pivot:=1088551) certificate17At0 certificate17At12) (branch (pivot:=2134119) certificate17At24 (branch (pivot:=3147974) certificate17At36 certificate17At48))) (branch (pivot:=35686473) (branch (pivot:=33656841) certificate17At60 (branch (pivot:=34668774) certificate17At72 certificate17At84)) (branch (pivot:=67175560) certificate17At96 (branch (pivot:=1073776932) certificate17At108 certificate17At120)))) (branch (pivot:=34393293125) (branch (pivot:=1108346024) (branch (pivot:=1074824422) certificate17At132 (branch (pivot:=1107296612) certificate17At144 certificate17At156)) (branch (pivot:=34359772484) certificate17At168 (branch (pivot:=34359837832) certificate17At180 certificate17At192))) (branch (pivot:=1100585369863) (branch (pivot:=1099511633031) certificate17At204 (branch (pivot:=1099511696457) certificate17At216 certificate17At228)) (branch (pivot:=35184372125769) certificate17At240 (branch (pivot:=1125899906847817) certificate17At252 certificate17At264)))))
theorem valid18 : Valid 18 table18 := (branch (pivot:=33654982) (branch (pivot:=1148196) (branch (pivot:=136263) (branch (pivot:=99745) certificate18At0 certificate18At12) (branch (pivot:=1087653) certificate18At24 certificate18At36)) (branch (pivot:=2164934) (branch (pivot:=2103430) certificate18At48 certificate18At60) (branch (pivot:=33592517) certificate18At72 certificate18At84))) (branch (pivot:=1073841382) (branch (pivot:=67143910) (branch (pivot:=34639046) certificate18At96 certificate18At108) (branch (pivot:=1073776995) certificate18At120 certificate18At132)) (branch (pivot:=34359745639) (branch (pivot:=1107298597) certificate18At144 certificate18At156) (branch (pivot:=1099511629250) certificate18At168 (branch (pivot:=35184372090275) certificate18At180 certificate18At192)))))
theorem valid19 : Valid 19 table19 := (branch (pivot:=1059847) (branch (pivot:=70017) certificate19At0 (branch (pivot:=131521) certificate19At12 certificate19At24)) (branch (pivot:=33588736) (branch (pivot:=1118468) certificate19At36 certificate19At48) (branch (pivot:=1073745345) certificate19At60 certificate19At72)))
theorem safe (n h : Nat) : ∀ d, Profile.SafeWord n h d (extract (bank n h) d) := by
  intro d
  have good : extract (bank n h) d=Thin.patterns n h d ∨ extract (bank n h) d=0 := by
    unfold bank
    split_ifs with a b c
    · subst n;exact valid17 h d
    · subst n;exact valid18 h d
    · subst n;exact valid19 h d
    · right;exact empty d
  rcases good with eq|eq
  · rw [eq,Thin.patternsAgree];exact Profile.patterns_sound _ _ _
  · rw [eq];exact Profile.empty_word _ _ _
#print axioms safe
end T20.PackedCensus.ProfileCache
