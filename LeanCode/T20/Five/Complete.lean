import T20.Five.Exclude
import T20.Five.Identity0
import T20.Five.Identity1
import T20.Five.Identity2
import T20.Five.Identity3
namespace T20.Five
theorem verified : archive.Valid where
  top := by norm_num [Certificate.h,archive]
  inv := Price.inverse
  radial := Price.radial
  near := physical0
  across := physical1
  far := physical2
  ordinary := physical3

theorem five_cap : FiveCap := fun _ hy hs hu n hn => at_most_four verified hy hs hu n hn
#print axioms five_cap
end T20.Five
