import T20.Rank.BulkLayout
import T20.Rank.HighVerified
import T20.Rank.BulkRows

namespace T20.Rank.Bulk
open FaceTile Tile RankAngles Shares Dihedral128
noncomputable section

def slabs : Fin 129 → ℕ := ![Raw000.slab,Raw001.slab,Raw002.slab,Raw003.slab,Raw004.slab,Raw005.slab,Raw006.slab,Raw007.slab,Raw008.slab,Raw009.slab,Raw010.slab,Raw011.slab,Raw012.slab,Raw013.slab,Raw014.slab,Raw015.slab,Raw016.slab,Raw017.slab,Raw018.slab,Raw019.slab,Raw020.slab,Raw021.slab,Raw022.slab,Raw023.slab,Raw024.slab,Raw025.slab,Raw026.slab,Raw027.slab,Raw028.slab,Raw029.slab,Raw030.slab,Raw031.slab,Raw032.slab,Raw033.slab,Raw034.slab,Raw035.slab,Raw036.slab,Raw037.slab,Raw038.slab,Raw039.slab,Raw040.slab,Raw041.slab,Raw042.slab,Raw043.slab,Raw044.slab,Raw045.slab,Raw046.slab,Raw047.slab,Raw048.slab,Raw049.slab,Raw050.slab,Raw051.slab,Raw052.slab,Raw053.slab,Raw054.slab,Raw055.slab,Raw056.slab,Raw057.slab,Raw058.slab,Raw059.slab,Raw060.slab,Raw061.slab,Raw062.slab,Raw063.slab,Raw064.slab,Raw065.slab,Raw066.slab,Raw067.slab,Raw068.slab,Raw069.slab,Raw070.slab,Raw071.slab,Raw072.slab,Raw073.slab,Raw074.slab,Raw075.slab,Raw076.slab,Raw077.slab,Raw078.slab,Raw079.slab,Raw080.slab,Raw081.slab,Raw082.slab,Raw083.slab,Raw084.slab,Raw085.slab,Raw086.slab,Raw087.slab,Raw088.slab,Raw089.slab,Raw090.slab,Raw091.slab,Raw092.slab,Raw093.slab,Raw094.slab,Raw095.slab,Raw096.slab,Raw097.slab,Raw098.slab,Raw099.slab,Raw100.slab,Raw101.slab,Raw102.slab,Raw103.slab,Raw104.slab,Raw105.slab,Raw106.slab,Raw107.slab,Raw108.slab,Raw109.slab,Raw110.slab,Raw111.slab,Raw112.slab,Raw113.slab,Raw114.slab,Raw115.slab,Raw116.slab,Raw117.slab,Raw118.slab,Raw119.slab,Raw120.slab,Raw121.slab,Raw122.slab,Raw123.slab,Raw124.slab,Raw125.slab,Raw126.slab,Raw127.slab,Raw128.slab]
def high : Layer where
  bins := 128
  node i := slabs (Fin.ofNat 129 i)
  error i := actualErrors (Fin.ofNat 128 i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 140000 in
theorem raw_row (i : Fin 129) :
    nodeRows i = fun j => window (slabs i) (129*16) j := by
  have bit (w j : ℕ) :
      (w >>> (32*16*129*j)) &&& (2^(32*16*129)-1) = window w (129*16) j := by
    rw [Nat.and_two_pow_sub_one_eq_mod]
    rfl
  funext j
  fin_cases i <;> apply bit

#print axioms raw_row
end
end T20.Rank.Bulk
