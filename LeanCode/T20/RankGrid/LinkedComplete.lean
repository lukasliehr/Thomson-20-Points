import T20.RankGrid.SparseComplete
import T20.RankGrid.Raw000Complete
import T20.RankGrid.Raw001Complete
import T20.RankGrid.Raw002Complete
import T20.RankGrid.Raw003Complete
import T20.RankGrid.Raw004Complete
import T20.RankGrid.Raw005Complete
import T20.RankGrid.Raw006Complete
import T20.RankGrid.Raw007Complete
import T20.RankGrid.Raw008Complete
import T20.RankGrid.Raw009Complete
import T20.RankGrid.Raw010Complete
import T20.RankGrid.Raw011Complete
import T20.RankGrid.Raw012Complete
import T20.RankGrid.Raw013Complete
import T20.RankGrid.Raw014Complete
import T20.RankGrid.Raw015Complete
import T20.RankGrid.Raw016Complete
import T20.RankGrid.Raw017Complete
import T20.RankGrid.Raw018Complete
import T20.RankGrid.Raw019Complete
import T20.RankGrid.Raw020Complete
import T20.RankGrid.Raw021Complete
import T20.RankGrid.Raw022Complete
import T20.RankGrid.Raw023Complete
import T20.RankGrid.Raw024Complete
import T20.RankGrid.Raw025Complete
import T20.RankGrid.Raw026Complete
import T20.RankGrid.Raw027Complete
import T20.RankGrid.Raw028Complete
import T20.RankGrid.Raw029Complete
import T20.RankGrid.Raw030Complete
import T20.RankGrid.Raw031Complete
import T20.RankGrid.Raw032Complete
import T20.RankGrid.Raw033Complete
import T20.RankGrid.Raw034Complete
import T20.RankGrid.Raw035Complete
import T20.RankGrid.Raw036Complete
import T20.RankGrid.Raw037Complete
import T20.RankGrid.Raw038Complete
import T20.RankGrid.Raw039Complete
import T20.RankGrid.Raw040Complete
import T20.RankGrid.Raw041Complete
import T20.RankGrid.Raw042Complete
import T20.RankGrid.Raw043Complete
import T20.RankGrid.Raw044Complete
import T20.RankGrid.Raw045Complete
import T20.RankGrid.Raw046Complete
import T20.RankGrid.Raw047Complete
import T20.RankGrid.Raw048Complete
import T20.RankGrid.Raw049Complete
import T20.RankGrid.Raw050Complete
import T20.RankGrid.Raw051Complete
import T20.RankGrid.Raw052Complete
import T20.RankGrid.Raw053Complete
import T20.RankGrid.Raw054Complete
import T20.RankGrid.Raw055Complete
import T20.RankGrid.Raw056Complete
import T20.RankGrid.Raw057Complete
import T20.RankGrid.Raw058Complete
import T20.RankGrid.Raw059Complete
import T20.RankGrid.Raw060Complete
import T20.RankGrid.Raw061Complete
import T20.RankGrid.Raw062Complete
import T20.RankGrid.Raw063Complete
import T20.RankGrid.Raw064Complete
import T20.RankGrid.Raw065Complete
import T20.RankGrid.Raw066Complete
import T20.RankGrid.Raw067Complete
import T20.RankGrid.Raw068Complete
import T20.RankGrid.Raw069Complete
import T20.RankGrid.Raw070Complete
import T20.RankGrid.Raw071Complete
import T20.RankGrid.Raw072Complete
import T20.RankGrid.Raw073Complete
import T20.RankGrid.Raw074Complete
import T20.RankGrid.Raw075Complete
import T20.RankGrid.Raw076Complete
import T20.RankGrid.Raw077Complete
import T20.RankGrid.Raw078Complete
import T20.RankGrid.Raw079Complete
import T20.RankGrid.Raw080Complete
import T20.RankGrid.Raw081Complete
import T20.RankGrid.Raw082Complete
import T20.RankGrid.Raw083Complete
import T20.RankGrid.Raw084Complete
import T20.RankGrid.Raw085Complete
import T20.RankGrid.Raw086Complete
import T20.RankGrid.Raw087Complete
import T20.RankGrid.Raw088Complete
import T20.RankGrid.Raw089Complete
import T20.RankGrid.Raw090Complete
import T20.RankGrid.Raw091Complete
import T20.RankGrid.Raw092Complete
import T20.RankGrid.Raw093Complete
import T20.RankGrid.Raw094Complete
import T20.RankGrid.Raw095Complete
import T20.RankGrid.Raw096Complete
import T20.RankGrid.Raw097Complete
import T20.RankGrid.Raw098Complete
import T20.RankGrid.Raw099Complete
import T20.RankGrid.Raw100Complete
import T20.RankGrid.Raw101Complete
import T20.RankGrid.Raw102Complete
import T20.RankGrid.Raw103Complete
import T20.RankGrid.Raw104Complete
import T20.RankGrid.Raw105Complete
import T20.RankGrid.Raw106Complete
import T20.RankGrid.Raw107Complete
import T20.RankGrid.Raw108Complete
import T20.RankGrid.Raw109Complete
import T20.RankGrid.Raw110Complete
import T20.RankGrid.Raw111Complete
import T20.RankGrid.Raw112Complete
import T20.RankGrid.Raw113Complete
import T20.RankGrid.Raw114Complete
import T20.RankGrid.Raw115Complete
import T20.RankGrid.Raw116Complete
import T20.RankGrid.Raw117Complete
import T20.RankGrid.Raw118Complete
import T20.RankGrid.Raw119Complete
import T20.RankGrid.Raw120Complete
import T20.RankGrid.Raw121Complete
import T20.RankGrid.Raw122Complete
import T20.RankGrid.Raw123Complete
import T20.RankGrid.Raw124Complete
import T20.RankGrid.Raw125Complete
import T20.RankGrid.Raw126Complete
import T20.RankGrid.Raw127Complete
import T20.RankGrid.Raw128Complete
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace T20.RankAngles
noncomputable def actual : Fin 129 → ℕ → ℕ := ![Raw000.row,Raw001.row,Raw002.row,Raw003.row,Raw004.row,Raw005.row,Raw006.row,Raw007.row,Raw008.row,Raw009.row,Raw010.row,Raw011.row,Raw012.row,Raw013.row,Raw014.row,Raw015.row,Raw016.row,Raw017.row,Raw018.row,Raw019.row,Raw020.row,Raw021.row,Raw022.row,Raw023.row,Raw024.row,Raw025.row,Raw026.row,Raw027.row,Raw028.row,Raw029.row,Raw030.row,Raw031.row,Raw032.row,Raw033.row,Raw034.row,Raw035.row,Raw036.row,Raw037.row,Raw038.row,Raw039.row,Raw040.row,Raw041.row,Raw042.row,Raw043.row,Raw044.row,Raw045.row,Raw046.row,Raw047.row,Raw048.row,Raw049.row,Raw050.row,Raw051.row,Raw052.row,Raw053.row,Raw054.row,Raw055.row,Raw056.row,Raw057.row,Raw058.row,Raw059.row,Raw060.row,Raw061.row,Raw062.row,Raw063.row,Raw064.row,Raw065.row,Raw066.row,Raw067.row,Raw068.row,Raw069.row,Raw070.row,Raw071.row,Raw072.row,Raw073.row,Raw074.row,Raw075.row,Raw076.row,Raw077.row,Raw078.row,Raw079.row,Raw080.row,Raw081.row,Raw082.row,Raw083.row,Raw084.row,Raw085.row,Raw086.row,Raw087.row,Raw088.row,Raw089.row,Raw090.row,Raw091.row,Raw092.row,Raw093.row,Raw094.row,Raw095.row,Raw096.row,Raw097.row,Raw098.row,Raw099.row,Raw100.row,Raw101.row,Raw102.row,Raw103.row,Raw104.row,Raw105.row,Raw106.row,Raw107.row,Raw108.row,Raw109.row,Raw110.row,Raw111.row,Raw112.row,Raw113.row,Raw114.row,Raw115.row,Raw116.row,Raw117.row,Raw118.row,Raw119.row,Raw120.row,Raw121.row,Raw122.row,Raw123.row,Raw124.row,Raw125.row,Raw126.row,Raw127.row,Raw128.row]
noncomputable def used : Fin 129 → ℕ → ℕ := ![Raw000.used,Raw001.used,Raw002.used,Raw003.used,Raw004.used,Raw005.used,Raw006.used,Raw007.used,Raw008.used,Raw009.used,Raw010.used,Raw011.used,Raw012.used,Raw013.used,Raw014.used,Raw015.used,Raw016.used,Raw017.used,Raw018.used,Raw019.used,Raw020.used,Raw021.used,Raw022.used,Raw023.used,Raw024.used,Raw025.used,Raw026.used,Raw027.used,Raw028.used,Raw029.used,Raw030.used,Raw031.used,Raw032.used,Raw033.used,Raw034.used,Raw035.used,Raw036.used,Raw037.used,Raw038.used,Raw039.used,Raw040.used,Raw041.used,Raw042.used,Raw043.used,Raw044.used,Raw045.used,Raw046.used,Raw047.used,Raw048.used,Raw049.used,Raw050.used,Raw051.used,Raw052.used,Raw053.used,Raw054.used,Raw055.used,Raw056.used,Raw057.used,Raw058.used,Raw059.used,Raw060.used,Raw061.used,Raw062.used,Raw063.used,Raw064.used,Raw065.used,Raw066.used,Raw067.used,Raw068.used,Raw069.used,Raw070.used,Raw071.used,Raw072.used,Raw073.used,Raw074.used,Raw075.used,Raw076.used,Raw077.used,Raw078.used,Raw079.used,Raw080.used,Raw081.used,Raw082.used,Raw083.used,Raw084.used,Raw085.used,Raw086.used,Raw087.used,Raw088.used,Raw089.used,Raw090.used,Raw091.used,Raw092.used,Raw093.used,Raw094.used,Raw095.used,Raw096.used,Raw097.used,Raw098.used,Raw099.used,Raw100.used,Raw101.used,Raw102.used,Raw103.used,Raw104.used,Raw105.used,Raw106.used,Raw107.used,Raw108.used,Raw109.used,Raw110.used,Raw111.used,Raw112.used,Raw113.used,Raw114.used,Raw115.used,Raw116.used,Raw117.used,Raw118.used,Raw119.used,Raw120.used,Raw121.used,Raw122.used,Raw123.used,Raw124.used,Raw125.used,Raw126.used,Raw127.used,Raw128.used]
theorem allLinks (i j : Fin 129) : linkRow i.val j.val (actual i j.val) (used i j.val)=true := by
  fin_cases i
  · exact Raw000.all j
  · exact Raw001.all j
  · exact Raw002.all j
  · exact Raw003.all j
  · exact Raw004.all j
  · exact Raw005.all j
  · exact Raw006.all j
  · exact Raw007.all j
  · exact Raw008.all j
  · exact Raw009.all j
  · exact Raw010.all j
  · exact Raw011.all j
  · exact Raw012.all j
  · exact Raw013.all j
  · exact Raw014.all j
  · exact Raw015.all j
  · exact Raw016.all j
  · exact Raw017.all j
  · exact Raw018.all j
  · exact Raw019.all j
  · exact Raw020.all j
  · exact Raw021.all j
  · exact Raw022.all j
  · exact Raw023.all j
  · exact Raw024.all j
  · exact Raw025.all j
  · exact Raw026.all j
  · exact Raw027.all j
  · exact Raw028.all j
  · exact Raw029.all j
  · exact Raw030.all j
  · exact Raw031.all j
  · exact Raw032.all j
  · exact Raw033.all j
  · exact Raw034.all j
  · exact Raw035.all j
  · exact Raw036.all j
  · exact Raw037.all j
  · exact Raw038.all j
  · exact Raw039.all j
  · exact Raw040.all j
  · exact Raw041.all j
  · exact Raw042.all j
  · exact Raw043.all j
  · exact Raw044.all j
  · exact Raw045.all j
  · exact Raw046.all j
  · exact Raw047.all j
  · exact Raw048.all j
  · exact Raw049.all j
  · exact Raw050.all j
  · exact Raw051.all j
  · exact Raw052.all j
  · exact Raw053.all j
  · exact Raw054.all j
  · exact Raw055.all j
  · exact Raw056.all j
  · exact Raw057.all j
  · exact Raw058.all j
  · exact Raw059.all j
  · exact Raw060.all j
  · exact Raw061.all j
  · exact Raw062.all j
  · exact Raw063.all j
  · exact Raw064.all j
  · exact Raw065.all j
  · exact Raw066.all j
  · exact Raw067.all j
  · exact Raw068.all j
  · exact Raw069.all j
  · exact Raw070.all j
  · exact Raw071.all j
  · exact Raw072.all j
  · exact Raw073.all j
  · exact Raw074.all j
  · exact Raw075.all j
  · exact Raw076.all j
  · exact Raw077.all j
  · exact Raw078.all j
  · exact Raw079.all j
  · exact Raw080.all j
  · exact Raw081.all j
  · exact Raw082.all j
  · exact Raw083.all j
  · exact Raw084.all j
  · exact Raw085.all j
  · exact Raw086.all j
  · exact Raw087.all j
  · exact Raw088.all j
  · exact Raw089.all j
  · exact Raw090.all j
  · exact Raw091.all j
  · exact Raw092.all j
  · exact Raw093.all j
  · exact Raw094.all j
  · exact Raw095.all j
  · exact Raw096.all j
  · exact Raw097.all j
  · exact Raw098.all j
  · exact Raw099.all j
  · exact Raw100.all j
  · exact Raw101.all j
  · exact Raw102.all j
  · exact Raw103.all j
  · exact Raw104.all j
  · exact Raw105.all j
  · exact Raw106.all j
  · exact Raw107.all j
  · exact Raw108.all j
  · exact Raw109.all j
  · exact Raw110.all j
  · exact Raw111.all j
  · exact Raw112.all j
  · exact Raw113.all j
  · exact Raw114.all j
  · exact Raw115.all j
  · exact Raw116.all j
  · exact Raw117.all j
  · exact Raw118.all j
  · exact Raw119.all j
  · exact Raw120.all j
  · exact Raw121.all j
  · exact Raw122.all j
  · exact Raw123.all j
  · exact Raw124.all j
  · exact Raw125.all j
  · exact Raw126.all j
  · exact Raw127.all j
  · exact Raw128.all j
theorem usedAngularBound (i j k : Fin 129) (a : Fin 3) (h : axisBit (used i j.val) k.val a.val=true) :
    GridAngle.Bound (GridAngle.angularWord (actual i j.val) k.val a.val) (argument i j k a) :=
  linked_sound sparseAngles (allLinks i j) a h
#print axioms usedAngularBound
end T20.RankAngles
