import T20.Grid.Bank64Complete
import T20.RankGrid.Bank
import T20.RankGrid.A000Complete
import T20.RankGrid.A001Complete
import T20.RankGrid.A002Complete
import T20.RankGrid.A003Complete
import T20.RankGrid.A004Complete
import T20.RankGrid.A005Complete
import T20.RankGrid.A006Complete
import T20.RankGrid.A007Complete
import T20.RankGrid.A008Complete
import T20.RankGrid.A009Complete
import T20.RankGrid.A010Complete
import T20.RankGrid.A011Complete
import T20.RankGrid.A012Complete
import T20.RankGrid.A013Complete
import T20.RankGrid.A014Complete
import T20.RankGrid.A015Complete
import T20.RankGrid.A016Complete
import T20.RankGrid.A017Complete
import T20.RankGrid.A018Complete
import T20.RankGrid.A019Complete
import T20.RankGrid.A020Complete
import T20.RankGrid.A021Complete
import T20.RankGrid.A022Complete
import T20.RankGrid.A023Complete
import T20.RankGrid.A024Complete
import T20.RankGrid.A025Complete
import T20.RankGrid.A026Complete
import T20.RankGrid.A027Complete
import T20.RankGrid.A028Complete
import T20.RankGrid.A029Complete
import T20.RankGrid.A030Complete
import T20.RankGrid.A031Complete
import T20.RankGrid.A032Complete
import T20.RankGrid.A033Complete
import T20.RankGrid.A034Complete
import T20.RankGrid.A035Complete
import T20.RankGrid.A036Complete
import T20.RankGrid.A037Complete
import T20.RankGrid.A038Complete
import T20.RankGrid.A039Complete
import T20.RankGrid.A040Complete
import T20.RankGrid.A041Complete
import T20.RankGrid.A042Complete
import T20.RankGrid.A043Complete
import T20.RankGrid.A044Complete
import T20.RankGrid.A045Complete
import T20.RankGrid.A046Complete
import T20.RankGrid.A047Complete
import T20.RankGrid.A048Complete
import T20.RankGrid.A049Complete
import T20.RankGrid.A050Complete
import T20.RankGrid.A051Complete
import T20.RankGrid.A052Complete
import T20.RankGrid.A053Complete
import T20.RankGrid.A054Complete
import T20.RankGrid.A055Complete
import T20.RankGrid.A056Complete
import T20.RankGrid.A057Complete
import T20.RankGrid.A058Complete
import T20.RankGrid.A059Complete
import T20.RankGrid.A060Complete
import T20.RankGrid.A061Complete
import T20.RankGrid.A062Complete
import T20.RankGrid.A063Complete
import T20.RankGrid.A064Complete
import T20.RankGrid.A065Complete
import T20.RankGrid.A066Complete
import T20.RankGrid.A067Complete
import T20.RankGrid.A068Complete
import T20.RankGrid.A069Complete
import T20.RankGrid.A070Complete
import T20.RankGrid.A071Complete
import T20.RankGrid.A072Complete
import T20.RankGrid.A073Complete
import T20.RankGrid.A074Complete
import T20.RankGrid.A075Complete
import T20.RankGrid.A076Complete
import T20.RankGrid.A077Complete
import T20.RankGrid.A078Complete
import T20.RankGrid.A079Complete
import T20.RankGrid.A080Complete
import T20.RankGrid.A081Complete
import T20.RankGrid.A082Complete
import T20.RankGrid.A083Complete
import T20.RankGrid.A084Complete
import T20.RankGrid.A085Complete
import T20.RankGrid.A086Complete
import T20.RankGrid.A087Complete
import T20.RankGrid.A088Complete
import T20.RankGrid.A089Complete
import T20.RankGrid.A090Complete
import T20.RankGrid.A091Complete
import T20.RankGrid.A092Complete
import T20.RankGrid.A093Complete
import T20.RankGrid.A094Complete
import T20.RankGrid.A095Complete
import T20.RankGrid.A096Complete
import T20.RankGrid.A097Complete
import T20.RankGrid.A098Complete
import T20.RankGrid.A099Complete
import T20.RankGrid.A100Complete
import T20.RankGrid.A101Complete
import T20.RankGrid.A102Complete
import T20.RankGrid.A103Complete
import T20.RankGrid.A104Complete
import T20.RankGrid.A105Complete
import T20.RankGrid.A106Complete
import T20.RankGrid.A107Complete
import T20.RankGrid.A108Complete
import T20.RankGrid.A109Complete
import T20.RankGrid.A110Complete
import T20.RankGrid.A111Complete
import T20.RankGrid.A112Complete
import T20.RankGrid.A113Complete
import T20.RankGrid.A114Complete
import T20.RankGrid.A115Complete
import T20.RankGrid.A116Complete
import T20.RankGrid.A117Complete
import T20.RankGrid.A118Complete
import T20.RankGrid.A119Complete
import T20.RankGrid.A120Complete
import T20.RankGrid.A121Complete
import T20.RankGrid.A122Complete
import T20.RankGrid.A123Complete
import T20.RankGrid.A124Complete
import T20.RankGrid.A125Complete
import T20.RankGrid.A126Complete
import T20.RankGrid.A127Complete
import T20.RankGrid.A128Complete
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace T20.RankAngles
theorem numeric (i j : Fin 129) : sparseRow i.val j.val (bank i.val j.val) (need i.val j.val)=true := by
  fin_cases i
  · exact A000.all j
  · exact A001.all j
  · exact A002.all j
  · exact A003.all j
  · exact A004.all j
  · exact A005.all j
  · exact A006.all j
  · exact A007.all j
  · exact A008.all j
  · exact A009.all j
  · exact A010.all j
  · exact A011.all j
  · exact A012.all j
  · exact A013.all j
  · exact A014.all j
  · exact A015.all j
  · exact A016.all j
  · exact A017.all j
  · exact A018.all j
  · exact A019.all j
  · exact A020.all j
  · exact A021.all j
  · exact A022.all j
  · exact A023.all j
  · exact A024.all j
  · exact A025.all j
  · exact A026.all j
  · exact A027.all j
  · exact A028.all j
  · exact A029.all j
  · exact A030.all j
  · exact A031.all j
  · exact A032.all j
  · exact A033.all j
  · exact A034.all j
  · exact A035.all j
  · exact A036.all j
  · exact A037.all j
  · exact A038.all j
  · exact A039.all j
  · exact A040.all j
  · exact A041.all j
  · exact A042.all j
  · exact A043.all j
  · exact A044.all j
  · exact A045.all j
  · exact A046.all j
  · exact A047.all j
  · exact A048.all j
  · exact A049.all j
  · exact A050.all j
  · exact A051.all j
  · exact A052.all j
  · exact A053.all j
  · exact A054.all j
  · exact A055.all j
  · exact A056.all j
  · exact A057.all j
  · exact A058.all j
  · exact A059.all j
  · exact A060.all j
  · exact A061.all j
  · exact A062.all j
  · exact A063.all j
  · exact A064.all j
  · exact A065.all j
  · exact A066.all j
  · exact A067.all j
  · exact A068.all j
  · exact A069.all j
  · exact A070.all j
  · exact A071.all j
  · exact A072.all j
  · exact A073.all j
  · exact A074.all j
  · exact A075.all j
  · exact A076.all j
  · exact A077.all j
  · exact A078.all j
  · exact A079.all j
  · exact A080.all j
  · exact A081.all j
  · exact A082.all j
  · exact A083.all j
  · exact A084.all j
  · exact A085.all j
  · exact A086.all j
  · exact A087.all j
  · exact A088.all j
  · exact A089.all j
  · exact A090.all j
  · exact A091.all j
  · exact A092.all j
  · exact A093.all j
  · exact A094.all j
  · exact A095.all j
  · exact A096.all j
  · exact A097.all j
  · exact A098.all j
  · exact A099.all j
  · exact A100.all j
  · exact A101.all j
  · exact A102.all j
  · exact A103.all j
  · exact A104.all j
  · exact A105.all j
  · exact A106.all j
  · exact A107.all j
  · exact A108.all j
  · exact A109.all j
  · exact A110.all j
  · exact A111.all j
  · exact A112.all j
  · exact A113.all j
  · exact A114.all j
  · exact A115.all j
  · exact A116.all j
  · exact A117.all j
  · exact A118.all j
  · exact A119.all j
  · exact A120.all j
  · exact A121.all j
  · exact A122.all j
  · exact A123.all j
  · exact A124.all j
  · exact A125.all j
  · exact A126.all j
  · exact A127.all j
  · exact A128.all j
theorem sparseAngles (i j k : Fin 129) (required : (need i.val j.val).testBit k.val=true) :
    GridAngle.Bound (GridAngle.cutWord (bank i.val j.val) k.val) (GridAngle.physical 32 i.val j.val k.val) :=
  sound GridAngle.canonical64 (from_sparse (numeric i j) k required)
#print axioms sparseAngles
end T20.RankAngles
