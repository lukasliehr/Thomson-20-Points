import T20.Rank.RadialBlock00
import T20.Rank.RadialBlock01
import T20.Rank.RadialBlock02
import T20.Rank.RadialBlock03
import T20.Rank.RadialBlock04
import T20.Rank.RadialBlock05
import T20.Rank.RadialBlock06
import T20.Rank.RadialBlock07
import T20.Rank.RadialBlock08
import T20.Rank.RadialBlock09
import T20.Rank.RadialBlock10
import T20.Rank.RadialBlock11
import T20.Rank.RadialBlock12
import T20.Rank.RadialBlock13
import T20.Rank.RadialBlock14
import T20.Rank.RadialBlock15
import T20.Rank.RadialBlock16
import T20.Rank.RadialBlock17
import T20.Rank.RadialBlock18
import T20.Rank.RadialBlock19
import T20.Rank.RadialBlock20
import T20.Rank.RadialBlock21
import T20.Rank.RadialBlock22
import T20.Rank.RadialBlock23
import T20.Rank.RadialBlock24
import T20.Rank.RadialBlock25
import T20.Rank.RadialBlock26
import T20.Rank.RadialBlock27
import T20.Rank.RadialBlock28
import T20.Rank.RadialBlock29
import T20.Rank.RadialBlock30
import T20.Rank.RadialBlock31
import T20.Rank.RadialBlock32
import T20.Rank.RadialBlock33
import T20.Rank.RadialBlock34
import T20.Rank.RadialBlock35
import T20.Rank.RadialBlock36
import T20.Rank.RadialBlock37
import T20.Rank.RadialBlock38
import T20.Rank.RadialBlock39
import T20.Rank.RadialBlock40
import T20.Rank.RadialBlock41
import T20.Rank.RadialBlock42
import T20.Rank.RadialBlock43
import T20.Rank.RadialBlock44
import T20.Rank.RadialBlock45
import T20.Rank.RadialBlock46
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
namespace T20.Rank.Radial
theorem all_slabs (s : Fin 47) : slab s (min 128 (5933-128*s.val))=true := by
  fin_cases s
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31
  · exact block32
  · exact block33
  · exact block34
  · exact block35
  · exact block36
  · exact block37
  · exact block38
  · exact block39
  · exact block40
  · exact block41
  · exact block42
  · exact block43
  · exact block44
  · exact block45
  · exact block46
#print axioms all_slabs
end T20.Rank.Radial
