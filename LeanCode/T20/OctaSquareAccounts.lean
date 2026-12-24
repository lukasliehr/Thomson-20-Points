import T20.OctaSquareRow00
import T20.OctaSquareRow01
import T20.OctaSquareRow02
import T20.OctaSquareRow03
import T20.OctaSquareRow04
import T20.OctaSquareRow05
import T20.OctaSquareRow06
import T20.OctaSquareRow07
import T20.OctaSquareRow08
import T20.OctaSquareRow09
import T20.OctaSquareRow10
import T20.OctaSquareRow11
import T20.OctaSquareRow12
import T20.OctaSquareRow13
import T20.OctaSquareRow14
import T20.OctaSquareRow15
import T20.OctaSquareRow16
import T20.OctaSquareRow17
import T20.OctaSquareRow18
import T20.OctaSquareRow19
import T20.OctaSquareRow20
import T20.OctaSquareRow21
import T20.OctaSquareRow22
import T20.OctaSquareRow23
import T20.OctaSquareRow24
import T20.OctaSquareRow25
import T20.OctaSquareRow26
import T20.OctaSquareRow27
import T20.OctaSquareRow28
import T20.OctaSquareRow29
import T20.OctaSquareRow30
import T20.OctaSquareRow31
import T20.OctaSquareRow32
import T20.OctaSquareRow33
import T20.OctaSquareRow34
import T20.OctaSquareRow35
import T20.OctaSquareRow36
import T20.OctaSquareRow37
import T20.OctaSquareRow38
import T20.OctaSquareRow39
import T20.OctaSquareRow40
import T20.OctaSquareRow41
import T20.OctaSquareRow42
import T20.OctaSquareRow43
import T20.OctaSquareRow44
import T20.OctaSquareRow45
import T20.OctaSquareRow46
import T20.OctaSquareRow47
import T20.OctaSquareRow48
import T20.OctaSquareRow49
import T20.OctaSquareRow50
import T20.OctaSquareRow51
import T20.OctaSquareRow52
import T20.OctaSquareRow53
import T20.OctaSquareRow54
import T20.OctaSquareRow55
import T20.OctaSquareRow56
import T20.OctaSquareRow57
import T20.OctaSquareRow58
import T20.OctaSquareRow59
import T20.OctaSquareRow60
import T20.OctaSquareRow61
import T20.OctaSquareRow62
import T20.OctaSquareRow63
import T20.OctaSquareRow64
import T20.OctaSquareRow65
namespace T20.Octa.Squares
set_option maxRecDepth 30000
theorem all_blocks (r : Fin 66) (b : Nat) (h : b < WsosData.banks[r.val]!.size) : checkBlock r.val b = true := by
  fin_cases r
  · exact squareRow0 ⟨b,h⟩
  · exact squareRow1 ⟨b,h⟩
  · exact squareRow2 ⟨b,h⟩
  · exact squareRow3 ⟨b,h⟩
  · exact squareRow4 ⟨b,h⟩
  · exact squareRow5 ⟨b,h⟩
  · exact squareRow6 ⟨b,h⟩
  · exact squareRow7 ⟨b,h⟩
  · exact squareRow8 ⟨b,h⟩
  · exact squareRow9 ⟨b,h⟩
  · exact squareRow10 ⟨b,h⟩
  · exact squareRow11 ⟨b,h⟩
  · exact squareRow12 ⟨b,h⟩
  · exact squareRow13 ⟨b,h⟩
  · exact squareRow14 ⟨b,h⟩
  · exact squareRow15 ⟨b,h⟩
  · exact squareRow16 ⟨b,h⟩
  · exact squareRow17 ⟨b,h⟩
  · exact squareRow18 ⟨b,h⟩
  · exact squareRow19 ⟨b,h⟩
  · exact squareRow20 ⟨b,h⟩
  · exact squareRow21 ⟨b,h⟩
  · exact squareRow22 ⟨b,h⟩
  · exact squareRow23 ⟨b,h⟩
  · exact squareRow24 ⟨b,h⟩
  · exact squareRow25 ⟨b,h⟩
  · exact squareRow26 ⟨b,h⟩
  · exact squareRow27 ⟨b,h⟩
  · exact squareRow28 ⟨b,h⟩
  · exact squareRow29 ⟨b,h⟩
  · exact squareRow30 ⟨b,h⟩
  · exact squareRow31 ⟨b,h⟩
  · exact squareRow32 ⟨b,h⟩
  · exact squareRow33 ⟨b,h⟩
  · exact squareRow34 ⟨b,h⟩
  · exact squareRow35 ⟨b,h⟩
  · exact squareRow36 ⟨b,h⟩
  · exact squareRow37 ⟨b,h⟩
  · exact squareRow38 ⟨b,h⟩
  · exact squareRow39 ⟨b,h⟩
  · exact squareRow40 ⟨b,h⟩
  · exact squareRow41 ⟨b,h⟩
  · exact squareRow42 ⟨b,h⟩
  · exact squareRow43 ⟨b,h⟩
  · exact squareRow44 ⟨b,h⟩
  · exact squareRow45 ⟨b,h⟩
  · exact squareRow46 ⟨b,h⟩
  · exact squareRow47 ⟨b,h⟩
  · exact squareRow48 ⟨b,h⟩
  · exact squareRow49 ⟨b,h⟩
  · exact squareRow50 ⟨b,h⟩
  · exact squareRow51 ⟨b,h⟩
  · exact squareRow52 ⟨b,h⟩
  · exact squareRow53 ⟨b,h⟩
  · exact squareRow54 ⟨b,h⟩
  · exact squareRow55 ⟨b,h⟩
  · exact squareRow56 ⟨b,h⟩
  · exact squareRow57 ⟨b,h⟩
  · exact squareRow58 ⟨b,h⟩
  · exact squareRow59 ⟨b,h⟩
  · exact squareRow60 ⟨b,h⟩
  · exact squareRow61 ⟨b,h⟩
  · exact squareRow62 ⟨b,h⟩
  · exact squareRow63 ⟨b,h⟩
  · exact squareRow64 ⟨b,h⟩
  · exact squareRow65 ⟨b,h⟩
#print axioms all_blocks
end T20.Octa.Squares
