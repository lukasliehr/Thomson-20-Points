import T20.Rank.BulkLinesPage00
import T20.Rank.BulkLinesPage01
import T20.Rank.BulkLinesPage02
import T20.Rank.BulkLinesPage03
import T20.Rank.BulkLinesPage04
import T20.Rank.BulkLinesPage05
import T20.Rank.BulkLinesPage06
import T20.Rank.BulkLinesPage07
import T20.Rank.BulkLinesPage08
import T20.Rank.BulkLinesPage09
import T20.Rank.BulkLinesPage10
import T20.Rank.BulkLinesPage11
import T20.Rank.BulkLinesPage12
import T20.Rank.BulkLinesPage13
import T20.Rank.BulkLinesPage14
import T20.Rank.BulkLinesPage15
import T20.Rank.BulkLinesPage16
import T20.Rank.BulkLinesPage17
import T20.Rank.BulkLinesPage18

namespace T20.Rank.Bulk.Words
noncomputable def record (i : Nat) := (if Nat.blt i 576 then (if Nat.blt i 256 then (if Nat.blt i 128 then (if Nat.blt i 64 then page00 i else page01 i) else (if Nat.blt i 192 then page02 i else page03 i)) else (if Nat.blt i 384 then (if Nat.blt i 320 then page04 i else page05 i) else (if Nat.blt i 448 then page06 i else (if Nat.blt i 512 then page07 i else page08 i)))) else (if Nat.blt i 896 then (if Nat.blt i 704 then (if Nat.blt i 640 then page09 i else page10 i) else (if Nat.blt i 768 then page11 i else (if Nat.blt i 832 then page12 i else page13 i))) else (if Nat.blt i 1024 then (if Nat.blt i 960 then page14 i else page15 i) else (if Nat.blt i 1088 then page16 i else (if Nat.blt i 1152 then page17 i else page18 i)))))
end T20.Rank.Bulk.Words
