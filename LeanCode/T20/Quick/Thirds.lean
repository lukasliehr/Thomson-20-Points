import T20.Quick.Pay
namespace T20.Quick
open T20.Rank T20.Rank.Traverse
theorem thirds {r : Tile.R} {s : Fin 36 → Tape} (a : block 12 r s 0 = true) (b : block 12 r s 1 = true)
    (c : block 12 r s 2 = true) : smallSheet r s :=
  gather (n:=12) (m:=3) rfl fun k hk => by
    interval_cases k
    · exact a
    · exact b
    · exact c
#print axioms thirds
end T20.Quick
