import T20.RoutingInput
namespace T20.Rank
noncomputable def picks : Nat := fileSlice% "work/rank/intersections.bin" 0 9216
noncomputable def openWords : Nat := fileSlice% "work/rank/intersections.bin" 9216 10368
end T20.Rank
