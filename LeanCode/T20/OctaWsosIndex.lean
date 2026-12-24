import T20.OctaBalance
namespace T20.Octa.WsosIndex
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem bankCheck : (List.range 1140).all (fun n => decide ((WsosData.roles[n]!).1 < 66)) = true := by decide +kernel
theorem banks_valid (t : Fin 1140) : (sourceRole t).1 < 66 :=
  of_decide_eq_true (List.all_eq_true.mp bankCheck t.val (List.mem_range.mpr t.isLt))
private theorem all_weights : (List.range 66).all (fun k => (WsosData.banks[k]!).all (fun b => decide (b.w<9))) = true := by decide +kernel
theorem weights_valid (r : Fin 66) : (WsosData.banks[r.val]!).all (fun b => decide (b.w<9))=true :=
  List.all_eq_true.mp all_weights r.val (List.mem_range.mpr r.isLt)
end T20.Octa.WsosIndex
