import T20.PairBounds
import T20.PairTables
import T20.PairStaged
namespace T20.Pair
set_option maxRecDepth 50000
set_option maxHeartbeats 0
noncomputable def allColumns (d : ℕ) : Bool :=
  (List.range 84).all fun k => columnOK (14*2^d) ((tables d)[k]!)
theorem columns_all : ∀ d : Fin 5, allColumns (d.val+2) = true := by decide +kernel

theorem selected_ok (d : ℕ) (hd : 2 ≤ d) (hd' : d ≤ 6) (s : ℕ) (hs : s < 12) (k : Fin 7) :
    columnOK (14*2^d) ((tables d)[7*s+k.val]!) = true := by
  let i : Fin 5 := ⟨d-2,by omega⟩
  have he : i.val + 2 = d := by dsimp [i]; omega
  have ok := columns_all i
  rw [he] at ok
  exact List.all_eq_true.mp ok _ (List.mem_range.mpr (by have := k.isLt; omega))

theorem fee_bound (fs idx : ℕ) : |(T20.Routing.bytes fs (8*idx) 8 : ℤ)-2^63| ≤ 2^63 := by
  have hn : T20.Routing.bytes fs (8*idx) 8 ≤ 2^64-1 := Nat.and_le_right
  apply abs_le.mpr
  norm_num at hn ⊢
  omega
#print axioms selected_ok
end T20.Pair
