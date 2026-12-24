import T20.Independent12.DirectPay
namespace T20.Rank.Traverse.DirectBlocks
noncomputable section
set_option maxHeartbeats 100000
set_option maxRecDepth 12000
set_option Elab.async false

def block (r : Tile.R) (s : Fin 36 → Tape) (k : Nat) :=
  CAP.Enum.allBelow (fun j =>
    let f := Fin.ofNat 36 (j + 3*k)
    DirectPay.inspect r f (s f)) 3

theorem gather {r : Tile.R} {s : Fin 36 → Tape}
    (a0 : block r s 0 = true)
    (a1 : block r s 1 = true)
    (a2 : block r s 2 = true)
    (a3 : block r s 3 = true)
    (a4 : block r s 4 = true)
    (a5 : block r s 5 = true)
    (a6 : block r s 6 = true)
    (a7 : block r s 7 = true)
    (a8 : block r s 8 = true)
    (a9 : block r s 9 = true)
    (a10 : block r s 10 = true)
    (a11 : block r s 11 = true)
    : smallSheet r s := by
  have h : ∀ k, k < 12 → block r s k = true := by
    intro k hk
    interval_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
    · exact a5
    · exact a6
    · exact a7
    · exact a8
    · exact a9
    · exact a10
    · exact a11

  intro f
  have ok := (CAP.Enum.allBelow_iff _ _).mp (h (f.val/3) (by omega)) (f.val%3) (by omega)
  have own : Fin.ofNat 36 (f.val%3 + 3*(f.val/3)) = f := by
    rw [Nat.mod_add_div]
    exact Fin.ext (Nat.mod_eq_of_lt f.isLt)
  change DirectPay.inspect r (Fin.ofNat 36 (f.val%3+3*(f.val/3))) (s (Fin.ofNat 36 (f.val%3+3*(f.val/3)))) = true at ok
  rw [own] at ok
  rw [DirectPay.inspect,DirectPay.work_eq] at ok
  exact Exposed.inspect_ok (r:=r) (f:=f) (t:=s f) ok

#print axioms gather
end
end T20.Rank.Traverse.DirectBlocks
