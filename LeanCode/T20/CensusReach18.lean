import T20.CensusInitial6
import T20.CensusInitial7
import T20.CensusInitial8
import T20.CensusInitial9
import T20.CensusInitial10
import T20.CensusLayer11
import T20.CensusLayer12
import T20.CensusLayer13
import T20.CensusLayer14
import T20.CensusLayer15
import T20.CensusLayer16
import T20.CensusLayer17
namespace T20.PackedCensus
open T20.Hull20
noncomputable section
private def banks18 : Nat → Nat → Nat
 | 6, j => bank6 j
 | 7, j => bank7 j
 | 8, j => bank8 j
 | 9, j => bank9 j
 | 10, j => bank10 j
 | 11, j => bank11 j
 | 12, j => bank12 j
 | 13, j => bank13 j
 | 14, j => bank14 j
 | 15, j => bank15 j
 | 16, j => bank16 j
 | 17, j => bank17 j
 | 18, j => bank18 j
 | _, _ => 0
private def counts18 : Nat → Nat
 | 6 => 1
 | 7 => 1
 | 8 => 2
 | 9 => 4
 | 10 => 10
 | 11 => 25
 | 12 => 87
 | 13 => 313
 | 14 => 1357
 | 15 => 6243
 | 16 => 30901
 | 17 => 153402
 | 18 => 499656
 | _ => 0
private theorem fits18 (n i : Nat) : banks18 n i < 2^(24*n) := by
  unfold banks18
  split
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact CAP.slot_lt _ _ _
  · exact Nat.two_pow_pos _
theorem archive18 {G : AdjTable} (stack : Stack 18 G) (mesh : Mesh G) (size : (support G).card=18)
    (keep : Census.histAllowed 18 (Census.histogram G)=true) : ∃ i < 499656, Same (T20.CensusAssociation.laneGraph 24 (bank18 i)) G := by
  apply reach_banks banks18 counts18 ⟨0,by decide,real_octahedron⟩ (fun n i _ => fits18 n i) 18 (by decide) _ stack mesh size (by decide) keep
  intro n lo hi
  interval_cases n
  · exact initial6
  · exact initial7
  · exact initial8
  · exact initial9
  · exact initial10
  · exact fun j hj H split _ => layer11 hj H split
  · exact fun j hj H split _ => layer12 hj H split
  · exact fun j hj H split _ => layer13 hj H split
  · exact fun j hj H split keep => layer14 hj H split keep
  · exact fun j hj H split keep => layer15 hj H split keep
  · exact fun j hj H split keep => layer16 hj H split keep
  · exact fun j hj H split keep => layer17 hj H split keep
#print axioms archive18
end
end T20.PackedCensus
