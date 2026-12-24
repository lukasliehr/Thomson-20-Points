import T20.Rank.Trees
namespace T20.Rank
open FaceQueue
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem main4 : walk 2 (eventCount 2) 0 [preBox 0] = true := by decide +kernel
theorem base5 : walk 3 (eventCount 3) 0 [preBox 1] = true := by decide +kernel
theorem exact_opens : ∀ j : Fin (eventCount 2), (code (rawEntry 2 j)=79 ↔ j.val ∈ pendingEvents) := by decide +kernel
theorem main5_closed : ∀ j : Fin (eventCount 3), code (rawEntry 3 j)≠79 := by decide +kernel
theorem extra4_closed : ∀ j : Fin (eventCount 4), code (rawEntry 4 j)≠79 := by decide +kernel

def intersectionAt (p : Fin 68) := reps[p.val]!
def beginAt (p : Nat) := orbitRoots[p]?.getD (eventCount 4)
theorem extra_trees : ∀ p : Fin 68,
    beginAt p.val < beginAt (p.val+1) ∧ beginAt (p.val+1) ≤ eventCount 4 ∧
    walk 4 (beginAt (p.val+1)-beginAt p.val) (beginAt p.val) [(intersectionAt p).2.2] = true := by decide +kernel

theorem shape : eventCount 0=54 ∧ eventCount 1=77 ∧ eventCount 2=1777 ∧ eventCount 3=299 ∧ eventCount 4=122 ∧
    pendingEvents.length=96 ∧ reps.length=68 ∧ orbitRoots.length=68 ∧ beginAt 0=0 ∧
    List.map (fun f : Fin 5 => ((List.range (eventCount f)).countP (fun j => code (rawEntry f j)==72),
       (List.range (eventCount f)).countP (fun j => code (rawEntry f j)==76))) [0,1,2,3,4] =
      [(0,0),(0,0),(247,546),(44,106),(47,48)] := by decide +kernel
#print axioms main4
#print axioms extra_trees
end T20.Rank
