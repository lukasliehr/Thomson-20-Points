import T20.Rank.Cover
namespace T20.Rank
open Routing
noncomputable section
def start : Fin 5 → Nat := ![0,54,131,1908,2207]
def ids : Nat := fileSlice% "work/rank/prices/index.bin" 0 4658
def proposalIdx (f : Fin 5) (j : Nat) := bytes ids (2*(start f+j)) 2
def descriptor (r : Nat) := bytes requestBank (114*r) 114
def entryFile (r : Nat) := bytes (descriptor r) 0 1
def entryPos (r : Nat) := bytes (descriptor r) 1 4
def entryLevel (r : Nat) := bytes (descriptor r) 5 1
def entryDomain (r : Nat) := bytes (descriptor r) 6 108
def linked (f : Fin 5) (j : Nat) : Prop :=
  let r := proposalIdx f j
  let w := rawEntry f j
  if code w=66 ∨ code w=79 then r=65535 else
    r<1169 ∧ entryFile r=f.val ∧ entryPos r=source f j ∧ entryLevel r=level w ∧ entryDomain r=domain w
noncomputable instance (f j) : Decidable (linked f j) := by unfold linked; dsimp only; infer_instance
set_option maxRecDepth 90000 in
set_option maxHeartbeats 0 in
theorem links : ∀ (f : Fin 5) (j : Fin (eventCount f)), linked f j := by decide +kernel
/-- Every priced record has its own index, and that index names the same physical matrix,
grid level and closed cut box in the original byte stream. -/
theorem bound_address {f : Fin 5} {j : Nat} (u : BoundRequest f j) :
    ∃ r : Fin 1169, r.val=proposalIdx f j ∧ entryFile r=f.val ∧ entryPos r=source f j ∧
      entryLevel r=level (rawEntry f j) ∧ entryDomain r=domain (rawEntry f j) ∧ ∀ k : Fin 952,
      source f j+4*k.val+4 ≤ lengths f := by
  have h := links f ⟨j,u.1⟩
  have pc := u.2.2.1
  have diff : ¬(code (rawEntry f j)=66 ∨ code (rawEntry f j)=79) := by unfold priced at pc; omega
  unfold linked at h; dsimp only at h; rw [if_neg diff] at h
  exact ⟨⟨_,h.1⟩,rfl,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,fun k => by have := k.isLt; have := u.2.2.2; omega⟩
#print axioms bound_address
end
end T20.Rank
