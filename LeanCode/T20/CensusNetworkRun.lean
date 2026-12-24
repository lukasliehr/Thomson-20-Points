import T20.CensusNetworkSound
namespace T20.PackedCensus.Net
open T20.Hull20 T20.CensusAssociation CAP
noncomputable section

def sequence : List (Nat → Nat) → Nat → Nat
 | [], g => g
 | f::fs, g => frcN (f g) (sequence fs)
def steps (c : Nat) := [
  (fun g => stage g 1 (codeAt 1 c)), (fun g => stage g 2 (codeAt 2 (c>>>10))),
  (fun g => stage g 4 (codeAt 4 (c>>>20))), (fun g => stage g 8 (codeAt 8 (c>>>30))),
  (fun g => stage g 16 (codeAt 16 (c>>>40))), (fun g => stage g 8 (codeAt 8 (c>>>50))),
  (fun g => stage g 4 (codeAt 4 (c>>>60))), (fun g => stage g 2 (codeAt 2 (c>>>70))),
  (fun g => stage g 1 (codeAt 1 (c>>>80)))]
def permuted (g c : Nat) := sequence (steps c) g
def Preserves (f : Nat → Nat) := ∀ g, Same (laneGraph 24 (f g)) (laneGraph 24 g)
theorem sequence_sound (fs : List (Nat → Nat)) (h : ∀ f ∈ fs, Preserves f) : Preserves (sequence fs) := by
  induction fs with
  | nil => exact fun _ => ⟨Equiv.refl _,fun _ _ => rfl⟩
  | cons f fs ih =>
    intro g
    rw [sequence,force_apply]
    exact same_trans (ih (fun j hj => h j (List.mem_cons_of_mem f hj)) _)
      (h f List.mem_cons_self g)

structure Stages : Prop where
  one : Codes 1 0 1024
  two : Codes 2 0 1024
  four : Codes 4 0 256
  eight : Codes 8 0 256
  sixteen : Codes 16 0 16
theorem Stages.complete (h : Stages) (c : Nat) : Preserves (fun g => permuted g c) := by
  apply sequence_sound
  simp only [steps,List.forall_mem_cons,List.forall_mem_nil,and_true]
  have at1 (k g) := stage_sound g 1 (codeAt 1 k) (h.one _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide)))
  have at2 (k g) := stage_sound g 2 (codeAt 2 k) (h.two _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide)))
  have at4 (k g) := stage_sound g 4 (codeAt 4 k) (h.four _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide)))
  have at8 (k g) := stage_sound g 8 (codeAt 8 k) (h.eight _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide)))
  have at16 (k g) := stage_sound g 16 (codeAt 16 k) (h.sixteen _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide)))
  exact ⟨at1 _,at2 _,at4 _,at8 _,at16 _,at8 _,at4 _,at2 _,at1 _,fun _ bad => nomatch bad⟩
end
end T20.PackedCensus.Net
