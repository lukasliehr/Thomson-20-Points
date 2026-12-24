import T20.CensusBijection
import T20.RoutingAccess
namespace T20.CensusAssociation
open CAP CAP.Enum T20.Hull20 T20.Routing
noncomputable section
def hit (q bank : Nat) (j : Nat) :=
  frcN (takeLE bank (88*j) 88) fun w =>
  frcN (takeLE w 0 2) fun idx =>
  match addressed[idx/128]? with
  | none => false
  | some a => Nat.blt (idx%128) a.block.size &&
      frcN (takeLE a.block.masks (80*(idx%128)) 80) fun g =>
      frcN (targetRow q) fun t =>
      frcN (takeLE w 2 60) fun al =>
      frcN (takeLE w 62 13) fun p =>
      frcN (takeLE w 75 13) fun inv => graphOK t g al p inv

def Routed (q : Nat) := ∃ a ∈ addressed, ∃ i < a.block.size,
  Assigned a i ∧ Same (laneGraph 24 (targetRow q)) (laneGraph 32 (bytes a.block.masks (80*i) 80))

theorem hit_sound {q w j : Nat} (h : hit q w j = true) : Routed q := by
  unfold hit at h
  simp only [CAP.frcN] at h
  split at h
  · contradiction
  · rename_i a he
    have m := List.mem_of_getElem? he
    obtain ⟨bound,ok⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨a,m,_,Nat.blt_eq.mp bound,every_assignment a m _ (Nat.blt_eq.mp bound),graphOK_sound ok⟩

def inverseBlock (start size buf : Nat) := allBelow (fun j => hit (start+j) buf j) size

theorem inverseBlock_sound {start size buf : Nat} (h : inverseBlock start size buf = true)
    {i : Nat} (lo : start ≤ i) (hi : i < start+size) : Routed i :=
  have e := hit_sound ((allBelow_iff _ _).mp h (i-start) (by omega))
  (show start+(i-start)=i by omega) ▸ e

end
end T20.CensusAssociation
