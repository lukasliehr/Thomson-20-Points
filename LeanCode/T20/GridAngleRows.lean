import T20.GridAngle
import CAP.Core.Force
import CAP.Enum.ListSound
namespace T20.GridAngle
noncomputable section

def angularWord (raw : ℕ) (k field : ℕ) : ℕ := (raw >>> (32*(16*k+field))) &&& (2^32-1)
def pointOK (m i j k raw : ℕ) : Bool :=
  verified m i j k (angularWord raw k 0) && verified m j k i (angularWord raw k 1) &&
    verified m k i j (angularWord raw k 2)
def rowOK (m i j raw : ℕ) : Bool := CAP.frcN raw fun v => CAP.Enum.allBelow (fun k => pointOK m i j k v) (4*m+1)

def actualBounds (m i j k raw : ℕ) : Prop :=
  let B := fun n θ => ((n:ℕ):ℝ)/S < Real.arccos θ ∧ Real.arccos θ < ((n:ℝ)+1)/S
  B (angularWord raw k 0) (physical m i j k) ∧ B (angularWord raw k 1) (physical m j k i) ∧
    B (angularWord raw k 2) (physical m k i j)

theorem fromRow {m i j raw : ℕ} (h : rowOK m i j raw = true) (k : ℕ) (hk : k < 4*m+1) :
    actualBounds m i j k raw := by
  change CAP.Enum.allBelow (fun k => pointOK m i j k raw) (4*m+1) = true at h
  have t := (CAP.Enum.allBelow_iff _ _).mp h k hk
  obtain ⟨h12,h3⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h12
  exact ⟨sound h1,sound h2,sound h3⟩
end
end T20.GridAngle
