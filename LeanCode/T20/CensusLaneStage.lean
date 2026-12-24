import T20.CensusLaneToggle
import T20.CensusNetworkLayer
namespace T20.PackedCensus.Lanes
open CAP T20.Hull20 T20.CensusAssociation
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000
def Dists (d : Nat) := d=1 ∨ d=2 ∨ d=4 ∨ d=8 ∨ d=16
def maskFor (d : Nat) := if d=1 ∨ d=2 then 1023 else if d=16 then 15 else 255
def deposited (d c : Nat) := spreadCodes 1 d (c &&& maskFor d)

theorem finite_equiv (d : Nat) (h : Dists d) :
    ∀ c : Fin 1024, deposited d c.val = Net.layerMask d (Net.codeAt d c.val) ∧ deposited d c.val<2^20 := by
  rcases h with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem bounded_code (d c : Nat) : c &&& maskFor d < 1024 := by
  unfold maskFor
  split_ifs <;> exact Nat.and_le_right.trans_lt (by decide)

theorem deposited_eq (d c : Nat) (h : Dists d) :
    deposited d c = Net.layerMask d (Net.codeAt d c) ∧ deposited d c<2^20 := by
  have z := finite_equiv d h ⟨c &&& maskFor d,bounded_code d c⟩
  have eq : Net.codeAt d c = c &&& maskFor d := rfl
  simpa only [deposited,Net.codeAt,maskFor,Nat.and_assoc,Nat.and_self] using z

theorem checked_valid {d c : Nat} (h : Net.checked d c=true) : Net.validMask d (Net.layerMask d c)=true := by
  unfold Net.checked at h
  rw [force_apply] at h
  exact h

theorem admissible (d c : Nat) (hd : Dists d) : Net.validMask d (deposited d c) = true := by
  rw [(deposited_eq d c hd).1]
  apply checked_valid
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · exact allSwitches.one _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide))
  · exact allSwitches.two _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide))
  · exact allSwitches.four _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide))
  · exact allSwitches.eight _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide))
  · exact allSwitches.sixteen _ (Nat.zero_le _) (Nat.and_le_right.trans_lt (by decide))

theorem pselect {n d s : Nat} {c : Nat → Nat} (fc : Fits n c) (sh : s≤8) :
    select (units n) (pack n c) d s = pack n (fun j => deposited d (c j >>> (10*s))) := by
  have mc : maskFor d <1024 := by unfold maskFor;split_ifs <;> decide
  have bound : maskFor d<2^(1024-10*s) := mc.trans_le (show 2^10≤2^(1024-10*s) from Nat.pow_le_pow_right (by decide) (by omega))
  change spreadCodes _ _ ((pack n c >>> (10*s)) &&& (units n * maskFor d)) = _
  rw [uniform,pmasked fc (fun _ _ => mc.trans_le (by decide)) (fun _ _ => bound),
      pspread (fun j _ => (bounded_code d (c j >>> (10*s))).trans_le (by decide))]
  rfl

def scalarStage (g m d : Nat) :=
  Net.toggle (Net.toggle g (m*mask24) d) (PackedCensus.spread m*1048575) (24*d)

theorem scalar_bound {g m d : Nat} (fd : d≤16) (fg : g<2^1024) (fm : m<2^20) :
    scalarStage g m d < 2^1024 := by
  have cm : m*mask24 < 2^480 := (show m*mask24<2^20*2^460 from Nat.mul_lt_mul_of_lt_of_le fm (by decide) (by decide)).trans_le (by decide)
  have rm : PackedCensus.spread m * 1048575 < 2^480 :=
    (show PackedCensus.spread m * 1048575 < 2^460 * 2^20 from Nat.mul_lt_mul_of_lt_of_le (show PackedCensus.spread m < 2^460 from Nat.and_le_right.trans_lt (by decide)) (by decide) (by decide)).trans_le (by decide)
  have tb (x mask step : Nat) (hx : x<2^1024) (hm : mask<2^480) (hs : step≤384) : Net.toggle x mask step<2^1024 := by
    simp only [Net.toggle,force_apply]
    have e : (x ^^^ (x>>>step)) &&& mask < 2^480 := Nat.and_le_right.trans_lt hm
    have l := Nat.xor_lt_two_pow hx (e.trans_le (by decide : 2^480≤(2:Nat)^1024))
    apply Nat.xor_lt_two_pow l
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_lt_mul_of_pos_right e (Nat.two_pow_pos _)).trans_le
      ((Nat.pow_add 2 480 step).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact tb _ _ _ (tb _ _ _ fg cm (by omega)) rm (by omega)

end
end T20.PackedCensus.Lanes
