import T20.DihedralFast
import T20.FacePilot16Data
namespace T20.Dihedral
noncomputable section
def err16 (i j k : Fin 16) (field : ℕ) :=
  Support8.readI32 (FacePilot16.Data.err i) ((j.val*16+k.val)*19+field)
def loss16 (i j k : Fin 16) (a : Fin 3) (e : Fin 4) := err16 i j k (7+4*a.val+e.val)
def fastCheck (m i j k : Nat) (hm : 0 < m) (a : Fin 3) (e : Fin 4) (loss : ℤ) : Bool :=
  let q := rotated (fastBin m i hm) (fastBin m j hm) (fastBin m k hm) a
  let B := fastBudget (2*e.val+1) q.1 q.2.1 q.2.2
  decide (B.l≤ loss*B.d)
theorem fastCheck_sound (m i j k : Nat) (hm : 0 < m) (a : Fin 3) (e : Fin 4) (loss : ℤ)
    (ok : fastCheck m i j k hm a e loss = true) : costAt m i j k a e ≤ (loss:ℚ) := by
  let q := rotated (fastBin m i hm) (fastBin m j hm) (fastBin m k hm) a
  let B := fastBudget (2*e.val+1) q.1 q.2.1 q.2.2
  have bound : B.l ≤ loss*B.d := of_decide_eq_true ok
  have sign : (0:ℚ)<B.d := by exact_mod_cast B.pos
  have eq := congrArg CertRange.R.lo (fast_correct (2*e.val+1) q.1 q.2.1 q.2.2)
  have read : B.read.lo ≤ (loss:ℚ) := (div_le_iff₀ sign).mpr (by exact_mod_cast bound)
  rw [show B.read.lo=budget (2*e.val+1) (decode q.1) (decode q.2.1) (decode q.2.2) from eq] at read
  unfold costAt
  dsimp only [q,rotated] at read ⊢
  split_ifs at read ⊢ <;> simpa only [bin_eq] using read

def check16 (i j k : Fin 16) : Prop := 0 ≤ err16 i j k 0 → ∀ a e,
    fastCheck 4 i j k (by decide) a e (loss16 i j k a e) = true
noncomputable instance (i j k : Fin 16) : Decidable (check16 i j k) := by unfold check16; infer_instance
end
end T20.Dihedral
