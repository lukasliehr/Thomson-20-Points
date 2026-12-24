import T20.Rank.BandPrice
import CAP.Enum.ListSound
namespace T20.Rank.Bands
open FaceQueue Routing CAP
noncomputable section
def initTable : ℕ := fileSlice% "work/rank/prices/base-fee-bounds.bin" 0 1520
def baseWord (g : Fin 2) (p : H) := bytes initTable (4*(190*g.val+p.val)) 4
def rowFits (g : Fin 2) (p : H) :=
  (baseWord g p=0 → isEdge g p=true) ∧
  (isEdge g p=false → (bytes (baseWord g p) 0 2:ℤ) ≤ initialLow g p+4096 ∧
    initialHigh g p+4096 ≤ (bytes (baseWord g p) 2 2:ℤ))
instance (g p) : Decidable (rowFits g p) := by unfold rowFits;infer_instance
set_option maxHeartbeats 0
set_option maxRecDepth 80000
theorem initial : ∀ g p,rowFits g p := by decide +kernel

def entryCheck (d paid base tag i : ℕ) : Bool :=
  Nat.beq base 0 ||
    ((Nat.ble (lowIdx paid i) (bytes base 0 2) || decide (improved d tag (lowIdx paid i))) &&
     (Nat.ble (bytes base 2 2) (highIdx paid i) ||
       (Nat.ble 5837 (highIdx paid i) && Nat.beq (mode tag) 2 && decide (impossible d tag))))
def fullCheck (r : R) : Bool :=
  CAP.frcN (entryDomain r) fun d => CAP.frcN (pricesFor r) fun paid =>
    CAP.Enum.allBelow (fun i => entryCheck d paid (baseWord (graph r) (Fin.ofNat 190 i))
      (entry (graph r) (Fin.ofNat 190 i)) i) 190

theorem full_sound {r : R} (h : fullCheck r=true) : ∀ p,priceBounds r p := by
  intro p off
  have init := initial (graph r) p
  simp only [fullCheck,frcN] at h
  have test := (CAP.Enum.allBelow_iff _ _).mp h p.val p.isLt
  simp only [show Fin.ofNat 190 p.val=p from Fin.ext (Nat.mod_eq_of_lt p.isLt),entryCheck,
    Bool.or_eq_true_iff,Bool.and_eq_true_iff,Nat.beq_eq,Nat.ble_eq,decide_eq_true_eq] at test
  have ok := test.resolve_left fun e => Bool.false_ne_true (off.symm.trans (init.1 e))
  obtain ⟨l,u⟩ := init.2 off
  constructor
  · rcases ok.1 with b|b
    · left;exact le_trans (by exact_mod_cast b) l
    · exact Or.inr b
  · rcases ok.2 with b|b
    · left;exact le_trans u (by exact_mod_cast b)
    · exact Or.inr ⟨b.1.1,b.1.2,b.2⟩
#print axioms full_sound
end
end T20.Rank.Bands
