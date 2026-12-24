import T20.Rank.MaskPrice
import T20.FaceLive8
import T20.FaceLive16
import T20.FaceLive32
import T20.FaceLive64
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Bulk FaceWide FaceBinning
def low : Level → Layer := ![layer8,layer16,layer32,layer64]

def LowPos (d : ℕ) (p : Position) := p.x < 2^d ∧ p.y < 2^d ∧ p.z < 2^d
instance (d : ℕ) (p : Position) : Decidable (LowPos d p) := by unfold LowPos; infer_instance

theorem positive (l : Level) (p : Position) (bound : LowPos l.val p) :
    liveTest (low l) l.val p = true := by
  let x : Fin (2^l.val) := ⟨p.x,bound.1⟩
  let y : Fin (2^l.val) := ⟨p.y,bound.2.1⟩
  let z : Fin (2^l.val) := ⟨p.z,bound.2.2⟩
  have h (u : Level) (a b c : Fin (2^u.val)) :
      liveTest (low u) u.val ⟨a.val,b.val,c.val⟩ = true := by
    fin_cases u
    · exact live8 a b c
    · exact live16 a b c
    · exact live32 a b c
    · exact live64 a b c
  exact h l x y z

def blank (t : Tape) (a : Nat) (d : Nat) (p : Position) :=
  t.inactive a &&& positiveBits d p == 0

theorem blank_sound (l : Level) {t : Tape} {a : Nat} {p : Position}
    (bound : LowPos l.val p) (ok : blank t a l.val p = true)
    (j : Lane) (inactive : (t.inactive a).testBit j.val = true) :
    readE (low l) p j 0 < 0 := by
  have eq : t.inactive a &&& positiveBits l.val p = 0 := beq_iff_eq.mp ok
  have z := congrArg (fun v : ℕ => v.testBit j.val) eq
  simp only [Nat.testBit_and,inactive,source_live (positive l p bound),Bool.true_and,
    Nat.zero_testBit,decide_eq_false_iff_not,not_le] at z
  exact z

structure Strip (L : Layer) (w x : ℕ) where
  data : ℕ → Kernel.Table
  bind : ∀ y z, y<w → z<w → Backed L ⟨x,y,z⟩ (data (y*w+z))

def strip {p : FaceSparse.Panel} (v : Plane.Bank p) :
    Strip v.layer (FaceSparse.width p) p.x where
  data := v.data
  bind y z hy hz := by
    let w := FaceSparse.width p
    have hn : y*w+z < w*w := by
      calc
        _ < (y+1)*w := by rw [Nat.succ_mul];exact Nat.add_lt_add_left hz _
        _ ≤ _ := Nat.mul_le_mul_right _ hy
    have h := backed_bank v hn
    have tag : FaceSparse.pos p (y*w+z) = ⟨p.x,y,z⟩ := by
      have hw : 0 < w := by omega
      have e := (Nat.div_mod_unique (a:=y*w+z) (d:=y) (c:=z) hw).mpr
        ⟨by rw [Nat.mul_comm w y,Nat.add_comm],hz⟩
      simp only [FaceSparse.pos,show FaceSparse.width p = w from rfl,e.1,e.2]
    rw [tag] at h
    exact h

#print axioms blank_sound
#print axioms strip
end
end T20.Rank.Traverse
