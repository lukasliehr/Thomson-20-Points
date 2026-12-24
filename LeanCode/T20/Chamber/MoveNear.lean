import T20.Chamber.MoveCaps
namespace T20.Chamber.Move.Local
open Finset CaseGeometry Tile FaceBinning
open T20.Rank.Tile (Knot Controls Scale weights knotOf point possible Estimates checkLine subindex)
open T20.Rank.Bulk (Pays)
noncomputable section

open T20.Rank.Bulk (here slot slot_index)
open FaceTile

def location (r : R) (Y : Config) (f : Fin 36) (i : Index) :=
  ∀ a : A, (qk 32 (i a).val:ℝ) ≤ Tile.prod r Y (Tile.pick r f a) ∧
    Tile.prod r Y (Tile.pick r f a) ≤ (qk 32 ((i a).val+1):ℝ)

theorem knots_low (v : Level) (x : Fin 128) :
    (qk (sub v) (subindex v.castSucc x):ℝ) ≤ (qk 32 x.val:ℝ) := by
  have e := T20.Rank.Tile.knots v.castSucc x
  rw [←Tile.stage,e.2.1.symm]
  exact Rat.cast_le.mpr e.2.2.2.1

theorem acceptPair {r : R} {Y : Config} {f : Fin 36} {i : Index} (s : Trial r Y)
    (loc : location r Y f i) (v : Level) (a b : A) (ne : a≠b) :
    (forbidden v.val (here v.castSucc i) a b).testBit (slot v.castSucc i).val = false := by
  rw [forbidden_at,slot_index,slot_index]
  apply Bool.eq_false_iff.mpr
  intro bad
  have hb (c : A) : subindex v.castSucc (i c) < 4*sub v := by
    rw [←Tile.stage]
    exact (T20.Rank.Tile.knots v.castSucc (i c)).1
  have lim : 4*sub v ≤ 64 := by
    have all : ∀ d : Level, 4*sub d ≤ 64 := by decide +kernel
    exact all v
  have high := cap_index v ⟨_,lt_of_lt_of_le (hb a) lim⟩ ⟨_,lt_of_lt_of_le (hb b) lim⟩
    (hb a) (hb b) bad
  have bound := (Rat.cast_le (K:=ℝ)).mpr high
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] at bound
  have lo (c : A) := (knots_low v (i c)).trans (loc c).1
  have strict : Tile.prod r Y (Tile.pick r f a)+Tile.prod r Y (Tile.pick r f b) < 1.53 :=
    adjacent_cap s.1 f ne
  linarith only [bound,lo a,lo b,strict]

theorem clear {r : R} {Y : Config} {f : Fin 36} {i : Index} (s : Trial r Y)
    (loc : location r Y f i) (v : Level) :
    (reject v.val (here v.castSucc i)).testBit (slot v.castSucc i).val = false := by
  rw [reject,Nat.testBit_or,Nat.testBit_or,acceptPair s loc v 0 1 (by decide),
    acceptPair s loc v 0 2 (by decide),acceptPair s loc v 1 2 (by decide)]
  rfl

#print axioms clear
end
end T20.Chamber.Move.Local
