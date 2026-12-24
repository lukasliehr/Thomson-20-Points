import T20.Rank.BulkLines
import T20.Rank.BulkLinesCheck

namespace T20.Rank.Bulk
open Tile
noncomputable section

def Entry (r : Tile.R) :=
  ∀ (f : Fin 36) (l : Tile.Scale) (i : Tile.Index), l.val ≤ lineDepth r →
    ∀ a : Tile.A, Tile.checkLine (Tile.knotOf l i a) (Tile.coefficients r f a)
      (endpoints l (rankLines r f l) i a) = true

def Covers (a b : Nat) :=
  ∀ r : Tile.R, a ≤ r.val → r.val < b → Entry r

theorem Covers.join {a b c : Nat} (x : Covers a b) (y : Covers b c) : Covers a c :=
  fun r lo hi => (lt_or_ge r.val b).elim (x r lo) (fun h => y r h hi)

theorem intoEntry {r : Tile.R} (ok : Block.all r (Words.record r.val) = true) : Entry r :=
  fun f l i hl a => Block.checked ok f l i hl a

theorem singleton (a : Nat) (ok : Block.all (Fin.ofNat 1169 a) (Words.record a) = true) :
    Covers a (a+1) := by
  intro r lo hi
  have e : a = r.val := by omega
  have h : Fin.ofNat 1169 a = r := Fin.ext ((Nat.mod_eq_of_lt (show a < 1169 by omega)).trans e)
  rw [h,e] at ok
  exact intoEntry ok

#print axioms singleton
end
end T20.Rank.Bulk
