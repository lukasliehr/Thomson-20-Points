import T20.TerminalDomainData
import T20.ReferencePenalty
import T20.MarkedChain

namespace T20.TerminalDomain
open ReferenceHull CaseGeometry
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000

def hullBand (m : Nat) (i j : Fin 20) := Pair.Bern.productBand (Pair.slot m (min i j).val (max i j).val)

theorem hullBand_sound {m : Nat} {Y : Config} (h : Hull m Y) (i j : Fin 20) (hi : i ≠ j) :
    product Y i j ∈ Set.Icc ((hullBand m i j).1:ℝ) ((hullBand m i j).2:ℝ) := by
  rcases lt_or_gt_of_ne hi with hij|hji
  · simpa [hullBand,min_eq_left hij.le,max_eq_right hij.le] using h.pairs i j hij
  · simpa [hullBand,min_eq_right hji.le,max_eq_left hji.le,product,real_inner_comm (Y i) (Y j)] using h.pairs j i hji

def Includes (outer inner : ℚ × ℚ) := outer.1 ≤ inner.1 ∧ inner.2 ≤ outer.2
instance (outer inner : ℚ × ℚ) : Decidable (Includes outer inner) := inferInstanceAs (Decidable (_ ∧ _))

theorem includes_sound {outer inner : ℚ × ℚ} (h : Includes outer inner) {t : ℝ}
    (ht : t ∈ Set.Icc (inner.1:ℝ) (inner.2:ℝ)) : t ∈ Set.Icc (outer.1:ℝ) (outer.2:ℝ) :=
  ⟨((Rat.cast_le (K:=ℝ)).mpr h.1).trans ht.1,ht.2.trans ((Rat.cast_le (K:=ℝ)).mpr h.2)⟩

def pairIndex (i j : Fin 20) := i.val * (39-i.val)/2 + j.val-i.val-1

theorem octa_includes : ∀ i j : Fin 20, i < j →
    Includes boxOcta[pairIndex i j]! (hullBand mask5 i j) := by decide +kernel

theorem octa_domain (Y : Config) (h : Hull mask5 Y) (i j : Fin 20) (ij : i<j) :
    product Y i j ∈ Set.Icc (boxOcta[pairIndex i j]!.1:ℝ) (boxOcta[pairIndex i j]!.2:ℝ) :=
  includes_sound (octa_includes i j ij) (hullBand_sound h i j ij.ne)

theorem w25_includes : ∀ i j : Fin 20, i < j →
    Includes boxW25[orbit i j]! (hullBand mask0 (sourcePerm i) (sourcePerm j)) := by decide +kernel

theorem w25_domain (Y : Config) (h : Hull mask0 Y) : InBox boxW25 (Y ∘ sourcePerm) := by
  intro i j ij
  exact includes_sound (w25_includes i j ij) (hullBand_sound h _ _ (sourcePerm.injective.ne ij.ne))

#print axioms octa_domain
#print axioms w25_domain
end
end T20.TerminalDomain
