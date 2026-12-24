import T20.RankGrid.CubeBank
import T20.GridSymmetricCuts
namespace T20.RankAngles
open FineCells
noncomputable section
def CubeLink (i j k : ℕ) : Prop :=
  ((visitBanks[i]!).testBit (8*(128*j+k))=true → 0 ≤ field 32 j k 0 (rawCubeBanks[i]!) → maskO i j k=true) ∧
  maskO i j k=maskO j k i ∧ maskO i j k=maskO i k j ∧
  (maskO i j k=true → sameFields 32 j k (rawCubeBanks[i]!) (invCubeBanks[i]!) k i (rawCubeBanks[j]!) (invCubeBanks[j]!) nextAxis ∧
    sameFields 32 j k (rawCubeBanks[i]!) (invCubeBanks[i]!) k j (rawCubeBanks[i]!) (invCubeBanks[i]!) flipAxis)
instance (i j k) : Decidable (CubeLink i j k) := by unfold CubeLink; infer_instance
theorem from_sorted
    (sorted : ∀ i j k : Fin 128,i≤j → j≤k → maskO i.val j.val k.val=true →
      angular 32 i.val j.val k.val (rawCubeBanks[i.val]!) (invCubeBanks[i.val]!))
    (link : ∀ i j k : Fin 128,CubeLink i.val j.val k.val)
    (i j k : Fin 128) (visited : (visitBanks[i.val]!).testBit (8*(128*j.val+k.val))=true) :
    angular 32 i.val j.val k.val (rawCubeBanks[i.val]!) (invCubeBanks[i.val]!) := by
  let P (i j k : Fin 128) := maskO i.val j.val k.val=true →
    angular 32 i.val j.val k.val (rawCubeBanks[i.val]!) (invCubeBanks[i.val]!)
  have rot (i j k : Fin 128) (f : P i j k) : P j k i := by
    intro marked
    have h := link i j k
    have old := h.2.1.trans marked
    exact rotate_cut (f old) (h.2.2.2 old).1
  have sw (i j k : Fin 128) (f : P i j k) : P i k j := by
    intro marked
    have h := link i j k
    have old := h.2.2.1.trans marked
    exact flip_cut (f old) (h.2.2.2 old).2
  have all := sorted_cover P sorted rot sw i j k
  intro active
  exact all ((link i j k).1 visited active) active
#print axioms from_sorted
end
end T20.RankAngles
