import T20.Rank.FlagRows
import T20.Rank.MaskPermit
namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Bulk Shares Dihedral128 Dihedral

def NodeCoverage := ∀ i : Fin 128,
  compatible (physical128.cellFlags i) (physical128.nodeFlags i.castSucc)
    (physical128.nodeFlags i.succ) = true

theorem cut16 (w n j : ℕ) (h : j < n) (k : K) :
    (mask16 (trim w (16*n)) j).testBit k.val = w.testBit (16*j+k.val) := by
  have a : k.val<16 := by omega
  have b : 16*j+k.val<16*n := by omega
  simp only [mask16,trim,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
    show (65535:ℕ)=2^16-1 by decide,Nat.testBit_two_pow_sub_one,
    decide_eq_true a,decide_eq_true b,Bool.true_and,Bool.and_true]

theorem covers_eight {u v : ℕ} {z : Fin 128} {k : K} (h : covered u v = true)
    (paid : u.testBit (16*z.val+k.val)=true) (b : Bool) :
    v.testBit (16*(bumpNode z b).val+k.val)=true := by
  obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp h
  cases b
  · exact contained_bit lo paid
  · have bit := contained_bit hi paid
    rw [Nat.testBit_shiftRight] at bit
    change v.testBit (16*(z.val+1)+k.val)=true
    rwa [show 16*(z.val+1)+k.val=16+(16*z.val+k.val) by omega]

theorem marked_nodes (hc : NodeCoverage) (i : Index) (k : K)
    (h : (physical128.cellUse i).testBit k.val = true) : physical128.Selected i k := by
  refine ⟨h,?_⟩
  rw [Tables.cellUse,cut16 _ _ _ (i 2).isLt] at h
  have row := (FaceEnum.all_spec _).mp (hc (i 0)) (i 1)
  simp only [Bool.or_eq_true_iff,Bool.and_eq_true,beq_iff_eq] at row
  obtain ⟨⟨⟨aa,ab⟩,ba⟩,bb⟩ := row.resolve_left (by intro eq; simp [eq] at h)
  intro p
  rw [Tables.nodeUse,cut16 _ _ _ (Tables.index i p 2).isLt]
  apply covers_eight _ h (p.val.testBit 2)
  unfold Tables.index bumpNode
  split_ifs <;> assumption

#print axioms marked_nodes
end
end T20.Rank.Traverse
