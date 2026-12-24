import T20.CensusTagCore
import T20.CensusBatchRing
namespace T20.PackedCensus.Fused
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section
set_option exponentiation.threshold 2048

theorem tag_parts {w k i m a : Nat} (ok : Nat.land w (CAP.mask 65)=tagVal k i m a)
    (hk : k<2^20) (hi : i<32) (hm : m<2^20) (ha : a<2^20) :
    Batch.idx w=k ∧ Batch.field w 60 31=i ∧ Batch.field w 20 1048575=m ∧ Batch.field w 40 1048575=a := by
  change (w &&& CAP.mask 65)=_ at ok
  rw [CAP.mask_eq,Nat.and_two_pow_sub_one_eq_mod] at ok
  unfold tagVal at ok
  change (w &&& (2^20-1))=k ∧ ((w>>>60) &&& (2^5-1))=i ∧ ((w>>>20) &&& (2^20-1))=m ∧ ((w>>>40) &&& (2^20-1))=a
  simp only [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  simp only [Nat.shiftLeft_eq,Nat.reducePow] at *
  omega

theorem tag_ok {jobs total j k i m a : Nat} (ok : compactTag jobs total j k i m a=true)
    (hk : k<2^20) (hi : i<32) (hm : m<2^20) (ha : a<2^20) :
    Batch.matchTag jobs total j k i m a=true := by
  obtain ⟨bound,e⟩ := Bool.and_eq_true_iff.mp ok
  have parts := tag_parts (Nat.eq_of_beq_eq_true e) hk hi hm ha
  unfold Batch.matchTag
  rw [bound,Bool.true_and,force_apply]
  simp only [Bool.and_eq_true,Nat.beq_eq]
  exact ⟨⟨⟨parts.1,parts.2.1⟩,parts.2.2.1⟩,parts.2.2.2⟩
end
end T20.PackedCensus.Fused
