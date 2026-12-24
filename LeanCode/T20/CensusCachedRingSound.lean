import T20.CensusCachedOps
import T20.CensusTagSound
import T20.CensusFillOrder
import T20.CensusThinBridge
namespace T20.PackedCensus.Cached
open T20.Hull20 T20.CensusAssociation CAP CAP.Enum
noncomputable section

theorem match_sound {count i jobs total : Nat} {D : Thin.RingData} {s r : Nat} (hi : i<20)
  (h : matchOne true count i jobs total D s r=true) :
    Incidence.matchOne count i jobs total (Thin.geometry D) s r=true := by
  simp only [matchOne,force_apply,Bool.and_eq_true,ite_true] at h
  unfold Incidence.matchOne
  simp only [force_apply,Bool.and_eq_true]
  refine ⟨h.1,?_⟩
  have q := arc_small (s:=s) (r:=r) D.prefixes hi
  exact Fused.tag_ok h.2 (Nat.and_le_right.trans_lt (by decide)) (by omega) q.1 q.2

theorem short_sem {count n g pat jobs total : Nat} {i : Vertex} {D : Thin.RingData} (hn : n<20)
    (ok : ring true true count n g i.val (degrees g 20) pat jobs total D=true) :
    ∃ E : PackedCensus.RingData, Incidence.checkedRing count n g i.val (degrees g 20) pat jobs total E=true := by
  obtain ⟨good,words⟩ := Bool.and_eq_true_iff.mp ok
  apply PartialOrder.short_sound (D:=Thin.geometry D) (n:=n) (g:=g) (i:=i) hn
  unfold PartialOrder.shortRing
  refine Bool.and_eq_true_iff.mpr ⟨good,?_⟩
  unfold PartialOrder.rest
  simp only [force_apply] at words ⊢
  apply (allBelow_iff _ _).mpr
  intro s hs
  obtain ⟨covered,matched⟩ := Bool.and_eq_true_iff.mp ((allBelow_iff _ _).mp words s hs)
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · simpa only [Thin.basis_eq,Thin.test_eq,Thin.pos_eq,show (Thin.geometry D).degree=D.degree from rfl] using covered
  · rw [Bool.or_eq_true] at matched ⊢
    refine matched.imp_right (fun tests => ?_)
    apply (allBelow_iff _ _).mpr
    intro r hr
    have t := (allBelow_iff _ _).mp tests r hr
    rw [Bool.or_eq_true] at t ⊢
    exact t.imp_right (match_sound i.isLt)
end
end T20.PackedCensus.Cached
