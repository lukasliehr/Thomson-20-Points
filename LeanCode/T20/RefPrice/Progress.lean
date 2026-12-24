import T20.Chamber.TriBuckets
import T20.RefPrice.Final
import T20.RefPrice.TripleProof
import T20.RefPrice.Fast
import T20.RefPrice.Map00
import T20.RefPrice.MarkedComplete
import T20.RefPrice.Map01
import T20.RefPrice.Complete01
import T20.RefPrice.Map02
import T20.RefPrice.Complete02
import T20.RefPrice.Map03
import T20.RefPrice.Complete03
import T20.RefPrice.Map04
import T20.RefPrice.Complete04
import T20.RefPrice.Map05
import T20.RefPrice.Complete05
import T20.RefPrice.Map06
import T20.RefPrice.Complete06
import T20.RefPrice.Map07
import T20.RefPrice.Complete07
import T20.RefPrice.Map08
import T20.RefPrice.Complete08
import T20.RefPrice.Map09
import T20.RefPrice.Complete09
import T20.RefPrice.Map10
import T20.RefPrice.Complete10
import T20.RefPrice.Map11
import T20.RefPrice.Complete11
import T20.RefPrice.Map12
import T20.RefPrice.FineComplete

namespace T20.ReferenceStage.Price
open T20.Chamber T20.Chamber.Price
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

structure Gaps : Prop where

theorem Gaps.case0 (_h : Gaps) : Witness (.mark 0) := marked_proof

theorem Gaps.case1 (_h : Gaps) : Witness (.mark 1) := Book1.provedPrice

theorem Gaps.case2 (_h : Gaps) : Witness (.mark 2) := Book2.provedPrice

theorem Gaps.case3 (_h : Gaps) : Witness (.mark 3) := Book3.provedPrice

theorem Gaps.case4 (_h : Gaps) : Witness (.mark 4) := Book4.provedPrice

theorem Gaps.case5 (_h : Gaps) : Witness (.mark 5) := Book5.provedPrice

theorem Gaps.case6 (_h : Gaps) : Witness (.mark 6) := Book6.provedPrice

theorem Gaps.case7 (_h : Gaps) : Witness (.mark 7) := Book7.provedPrice

theorem Gaps.case8 (_h : Gaps) : Witness (.mark 8) := Book8.provedPrice

theorem Gaps.case9 (_h : Gaps) : Witness (.mark 9) := Book9.provedPrice

theorem Gaps.case10 (_h : Gaps) : Witness (.mark 10) := Book10.provedPrice

theorem Gaps.case11 (_h : Gaps) : Witness .coarse := Book11.provedPrice

theorem Gaps.case12 (_h : Gaps) : Witness .fine := fine_proof

theorem Gaps.close (h : Gaps) : ∀ q,Witness q := by
  intro q
  cases q with
  | coarse => exact h.case11
  | fine => exact h.case12
  | mark r =>
    fin_cases r
    · exact h.case0
    · exact h.case1
    · exact h.case2
    · exact h.case3
    · exact h.case4
    · exact h.case5
    · exact h.case6
    · exact h.case7
    · exact h.case8
    · exact h.case9
    · exact h.case10

#print axioms Gaps.close
end
end T20.ReferenceStage.Price
