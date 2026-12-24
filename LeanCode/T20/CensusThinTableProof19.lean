import T20.CensusThinTables
import T20.CensusPatterns
import T20.CensusBudgetLayer
namespace T20.PackedCensus.Thin
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
private theorem branch (pivot : Nat) (l r : Nat → Nat) (a b : Restriction.MaskTree)
    (lp : ∀ k, l k=a.lookup k) (rp : ∀ k, r k=b.lookup k) (k : Nat) :
    (if k<pivot then l k else r k) = (Restriction.MaskTree.bin pivot a b).lookup k := by
  rw [Restriction.MaskTree.lookup]
  split <;> first | exact lp _ | exact rp _
private theorem pat19At0Agree (k : Nat) : Thin.pat19At0 k=(Profile.pat19At0).lookup k := rfl
private theorem pat19At1Agree (k : Nat) : Thin.pat19At1 k=(Profile.pat19At1).lookup k := rfl
private theorem pat19At2Agree (k : Nat) : Thin.pat19At2 k=(Profile.pat19At2).lookup k := rfl
private theorem pat19At3Agree (k : Nat) : Thin.pat19At3 k=(Profile.pat19At3).lookup k := rfl
private theorem pat19At4Agree (k : Nat) : Thin.pat19At4 k=(Profile.pat19At4).lookup k := rfl
private theorem pat19At5Agree (k : Nat) : Thin.pat19At5 k=(Profile.pat19At5).lookup k := rfl
private theorem pat19At6Agree (k : Nat) : Thin.pat19At6 k=(Profile.pat19At6).lookup k := rfl
private theorem pat19At7Agree (k : Nat) : Thin.pat19At7 k=(Profile.pat19At7).lookup k := rfl
private theorem pat19At8Agree (k : Nat) : Thin.pat19At8 k=(Profile.pat19At8).lookup k := rfl
private theorem pat19At9Agree (k : Nat) : Thin.pat19At9 k=(Profile.pat19At9).lookup k := rfl
private theorem pat19At10Agree (k : Nat) : Thin.pat19At10 k=(Profile.pat19At10).lookup k := rfl
private theorem pat19At11Agree (k : Nat) : Thin.pat19At11 k=(Profile.pat19At11).lookup k := rfl
private theorem pat19At12Agree (k : Nat) : Thin.pat19At12 k=(Profile.pat19At12).lookup k := rfl
private theorem pat19At13Agree (k : Nat) : Thin.pat19At13 k=(Profile.pat19At13).lookup k := rfl
private theorem pat19At14Agree (k : Nat) : Thin.pat19At14 k=(Profile.pat19At14).lookup k := rfl
theorem tree19Agree (k : Nat) : Thin.tree19 k=(Profile.tree19).lookup k := (branch 35667973 _ _ _ _ (branch 3255366 _ _ _ _ (branch 1348740 _ _ _ _ pat19At0Agree (branch 2302053 _ _ _ _ pat19At1Agree pat19At2Agree)) (branch 33822853 _ _ _ _ (branch 4270183 _ _ _ _ pat19At3Agree pat19At4Agree) (branch 34745413 _ _ _ _ pat19At5Agree pat19At6Agree))) (branch 1074993319 _ _ _ _ (branch 1073886249 _ _ _ _ (branch 35821733 _ _ _ _ pat19At7Agree pat19At8Agree) (branch 1074839561 _ _ _ _ pat19At9Agree pat19At10Agree)) (branch 34360804357 _ _ _ _ (branch 1076899945 _ _ _ _ pat19At11Agree pat19At12Agree) (branch 34361849925 _ _ _ _ pat19At13Agree pat19At14Agree)))) k
theorem centers19Agree (k : Nat) : Thin.masks19 k=(Restriction.masks19).lookup k := rfl
end T20.PackedCensus.Thin
