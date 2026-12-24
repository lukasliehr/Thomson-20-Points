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
private theorem pat17At0Agree (k : Nat) : Thin.pat17At0 k=(Profile.pat17At0).lookup k := rfl
private theorem pat17At1Agree (k : Nat) : Thin.pat17At1 k=(Profile.pat17At1).lookup k := rfl
private theorem pat17At2Agree (k : Nat) : Thin.pat17At2 k=(Profile.pat17At2).lookup k := rfl
private theorem pat17At3Agree (k : Nat) : Thin.pat17At3 k=(Profile.pat17At3).lookup k := rfl
private theorem pat17At4Agree (k : Nat) : Thin.pat17At4 k=(Profile.pat17At4).lookup k := rfl
private theorem pat17At5Agree (k : Nat) : Thin.pat17At5 k=(Profile.pat17At5).lookup k := rfl
private theorem pat17At6Agree (k : Nat) : Thin.pat17At6 k=(Profile.pat17At6).lookup k := rfl
private theorem pat17At7Agree (k : Nat) : Thin.pat17At7 k=(Profile.pat17At7).lookup k := rfl
private theorem pat17At8Agree (k : Nat) : Thin.pat17At8 k=(Profile.pat17At8).lookup k := rfl
private theorem pat17At9Agree (k : Nat) : Thin.pat17At9 k=(Profile.pat17At9).lookup k := rfl
private theorem pat17At10Agree (k : Nat) : Thin.pat17At10 k=(Profile.pat17At10).lookup k := rfl
private theorem pat17At11Agree (k : Nat) : Thin.pat17At11 k=(Profile.pat17At11).lookup k := rfl
private theorem pat17At12Agree (k : Nat) : Thin.pat17At12 k=(Profile.pat17At12).lookup k := rfl
private theorem pat17At13Agree (k : Nat) : Thin.pat17At13 k=(Profile.pat17At13).lookup k := rfl
private theorem pat17At14Agree (k : Nat) : Thin.pat17At14 k=(Profile.pat17At14).lookup k := rfl
private theorem pat17At15Agree (k : Nat) : Thin.pat17At15 k=(Profile.pat17At15).lookup k := rfl
private theorem pat17At16Agree (k : Nat) : Thin.pat17At16 k=(Profile.pat17At16).lookup k := rfl
private theorem pat17At17Agree (k : Nat) : Thin.pat17At17 k=(Profile.pat17At17).lookup k := rfl
private theorem pat17At18Agree (k : Nat) : Thin.pat17At18 k=(Profile.pat17At18).lookup k := rfl
private theorem pat17At19Agree (k : Nat) : Thin.pat17At19 k=(Profile.pat17At19).lookup k := rfl
private theorem pat17At20Agree (k : Nat) : Thin.pat17At20 k=(Profile.pat17At20).lookup k := rfl
private theorem pat17At21Agree (k : Nat) : Thin.pat17At21 k=(Profile.pat17At21).lookup k := rfl
private theorem pat17At22Agree (k : Nat) : Thin.pat17At22 k=(Profile.pat17At22).lookup k := rfl
private theorem pat17At23Agree (k : Nat) : Thin.pat17At23 k=(Profile.pat17At23).lookup k := rfl
private theorem pat17At24Agree (k : Nat) : Thin.pat17At24 k=(Profile.pat17At24).lookup k := rfl
private theorem pat17At25Agree (k : Nat) : Thin.pat17At25 k=(Profile.pat17At25).lookup k := rfl
private theorem pat17At26Agree (k : Nat) : Thin.pat17At26 k=(Profile.pat17At26).lookup k := rfl
private theorem pat17At27Agree (k : Nat) : Thin.pat17At27 k=(Profile.pat17At27).lookup k := rfl
private theorem pat17At28Agree (k : Nat) : Thin.pat17At28 k=(Profile.pat17At28).lookup k := rfl
private theorem pat17At29Agree (k : Nat) : Thin.pat17At29 k=(Profile.pat17At29).lookup k := rfl
private theorem pat17At30Agree (k : Nat) : Thin.pat17At30 k=(Profile.pat17At30).lookup k := rfl
private theorem pat17At31Agree (k : Nat) : Thin.pat17At31 k=(Profile.pat17At31).lookup k := rfl
private theorem pat17At32Agree (k : Nat) : Thin.pat17At32 k=(Profile.pat17At32).lookup k := rfl
private theorem pat17At33Agree (k : Nat) : Thin.pat17At33 k=(Profile.pat17At33).lookup k := rfl
private theorem pat17At34Agree (k : Nat) : Thin.pat17At34 k=(Profile.pat17At34).lookup k := rfl
private theorem pat17At35Agree (k : Nat) : Thin.pat17At35 k=(Profile.pat17At35).lookup k := rfl
private theorem pat17At36Agree (k : Nat) : Thin.pat17At36 k=(Profile.pat17At36).lookup k := rfl
private theorem pat17At37Agree (k : Nat) : Thin.pat17At37 k=(Profile.pat17At37).lookup k := rfl
private theorem pat17At38Agree (k : Nat) : Thin.pat17At38 k=(Profile.pat17At38).lookup k := rfl
private theorem pat17At39Agree (k : Nat) : Thin.pat17At39 k=(Profile.pat17At39).lookup k := rfl
private theorem pat17At40Agree (k : Nat) : Thin.pat17At40 k=(Profile.pat17At40).lookup k := rfl
private theorem pat17At41Agree (k : Nat) : Thin.pat17At41 k=(Profile.pat17At41).lookup k := rfl
private theorem pat17At42Agree (k : Nat) : Thin.pat17At42 k=(Profile.pat17At42).lookup k := rfl
private theorem pat17At43Agree (k : Nat) : Thin.pat17At43 k=(Profile.pat17At43).lookup k := rfl
private theorem pat17At44Agree (k : Nat) : Thin.pat17At44 k=(Profile.pat17At44).lookup k := rfl
private theorem pat17At45Agree (k : Nat) : Thin.pat17At45 k=(Profile.pat17At45).lookup k := rfl
private theorem pat17At46Agree (k : Nat) : Thin.pat17At46 k=(Profile.pat17At46).lookup k := rfl
private theorem pat17At47Agree (k : Nat) : Thin.pat17At47 k=(Profile.pat17At47).lookup k := rfl
private theorem pat17At48Agree (k : Nat) : Thin.pat17At48 k=(Profile.pat17At48).lookup k := rfl
private theorem pat17At49Agree (k : Nat) : Thin.pat17At49 k=(Profile.pat17At49).lookup k := rfl
private theorem pat17At50Agree (k : Nat) : Thin.pat17At50 k=(Profile.pat17At50).lookup k := rfl
private theorem pat17At51Agree (k : Nat) : Thin.pat17At51 k=(Profile.pat17At51).lookup k := rfl
theorem tree17Agree (k : Nat) : Thin.tree17 k=(Profile.tree17).lookup k := (branch 34393428198 _ _ _ _ (branch 1077941476 _ _ _ _ (branch 68261062 _ _ _ _ (branch 35817703 _ _ _ _ (branch 4358407 _ _ _ _ pat17At0Agree (branch 34833640 _ _ _ _ pat17At1Agree pat17At2Agree)) (branch 36801768 _ _ _ _ pat17At3Agree (branch 38800644 _ _ _ _ pat17At4Agree pat17At5Agree))) (branch 101719236 _ _ _ _ (branch 69275878 _ _ _ _ pat17At6Agree (branch 70321447 _ _ _ _ pat17At7Agree pat17At8Agree)) (branch 1075850345 _ _ _ _ (branch 102795557 _ _ _ _ pat17At9Agree pat17At10Agree) (branch 1076004105 _ _ _ _ pat17At11Agree pat17At12Agree)))) (branch 2147680553 _ _ _ _ (branch 1109462280 _ _ _ _ (branch 1108355204 _ _ _ _ pat17At13Agree (branch 1108478214 _ _ _ _ pat17At14Agree pat17At15Agree)) (branch 1140921574 _ _ _ _ pat17At16Agree (branch 1141967140 _ _ _ _ pat17At17Agree pat17At18Agree))) (branch 34360800324 _ _ _ _ (branch 2148664617 _ _ _ _ pat17At19Agree (branch 2181138724 _ _ _ _ pat17At20Agree pat17At21Agree)) (branch 34361968903 _ _ _ _ (branch 34360984839 _ _ _ _ pat17At22Agree pat17At23Agree) (branch 34362983722 _ _ _ _ pat17At24Agree pat17At25Agree))))) (branch 1100585380009 _ _ _ _ (branch 35467072773 _ _ _ _ (branch 34426947876 _ _ _ _ (branch 34394412261 _ _ _ _ pat17At26Agree (branch 34395427078 _ _ _ _ pat17At27Agree pat17At28Agree)) (branch 35433583845 _ _ _ _ pat17At29Agree (branch 35434567914 _ _ _ _ pat17At30Agree pat17At31Agree))) (branch 1099512873252 _ _ _ _ (branch 68720532708 _ _ _ _ pat17At32Agree (branch 1099512719492 _ _ _ _ pat17At33Agree pat17At34Agree)) (branch 1099545255110 _ _ _ _ (branch 1099513857317 _ _ _ _ pat17At35Agree pat17At36Agree) (branch 1099546269925 _ _ _ _ pat17At37Agree pat17At38Agree)))) (branch 35184406699240 _ _ _ _ (branch 35184373179559 _ _ _ _ (branch 1100586425575 _ _ _ _ pat17At39Agree (branch 35184372195493 _ _ _ _ pat17At40Agree pat17At41Agree)) (branch 35184374194375 _ _ _ _ pat17At42Agree (branch 35184405653676 _ _ _ _ pat17At43Agree pat17At44Agree))) (branch 1125899908024614 _ _ _ _ (branch 35218731835626 _ _ _ _ pat17At45Agree (branch 1125899907040549 _ _ _ _ pat17At46Agree pat17At47Agree)) (branch 36028797019099406 _ _ _ _ (branch 1125899940467976 _ _ _ _ pat17At48Agree pat17At49Agree) (branch 1152921504606889158 _ _ _ _ pat17At50Agree pat17At51Agree)))))) k
theorem centers17Agree (k : Nat) : Thin.masks17 k=(Restriction.masks17).lookup k := rfl
end T20.PackedCensus.Thin
