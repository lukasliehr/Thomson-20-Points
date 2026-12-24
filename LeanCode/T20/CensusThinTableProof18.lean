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
private theorem pat18At0Agree (k : Nat) : Thin.pat18At0 k=(Profile.pat18At0).lookup k := rfl
private theorem pat18At1Agree (k : Nat) : Thin.pat18At1 k=(Profile.pat18At1).lookup k := rfl
private theorem pat18At2Agree (k : Nat) : Thin.pat18At2 k=(Profile.pat18At2).lookup k := rfl
private theorem pat18At3Agree (k : Nat) : Thin.pat18At3 k=(Profile.pat18At3).lookup k := rfl
private theorem pat18At4Agree (k : Nat) : Thin.pat18At4 k=(Profile.pat18At4).lookup k := rfl
private theorem pat18At5Agree (k : Nat) : Thin.pat18At5 k=(Profile.pat18At5).lookup k := rfl
private theorem pat18At6Agree (k : Nat) : Thin.pat18At6 k=(Profile.pat18At6).lookup k := rfl
private theorem pat18At7Agree (k : Nat) : Thin.pat18At7 k=(Profile.pat18At7).lookup k := rfl
private theorem pat18At8Agree (k : Nat) : Thin.pat18At8 k=(Profile.pat18At8).lookup k := rfl
private theorem pat18At9Agree (k : Nat) : Thin.pat18At9 k=(Profile.pat18At9).lookup k := rfl
private theorem pat18At10Agree (k : Nat) : Thin.pat18At10 k=(Profile.pat18At10).lookup k := rfl
private theorem pat18At11Agree (k : Nat) : Thin.pat18At11 k=(Profile.pat18At11).lookup k := rfl
private theorem pat18At12Agree (k : Nat) : Thin.pat18At12 k=(Profile.pat18At12).lookup k := rfl
private theorem pat18At13Agree (k : Nat) : Thin.pat18At13 k=(Profile.pat18At13).lookup k := rfl
private theorem pat18At14Agree (k : Nat) : Thin.pat18At14 k=(Profile.pat18At14).lookup k := rfl
private theorem pat18At15Agree (k : Nat) : Thin.pat18At15 k=(Profile.pat18At15).lookup k := rfl
private theorem pat18At16Agree (k : Nat) : Thin.pat18At16 k=(Profile.pat18At16).lookup k := rfl
private theorem pat18At17Agree (k : Nat) : Thin.pat18At17 k=(Profile.pat18At17).lookup k := rfl
private theorem pat18At18Agree (k : Nat) : Thin.pat18At18 k=(Profile.pat18At18).lookup k := rfl
private theorem pat18At19Agree (k : Nat) : Thin.pat18At19 k=(Profile.pat18At19).lookup k := rfl
private theorem pat18At20Agree (k : Nat) : Thin.pat18At20 k=(Profile.pat18At20).lookup k := rfl
private theorem pat18At21Agree (k : Nat) : Thin.pat18At21 k=(Profile.pat18At21).lookup k := rfl
private theorem pat18At22Agree (k : Nat) : Thin.pat18At22 k=(Profile.pat18At22).lookup k := rfl
private theorem pat18At23Agree (k : Nat) : Thin.pat18At23 k=(Profile.pat18At23).lookup k := rfl
private theorem pat18At24Agree (k : Nat) : Thin.pat18At24 k=(Profile.pat18At24).lookup k := rfl
private theorem pat18At25Agree (k : Nat) : Thin.pat18At25 k=(Profile.pat18At25).lookup k := rfl
private theorem pat18At26Agree (k : Nat) : Thin.pat18At26 k=(Profile.pat18At26).lookup k := rfl
private theorem pat18At27Agree (k : Nat) : Thin.pat18At27 k=(Profile.pat18At27).lookup k := rfl
private theorem pat18At28Agree (k : Nat) : Thin.pat18At28 k=(Profile.pat18At28).lookup k := rfl
private theorem pat18At29Agree (k : Nat) : Thin.pat18At29 k=(Profile.pat18At29).lookup k := rfl
private theorem pat18At30Agree (k : Nat) : Thin.pat18At30 k=(Profile.pat18At30).lookup k := rfl
private theorem pat18At31Agree (k : Nat) : Thin.pat18At31 k=(Profile.pat18At31).lookup k := rfl
private theorem pat18At32Agree (k : Nat) : Thin.pat18At32 k=(Profile.pat18At32).lookup k := rfl
private theorem pat18At33Agree (k : Nat) : Thin.pat18At33 k=(Profile.pat18At33).lookup k := rfl
private theorem pat18At34Agree (k : Nat) : Thin.pat18At34 k=(Profile.pat18At34).lookup k := rfl
private theorem pat18At35Agree (k : Nat) : Thin.pat18At35 k=(Profile.pat18At35).lookup k := rfl
theorem tree18Agree (k : Nat) : Thin.tree18 k=(Profile.tree18).lookup k := (branch 1107465416 _ _ _ _ (branch 37787848 _ _ _ _ (branch 5313732 _ _ _ _ (branch 3253350 _ _ _ _ (branch 2300039 _ _ _ _ pat18At0Agree pat18At1Agree) (branch 4237415 _ _ _ _ pat18At2Agree pat18At3Agree)) (branch 34866407 _ _ _ _ (branch 34712646 _ _ _ _ pat18At4Agree pat18At5Agree) (branch 35788967 _ _ _ _ pat18At6Agree (branch 36742280 _ _ _ _ pat18At7Agree pat18At8Agree)))) (branch 1073976485 _ _ _ _ (branch 68263076 _ _ _ _ (branch 67309765 _ _ _ _ pat18At9Agree pat18At10Agree) (branch 69247140 _ _ _ _ pat18At11Agree pat18At12Agree)) (branch 1075052807 _ _ _ _ (branch 1074899047 _ _ _ _ pat18At13Agree pat18At14Agree) (branch 1075975367 _ _ _ _ pat18At15Agree (branch 1107311657 _ _ _ _ pat18At16Agree pat18At17Agree))))) (branch 34393460964 _ _ _ _ (branch 34359849030 _ _ _ _ (branch 1109433542 _ _ _ _ (branch 1108418725 _ _ _ _ pat18At18Agree pat18At19Agree) (branch 2147651813 _ _ _ _ pat18At20Agree pat18At21Agree)) (branch 34360956100 _ _ _ _ (branch 34360802340 _ _ _ _ pat18At22Agree pat18At23Agree) (branch 34361909412 _ _ _ _ pat18At24Agree (branch 34393307204 _ _ _ _ pat18At25Agree pat18At26Agree)))) (branch 1099512752260 _ _ _ _ (branch 68719489162 _ _ _ _ (branch 35433493609 _ _ _ _ pat18At27Agree pat18At28Agree) (branch 1099511798949 _ _ _ _ pat18At29Agree pat18At30Agree)) (branch 35184372197516 _ _ _ _ (branch 1099513767076 _ _ _ _ pat18At31Agree pat18At32Agree) (branch 35184373212326 _ _ _ _ pat18At33Agree (branch 1125899906950309 _ _ _ _ pat18At34Agree pat18At35Agree)))))) k
theorem centers18Agree (k : Nat) : Thin.masks18 k=(Restriction.masks18).lookup k := rfl
end T20.PackedCensus.Thin
