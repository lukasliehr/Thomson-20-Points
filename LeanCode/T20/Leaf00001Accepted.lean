import T20.Leaf00001CoverComplete
import T20.FaceTileBoundN8X0Y0Z0
import T20.FaceTileBoundN16X0Y0Z1
import T20.FaceTileBoundN16X0Y1Z0
import T20.FaceTileBoundN16X0Y1Z1
import T20.FaceTileBoundN16X1Y0Z0
import T20.FaceTileBoundN16X1Y0Z1
import T20.FaceTileBoundN16X1Y1Z0
import T20.FaceTileBoundN16X1Y1Z1
namespace T20.FaceTile.Leaf00001
noncomputable section
def Correct (r : Report) := Columns r.bank (original (table r.level) r.loc)
private theorem consCorrect {r rs} (h : Correct r) (rest : ∀ q∈rs, Correct q) : ∀ q∈r::rs,Correct q := by
  intro q hq; rcases List.mem_cons.mp hq with rfl|hh
  · exact h
  · exact rest _ hh
private theorem src00 : ∀ q∈tileSet00, Correct q := consCorrect (r:=⟨0,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups00_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨0,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups00_1⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨0,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups00_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src01 : ∀ q∈tileSet01, Correct q := consCorrect (r:=⟨1,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups01_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨1,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups01_1⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨1,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups01_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨1,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups01_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src02 : ∀ q∈tileSet02, Correct q := consCorrect (r:=⟨2,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups02_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨2,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups02_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨2,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups02_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨2,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups02_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src03 : ∀ q∈tileSet03, Correct q := consCorrect (r:=⟨3,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups03_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨3,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups03_1⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨3,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups03_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨3,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups03_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src04 : ∀ q∈tileSet04, Correct q := consCorrect (r:=⟨4,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups04_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨4,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups04_1⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨4,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups04_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨4,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups04_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src05 : ∀ q∈tileSet05, Correct q := consCorrect (r:=⟨5,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups05_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨5,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups05_1⟩) boundN16X0Y0Z1 (consCorrect (r:=⟨5,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups05_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨5,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups05_3⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨5,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups05_4⟩) boundN16X1Y1Z1 ((by simp))))))
private theorem src06 : ∀ q∈tileSet06, Correct q := consCorrect (r:=⟨6,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups06_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨6,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups06_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨6,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups06_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨6,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups06_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src07 : ∀ q∈tileSet07, Correct q := consCorrect (r:=⟨7,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups07_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨7,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups07_1⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨7,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups07_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src08 : ∀ q∈tileSet08, Correct q := consCorrect (r:=⟨8,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups08_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨8,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups08_1⟩) boundN16X0Y0Z1 (consCorrect (r:=⟨8,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups08_2⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨8,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups08_3⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨8,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups08_4⟩) boundN16X1Y1Z1 ((by simp))))))
private theorem src09 : ∀ q∈tileSet09, Correct q := consCorrect (r:=⟨9,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups09_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨9,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups09_1⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨9,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups09_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨9,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups09_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src10 : ∀ q∈tileSet10, Correct q := consCorrect (r:=⟨10,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups10_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨10,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups10_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨10,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups10_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨10,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups10_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src11 : ∀ q∈tileSet11, Correct q := consCorrect (r:=⟨11,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups11_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨11,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups11_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨11,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups11_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨11,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups11_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src12 : ∀ q∈tileSet12, Correct q := consCorrect (r:=⟨12,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups12_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨12,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups12_1⟩) boundN16X1Y0Z0 (consCorrect (r:=⟨12,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups12_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨12,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups12_3⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨12,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups12_4⟩) boundN16X1Y1Z1 ((by simp))))))
private theorem src13 : ∀ q∈tileSet13, Correct q := consCorrect (r:=⟨13,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups13_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨13,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups13_1⟩) boundN16X0Y0Z1 (consCorrect (r:=⟨13,16,tileN16X0Y1Z0,bankN16X0Y1Z0,groups13_2⟩) boundN16X0Y1Z0 (consCorrect (r:=⟨13,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups13_3⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨13,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups13_4⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨13,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups13_5⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨13,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups13_6⟩) boundN16X1Y1Z1 ((by simp))))))))
private theorem src14 : ∀ q∈tileSet14, Correct q := consCorrect (r:=⟨14,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups14_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨14,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups14_1⟩) boundN16X0Y0Z1 (consCorrect (r:=⟨14,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups14_2⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨14,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups14_3⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨14,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups14_4⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨14,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups14_5⟩) boundN16X1Y1Z1 ((by simp)))))))
private theorem src15 : ∀ q∈tileSet15, Correct q := consCorrect (r:=⟨15,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups15_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨15,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups15_1⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨15,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups15_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src16 : ∀ q∈tileSet16, Correct q := consCorrect (r:=⟨16,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups16_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨16,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups16_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨16,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups16_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src17 : ∀ q∈tileSet17, Correct q := consCorrect (r:=⟨17,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups17_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨17,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups17_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨17,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups17_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨17,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups17_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src18 : ∀ q∈tileSet18, Correct q := consCorrect (r:=⟨18,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups18_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨18,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups18_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨18,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups18_2⟩) boundN16X1Y1Z0 ((by simp))))
private theorem src19 : ∀ q∈tileSet19, Correct q := consCorrect (r:=⟨19,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups19_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨19,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups19_1⟩) boundN16X1Y0Z0 (consCorrect (r:=⟨19,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups19_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨19,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups19_3⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨19,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups19_4⟩) boundN16X1Y1Z1 ((by simp))))))
private theorem src20 : ∀ q∈tileSet20, Correct q := consCorrect (r:=⟨20,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups20_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨20,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups20_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨20,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups20_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨20,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups20_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src21 : ∀ q∈tileSet21, Correct q := consCorrect (r:=⟨21,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups21_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨21,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups21_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨21,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups21_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src22 : ∀ q∈tileSet22, Correct q := consCorrect (r:=⟨22,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups22_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨22,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups22_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨22,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups22_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src23 : ∀ q∈tileSet23, Correct q := consCorrect (r:=⟨23,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups23_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨23,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups23_1⟩) boundN16X0Y0Z1 (consCorrect (r:=⟨23,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups23_2⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨23,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups23_3⟩) boundN16X1Y0Z1 ((by simp)))))
private theorem src24 : ∀ q∈tileSet24, Correct q := consCorrect (r:=⟨24,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups24_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨24,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups24_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨24,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups24_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨24,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups24_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src25 : ∀ q∈tileSet25, Correct q := consCorrect (r:=⟨25,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups25_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨25,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups25_1⟩) boundN16X0Y0Z1 (consCorrect (r:=⟨25,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups25_2⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨25,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups25_3⟩) boundN16X1Y0Z0 (consCorrect (r:=⟨25,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups25_4⟩) boundN16X1Y0Z1 ((by simp))))))
private theorem src26 : ∀ q∈tileSet26, Correct q := consCorrect (r:=⟨26,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups26_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨26,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups26_1⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨26,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups26_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src27 : ∀ q∈tileSet27, Correct q := consCorrect (r:=⟨27,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups27_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨27,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups27_1⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨27,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups27_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨27,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups27_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src28 : ∀ q∈tileSet28, Correct q := consCorrect (r:=⟨28,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups28_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨28,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups28_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨28,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups28_2⟩) boundN16X1Y1Z1 ((by simp))))
private theorem src29 : ∀ q∈tileSet29, Correct q := consCorrect (r:=⟨29,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups29_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨29,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups29_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨29,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups29_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨29,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups29_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src30 : ∀ q∈tileSet30, Correct q := consCorrect (r:=⟨30,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups30_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨30,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups30_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨30,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups30_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨30,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups30_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src31 : ∀ q∈tileSet31, Correct q := consCorrect (r:=⟨31,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups31_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨31,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups31_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨31,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups31_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨31,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups31_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src32 : ∀ q∈tileSet32, Correct q := consCorrect (r:=⟨32,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups32_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨32,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups32_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨32,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups32_2⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨32,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups32_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src33 : ∀ q∈tileSet33, Correct q := consCorrect (r:=⟨33,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups33_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨33,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups33_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨33,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups33_2⟩) boundN16X1Y0Z0 (consCorrect (r:=⟨33,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups33_3⟩) boundN16X1Y1Z0 (consCorrect (r:=⟨33,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups33_4⟩) boundN16X1Y1Z1 ((by simp))))))
private theorem src34 : ∀ q∈tileSet34, Correct q := consCorrect (r:=⟨34,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups34_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨34,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups34_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨34,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups34_2⟩) boundN16X1Y0Z1 (consCorrect (r:=⟨34,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups34_3⟩) boundN16X1Y1Z1 ((by simp)))))
private theorem src35 : ∀ q∈tileSet35, Correct q := consCorrect (r:=⟨35,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups35_0⟩) boundN8X0Y0Z0 (consCorrect (r:=⟨35,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups35_1⟩) boundN16X0Y1Z1 (consCorrect (r:=⟨35,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups35_2⟩) boundN16X1Y1Z1 ((by simp))))
theorem bound_all (f : Fin 36) : ∀ q∈tileSet f, Correct q := by
  fin_cases f
  · exact src00
  · exact src01
  · exact src02
  · exact src03
  · exact src04
  · exact src05
  · exact src06
  · exact src07
  · exact src08
  · exact src09
  · exact src10
  · exact src11
  · exact src12
  · exact src13
  · exact src14
  · exact src15
  · exact src16
  · exact src17
  · exact src18
  · exact src19
  · exact src20
  · exact src21
  · exact src22
  · exact src23
  · exact src24
  · exact src25
  · exact src26
  · exact src27
  · exact src28
  · exact src29
  · exact src30
  · exact src31
  · exact src32
  · exact src33
  · exact src34
  · exact src35
theorem accepted (f : Fin 36) (r : Report) (hr : r∈tileSet f) (g : Group) (hg : g∈r.groups) (j : Lane)
    (sel : selected g.mask j=true) (w : Corner → ℝ) (hn : ∀ i, 0≤w i) (h1 : ∑ i,w i=1)
    (support : 0 ≤ ∑ c,w c*((original (table r.level) r.loc).support c j:ℝ)) :
    ((face r.which r.level r.loc).threshold:ℝ) ≤ ∑ c,w c*value (face r.which r.level r.loc) (original (table r.level) r.loc) c j :=
  mean_of_run _ _ _ _ _ _ (bound_all f r hr) stripes_checked (tile_checks f r hr) _ hg _ sel _ hn h1 support
#print axioms accepted
#print axioms covered
end
end T20.FaceTile.Leaf00001
