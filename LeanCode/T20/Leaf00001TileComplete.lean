import T20.Leaf00001Tile00
import T20.Leaf00001Tile01
import T20.Leaf00001Tile02
import T20.Leaf00001Tile03
import T20.Leaf00001Tile04
import T20.Leaf00001Tile05
import T20.Leaf00001Tile06
import T20.Leaf00001Tile07
import T20.Leaf00001Tile08
import T20.Leaf00001Tile09
import T20.Leaf00001Tile10
import T20.Leaf00001Tile11
import T20.Leaf00001Tile12
import T20.Leaf00001Tile13
import T20.Leaf00001Tile14
import T20.Leaf00001Tile15
import T20.Leaf00001Tile16
import T20.Leaf00001Tile17
import T20.Leaf00001Tile18
import T20.Leaf00001Tile19
import T20.Leaf00001Tile20
import T20.Leaf00001Tile21
import T20.Leaf00001Tile22
import T20.Leaf00001Tile23
import T20.Leaf00001Tile24
import T20.Leaf00001Tile25
import T20.Leaf00001Tile26
import T20.Leaf00001Tile27
import T20.Leaf00001Tile28
import T20.Leaf00001Tile29
import T20.Leaf00001Tile30
import T20.Leaf00001Tile31
import T20.Leaf00001Tile32
import T20.Leaf00001Tile33
import T20.Leaf00001Tile34
import T20.Leaf00001Tile35
import T20.Leaf00001Line00
import T20.Leaf00001Line01
import T20.Leaf00001Line02
import T20.Leaf00001Line03
import T20.Leaf00001Line04
import T20.Leaf00001Line05
import T20.Leaf00001Line06
import T20.Leaf00001Line07
import T20.Leaf00001Line08
import T20.Leaf00001Line09
import T20.Leaf00001Line10
import T20.Leaf00001Line11
import T20.Leaf00001Line12
import T20.Leaf00001Line13
import T20.Leaf00001Line14
import T20.Leaf00001Line15
import T20.Leaf00001Line16
import T20.Leaf00001Line17
import T20.Leaf00001Line18
import T20.Leaf00001Line19
import T20.Leaf00001Line20
import T20.Leaf00001Line21
import T20.Leaf00001Line22
import T20.Leaf00001Line23
import T20.Leaf00001Line24
import T20.Leaf00001Line25
import T20.Leaf00001Line26
import T20.Leaf00001Line27
import T20.Leaf00001Line28
import T20.Leaf00001Line29
import T20.Leaf00001Line30
import T20.Leaf00001Line31
import T20.Leaf00001Line32
import T20.Leaf00001Line33
import T20.Leaf00001Line34
import T20.Leaf00001Line35
namespace T20.FaceTile.Leaf00001
set_option maxRecDepth 60000
set_option maxHeartbeats 0
structure Report where
  which : Fin 36
  level : Nat
  loc : Position
  bank : Payload
  groups : List Group
def Checks (r : Report) := run (face r.which r.level r.loc) (decode r.bank stripes) r.groups = true
private theorem chain {r rs} (h : Checks r) (hs : ∀ q∈rs, Checks q) : ∀ q∈r::rs,Checks q := by
  intro q hq; rcases List.mem_cons.mp hq with rfl|hh
  · exact h
  · exact hs _ hh
noncomputable def tileSet00 : List Report := [⟨0,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups00_0⟩,⟨0,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups00_1⟩,⟨0,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups00_2⟩]
theorem checked00 : ∀ q∈tileSet00, Checks q := chain (r:=⟨0,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups00_0⟩) pass00_0 (chain (r:=⟨0,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups00_1⟩) pass00_1 (chain (r:=⟨0,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups00_2⟩) pass00_2 ((by simp))))
noncomputable def tileSet01 : List Report := [⟨1,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups01_0⟩,⟨1,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups01_1⟩,⟨1,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups01_2⟩,⟨1,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups01_3⟩]
theorem checked01 : ∀ q∈tileSet01, Checks q := chain (r:=⟨1,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups01_0⟩) pass01_0 (chain (r:=⟨1,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups01_1⟩) pass01_1 (chain (r:=⟨1,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups01_2⟩) pass01_2 (chain (r:=⟨1,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups01_3⟩) pass01_3 ((by simp)))))
noncomputable def tileSet02 : List Report := [⟨2,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups02_0⟩,⟨2,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups02_1⟩,⟨2,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups02_2⟩,⟨2,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups02_3⟩]
theorem checked02 : ∀ q∈tileSet02, Checks q := chain (r:=⟨2,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups02_0⟩) pass02_0 (chain (r:=⟨2,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups02_1⟩) pass02_1 (chain (r:=⟨2,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups02_2⟩) pass02_2 (chain (r:=⟨2,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups02_3⟩) pass02_3 ((by simp)))))
noncomputable def tileSet03 : List Report := [⟨3,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups03_0⟩,⟨3,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups03_1⟩,⟨3,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups03_2⟩,⟨3,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups03_3⟩]
theorem checked03 : ∀ q∈tileSet03, Checks q := chain (r:=⟨3,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups03_0⟩) pass03_0 (chain (r:=⟨3,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups03_1⟩) pass03_1 (chain (r:=⟨3,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups03_2⟩) pass03_2 (chain (r:=⟨3,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups03_3⟩) pass03_3 ((by simp)))))
noncomputable def tileSet04 : List Report := [⟨4,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups04_0⟩,⟨4,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups04_1⟩,⟨4,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups04_2⟩,⟨4,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups04_3⟩]
theorem checked04 : ∀ q∈tileSet04, Checks q := chain (r:=⟨4,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups04_0⟩) pass04_0 (chain (r:=⟨4,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups04_1⟩) pass04_1 (chain (r:=⟨4,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups04_2⟩) pass04_2 (chain (r:=⟨4,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups04_3⟩) pass04_3 ((by simp)))))
noncomputable def tileSet05 : List Report := [⟨5,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups05_0⟩,⟨5,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups05_1⟩,⟨5,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups05_2⟩,⟨5,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups05_3⟩,⟨5,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups05_4⟩]
theorem checked05 : ∀ q∈tileSet05, Checks q := chain (r:=⟨5,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups05_0⟩) pass05_0 (chain (r:=⟨5,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups05_1⟩) pass05_1 (chain (r:=⟨5,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups05_2⟩) pass05_2 (chain (r:=⟨5,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups05_3⟩) pass05_3 (chain (r:=⟨5,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups05_4⟩) pass05_4 ((by simp))))))
noncomputable def tileSet06 : List Report := [⟨6,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups06_0⟩,⟨6,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups06_1⟩,⟨6,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups06_2⟩,⟨6,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups06_3⟩]
theorem checked06 : ∀ q∈tileSet06, Checks q := chain (r:=⟨6,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups06_0⟩) pass06_0 (chain (r:=⟨6,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups06_1⟩) pass06_1 (chain (r:=⟨6,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups06_2⟩) pass06_2 (chain (r:=⟨6,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups06_3⟩) pass06_3 ((by simp)))))
noncomputable def tileSet07 : List Report := [⟨7,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups07_0⟩,⟨7,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups07_1⟩,⟨7,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups07_2⟩]
theorem checked07 : ∀ q∈tileSet07, Checks q := chain (r:=⟨7,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups07_0⟩) pass07_0 (chain (r:=⟨7,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups07_1⟩) pass07_1 (chain (r:=⟨7,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups07_2⟩) pass07_2 ((by simp))))
noncomputable def tileSet08 : List Report := [⟨8,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups08_0⟩,⟨8,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups08_1⟩,⟨8,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups08_2⟩,⟨8,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups08_3⟩,⟨8,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups08_4⟩]
theorem checked08 : ∀ q∈tileSet08, Checks q := chain (r:=⟨8,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups08_0⟩) pass08_0 (chain (r:=⟨8,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups08_1⟩) pass08_1 (chain (r:=⟨8,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups08_2⟩) pass08_2 (chain (r:=⟨8,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups08_3⟩) pass08_3 (chain (r:=⟨8,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups08_4⟩) pass08_4 ((by simp))))))
noncomputable def tileSet09 : List Report := [⟨9,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups09_0⟩,⟨9,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups09_1⟩,⟨9,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups09_2⟩,⟨9,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups09_3⟩]
theorem checked09 : ∀ q∈tileSet09, Checks q := chain (r:=⟨9,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups09_0⟩) pass09_0 (chain (r:=⟨9,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups09_1⟩) pass09_1 (chain (r:=⟨9,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups09_2⟩) pass09_2 (chain (r:=⟨9,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups09_3⟩) pass09_3 ((by simp)))))
noncomputable def tileSet10 : List Report := [⟨10,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups10_0⟩,⟨10,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups10_1⟩,⟨10,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups10_2⟩,⟨10,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups10_3⟩]
theorem checked10 : ∀ q∈tileSet10, Checks q := chain (r:=⟨10,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups10_0⟩) pass10_0 (chain (r:=⟨10,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups10_1⟩) pass10_1 (chain (r:=⟨10,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups10_2⟩) pass10_2 (chain (r:=⟨10,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups10_3⟩) pass10_3 ((by simp)))))
noncomputable def tileSet11 : List Report := [⟨11,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups11_0⟩,⟨11,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups11_1⟩,⟨11,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups11_2⟩,⟨11,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups11_3⟩]
theorem checked11 : ∀ q∈tileSet11, Checks q := chain (r:=⟨11,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups11_0⟩) pass11_0 (chain (r:=⟨11,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups11_1⟩) pass11_1 (chain (r:=⟨11,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups11_2⟩) pass11_2 (chain (r:=⟨11,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups11_3⟩) pass11_3 ((by simp)))))
noncomputable def tileSet12 : List Report := [⟨12,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups12_0⟩,⟨12,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups12_1⟩,⟨12,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups12_2⟩,⟨12,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups12_3⟩,⟨12,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups12_4⟩]
theorem checked12 : ∀ q∈tileSet12, Checks q := chain (r:=⟨12,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups12_0⟩) pass12_0 (chain (r:=⟨12,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups12_1⟩) pass12_1 (chain (r:=⟨12,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups12_2⟩) pass12_2 (chain (r:=⟨12,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups12_3⟩) pass12_3 (chain (r:=⟨12,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups12_4⟩) pass12_4 ((by simp))))))
noncomputable def tileSet13 : List Report := [⟨13,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups13_0⟩,⟨13,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups13_1⟩,⟨13,16,tileN16X0Y1Z0,bankN16X0Y1Z0,groups13_2⟩,⟨13,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups13_3⟩,⟨13,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups13_4⟩,⟨13,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups13_5⟩,⟨13,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups13_6⟩]
theorem checked13 : ∀ q∈tileSet13, Checks q := chain (r:=⟨13,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups13_0⟩) pass13_0 (chain (r:=⟨13,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups13_1⟩) pass13_1 (chain (r:=⟨13,16,tileN16X0Y1Z0,bankN16X0Y1Z0,groups13_2⟩) pass13_2 (chain (r:=⟨13,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups13_3⟩) pass13_3 (chain (r:=⟨13,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups13_4⟩) pass13_4 (chain (r:=⟨13,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups13_5⟩) pass13_5 (chain (r:=⟨13,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups13_6⟩) pass13_6 ((by simp))))))))
noncomputable def tileSet14 : List Report := [⟨14,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups14_0⟩,⟨14,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups14_1⟩,⟨14,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups14_2⟩,⟨14,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups14_3⟩,⟨14,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups14_4⟩,⟨14,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups14_5⟩]
theorem checked14 : ∀ q∈tileSet14, Checks q := chain (r:=⟨14,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups14_0⟩) pass14_0 (chain (r:=⟨14,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups14_1⟩) pass14_1 (chain (r:=⟨14,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups14_2⟩) pass14_2 (chain (r:=⟨14,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups14_3⟩) pass14_3 (chain (r:=⟨14,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups14_4⟩) pass14_4 (chain (r:=⟨14,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups14_5⟩) pass14_5 ((by simp)))))))
noncomputable def tileSet15 : List Report := [⟨15,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups15_0⟩,⟨15,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups15_1⟩,⟨15,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups15_2⟩]
theorem checked15 : ∀ q∈tileSet15, Checks q := chain (r:=⟨15,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups15_0⟩) pass15_0 (chain (r:=⟨15,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups15_1⟩) pass15_1 (chain (r:=⟨15,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups15_2⟩) pass15_2 ((by simp))))
noncomputable def tileSet16 : List Report := [⟨16,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups16_0⟩,⟨16,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups16_1⟩,⟨16,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups16_2⟩]
theorem checked16 : ∀ q∈tileSet16, Checks q := chain (r:=⟨16,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups16_0⟩) pass16_0 (chain (r:=⟨16,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups16_1⟩) pass16_1 (chain (r:=⟨16,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups16_2⟩) pass16_2 ((by simp))))
noncomputable def tileSet17 : List Report := [⟨17,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups17_0⟩,⟨17,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups17_1⟩,⟨17,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups17_2⟩,⟨17,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups17_3⟩]
theorem checked17 : ∀ q∈tileSet17, Checks q := chain (r:=⟨17,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups17_0⟩) pass17_0 (chain (r:=⟨17,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups17_1⟩) pass17_1 (chain (r:=⟨17,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups17_2⟩) pass17_2 (chain (r:=⟨17,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups17_3⟩) pass17_3 ((by simp)))))
noncomputable def tileSet18 : List Report := [⟨18,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups18_0⟩,⟨18,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups18_1⟩,⟨18,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups18_2⟩]
theorem checked18 : ∀ q∈tileSet18, Checks q := chain (r:=⟨18,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups18_0⟩) pass18_0 (chain (r:=⟨18,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups18_1⟩) pass18_1 (chain (r:=⟨18,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups18_2⟩) pass18_2 ((by simp))))
noncomputable def tileSet19 : List Report := [⟨19,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups19_0⟩,⟨19,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups19_1⟩,⟨19,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups19_2⟩,⟨19,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups19_3⟩,⟨19,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups19_4⟩]
theorem checked19 : ∀ q∈tileSet19, Checks q := chain (r:=⟨19,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups19_0⟩) pass19_0 (chain (r:=⟨19,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups19_1⟩) pass19_1 (chain (r:=⟨19,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups19_2⟩) pass19_2 (chain (r:=⟨19,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups19_3⟩) pass19_3 (chain (r:=⟨19,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups19_4⟩) pass19_4 ((by simp))))))
noncomputable def tileSet20 : List Report := [⟨20,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups20_0⟩,⟨20,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups20_1⟩,⟨20,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups20_2⟩,⟨20,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups20_3⟩]
theorem checked20 : ∀ q∈tileSet20, Checks q := chain (r:=⟨20,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups20_0⟩) pass20_0 (chain (r:=⟨20,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups20_1⟩) pass20_1 (chain (r:=⟨20,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups20_2⟩) pass20_2 (chain (r:=⟨20,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups20_3⟩) pass20_3 ((by simp)))))
noncomputable def tileSet21 : List Report := [⟨21,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups21_0⟩,⟨21,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups21_1⟩,⟨21,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups21_2⟩]
theorem checked21 : ∀ q∈tileSet21, Checks q := chain (r:=⟨21,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups21_0⟩) pass21_0 (chain (r:=⟨21,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups21_1⟩) pass21_1 (chain (r:=⟨21,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups21_2⟩) pass21_2 ((by simp))))
noncomputable def tileSet22 : List Report := [⟨22,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups22_0⟩,⟨22,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups22_1⟩,⟨22,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups22_2⟩]
theorem checked22 : ∀ q∈tileSet22, Checks q := chain (r:=⟨22,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups22_0⟩) pass22_0 (chain (r:=⟨22,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups22_1⟩) pass22_1 (chain (r:=⟨22,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups22_2⟩) pass22_2 ((by simp))))
noncomputable def tileSet23 : List Report := [⟨23,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups23_0⟩,⟨23,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups23_1⟩,⟨23,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups23_2⟩,⟨23,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups23_3⟩]
theorem checked23 : ∀ q∈tileSet23, Checks q := chain (r:=⟨23,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups23_0⟩) pass23_0 (chain (r:=⟨23,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups23_1⟩) pass23_1 (chain (r:=⟨23,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups23_2⟩) pass23_2 (chain (r:=⟨23,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups23_3⟩) pass23_3 ((by simp)))))
noncomputable def tileSet24 : List Report := [⟨24,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups24_0⟩,⟨24,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups24_1⟩,⟨24,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups24_2⟩,⟨24,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups24_3⟩]
theorem checked24 : ∀ q∈tileSet24, Checks q := chain (r:=⟨24,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups24_0⟩) pass24_0 (chain (r:=⟨24,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups24_1⟩) pass24_1 (chain (r:=⟨24,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups24_2⟩) pass24_2 (chain (r:=⟨24,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups24_3⟩) pass24_3 ((by simp)))))
noncomputable def tileSet25 : List Report := [⟨25,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups25_0⟩,⟨25,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups25_1⟩,⟨25,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups25_2⟩,⟨25,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups25_3⟩,⟨25,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups25_4⟩]
theorem checked25 : ∀ q∈tileSet25, Checks q := chain (r:=⟨25,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups25_0⟩) pass25_0 (chain (r:=⟨25,16,tileN16X0Y0Z1,bankN16X0Y0Z1,groups25_1⟩) pass25_1 (chain (r:=⟨25,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups25_2⟩) pass25_2 (chain (r:=⟨25,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups25_3⟩) pass25_3 (chain (r:=⟨25,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups25_4⟩) pass25_4 ((by simp))))))
noncomputable def tileSet26 : List Report := [⟨26,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups26_0⟩,⟨26,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups26_1⟩,⟨26,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups26_2⟩]
theorem checked26 : ∀ q∈tileSet26, Checks q := chain (r:=⟨26,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups26_0⟩) pass26_0 (chain (r:=⟨26,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups26_1⟩) pass26_1 (chain (r:=⟨26,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups26_2⟩) pass26_2 ((by simp))))
noncomputable def tileSet27 : List Report := [⟨27,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups27_0⟩,⟨27,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups27_1⟩,⟨27,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups27_2⟩,⟨27,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups27_3⟩]
theorem checked27 : ∀ q∈tileSet27, Checks q := chain (r:=⟨27,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups27_0⟩) pass27_0 (chain (r:=⟨27,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups27_1⟩) pass27_1 (chain (r:=⟨27,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups27_2⟩) pass27_2 (chain (r:=⟨27,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups27_3⟩) pass27_3 ((by simp)))))
noncomputable def tileSet28 : List Report := [⟨28,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups28_0⟩,⟨28,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups28_1⟩,⟨28,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups28_2⟩]
theorem checked28 : ∀ q∈tileSet28, Checks q := chain (r:=⟨28,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups28_0⟩) pass28_0 (chain (r:=⟨28,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups28_1⟩) pass28_1 (chain (r:=⟨28,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups28_2⟩) pass28_2 ((by simp))))
noncomputable def tileSet29 : List Report := [⟨29,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups29_0⟩,⟨29,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups29_1⟩,⟨29,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups29_2⟩,⟨29,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups29_3⟩]
theorem checked29 : ∀ q∈tileSet29, Checks q := chain (r:=⟨29,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups29_0⟩) pass29_0 (chain (r:=⟨29,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups29_1⟩) pass29_1 (chain (r:=⟨29,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups29_2⟩) pass29_2 (chain (r:=⟨29,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups29_3⟩) pass29_3 ((by simp)))))
noncomputable def tileSet30 : List Report := [⟨30,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups30_0⟩,⟨30,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups30_1⟩,⟨30,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups30_2⟩,⟨30,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups30_3⟩]
theorem checked30 : ∀ q∈tileSet30, Checks q := chain (r:=⟨30,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups30_0⟩) pass30_0 (chain (r:=⟨30,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups30_1⟩) pass30_1 (chain (r:=⟨30,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups30_2⟩) pass30_2 (chain (r:=⟨30,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups30_3⟩) pass30_3 ((by simp)))))
noncomputable def tileSet31 : List Report := [⟨31,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups31_0⟩,⟨31,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups31_1⟩,⟨31,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups31_2⟩,⟨31,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups31_3⟩]
theorem checked31 : ∀ q∈tileSet31, Checks q := chain (r:=⟨31,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups31_0⟩) pass31_0 (chain (r:=⟨31,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups31_1⟩) pass31_1 (chain (r:=⟨31,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups31_2⟩) pass31_2 (chain (r:=⟨31,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups31_3⟩) pass31_3 ((by simp)))))
noncomputable def tileSet32 : List Report := [⟨32,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups32_0⟩,⟨32,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups32_1⟩,⟨32,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups32_2⟩,⟨32,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups32_3⟩]
theorem checked32 : ∀ q∈tileSet32, Checks q := chain (r:=⟨32,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups32_0⟩) pass32_0 (chain (r:=⟨32,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups32_1⟩) pass32_1 (chain (r:=⟨32,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups32_2⟩) pass32_2 (chain (r:=⟨32,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups32_3⟩) pass32_3 ((by simp)))))
noncomputable def tileSet33 : List Report := [⟨33,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups33_0⟩,⟨33,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups33_1⟩,⟨33,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups33_2⟩,⟨33,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups33_3⟩,⟨33,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups33_4⟩]
theorem checked33 : ∀ q∈tileSet33, Checks q := chain (r:=⟨33,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups33_0⟩) pass33_0 (chain (r:=⟨33,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups33_1⟩) pass33_1 (chain (r:=⟨33,16,tileN16X1Y0Z0,bankN16X1Y0Z0,groups33_2⟩) pass33_2 (chain (r:=⟨33,16,tileN16X1Y1Z0,bankN16X1Y1Z0,groups33_3⟩) pass33_3 (chain (r:=⟨33,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups33_4⟩) pass33_4 ((by simp))))))
noncomputable def tileSet34 : List Report := [⟨34,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups34_0⟩,⟨34,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups34_1⟩,⟨34,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups34_2⟩,⟨34,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups34_3⟩]
theorem checked34 : ∀ q∈tileSet34, Checks q := chain (r:=⟨34,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups34_0⟩) pass34_0 (chain (r:=⟨34,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups34_1⟩) pass34_1 (chain (r:=⟨34,16,tileN16X1Y0Z1,bankN16X1Y0Z1,groups34_2⟩) pass34_2 (chain (r:=⟨34,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups34_3⟩) pass34_3 ((by simp)))))
noncomputable def tileSet35 : List Report := [⟨35,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups35_0⟩,⟨35,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups35_1⟩,⟨35,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups35_2⟩]
theorem checked35 : ∀ q∈tileSet35, Checks q := chain (r:=⟨35,8,tileN8X0Y0Z0,bankN8X0Y0Z0,groups35_0⟩) pass35_0 (chain (r:=⟨35,16,tileN16X0Y1Z1,bankN16X0Y1Z1,groups35_1⟩) pass35_1 (chain (r:=⟨35,16,tileN16X1Y1Z1,bankN16X1Y1Z1,groups35_2⟩) pass35_2 ((by simp))))
noncomputable def tileSet : Fin 36 → List Report := ![tileSet00,tileSet01,tileSet02,tileSet03,tileSet04,tileSet05,tileSet06,tileSet07,tileSet08,tileSet09,tileSet10,tileSet11,tileSet12,tileSet13,tileSet14,tileSet15,tileSet16,tileSet17,tileSet18,tileSet19,tileSet20,tileSet21,tileSet22,tileSet23,tileSet24,tileSet25,tileSet26,tileSet27,tileSet28,tileSet29,tileSet30,tileSet31,tileSet32,tileSet33,tileSet34,tileSet35]
theorem tile_checks (f : Fin 36) : ∀ q∈tileSet f, Checks q := by
  fin_cases f
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
theorem certified_lines (f : Fin 36) : validLines seed f := by
  fin_cases f
  · exact lines00
  · exact lines01
  · exact lines02
  · exact lines03
  · exact lines04
  · exact lines05
  · exact lines06
  · exact lines07
  · exact lines08
  · exact lines09
  · exact lines10
  · exact lines11
  · exact lines12
  · exact lines13
  · exact lines14
  · exact lines15
  · exact lines16
  · exact lines17
  · exact lines18
  · exact lines19
  · exact lines20
  · exact lines21
  · exact lines22
  · exact lines23
  · exact lines24
  · exact lines25
  · exact lines26
  · exact lines27
  · exact lines28
  · exact lines29
  · exact lines30
  · exact lines31
  · exact lines32
  · exact lines33
  · exact lines34
  · exact lines35
#print axioms tile_checks
#print axioms certified_lines
end T20.FaceTile.Leaf00001
