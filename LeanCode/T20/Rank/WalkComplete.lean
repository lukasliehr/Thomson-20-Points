import T20.Rank.WalkRows000
import T20.Rank.WalkRows008
import T20.Rank.WalkRows016
import T20.Rank.WalkRows024
import T20.Rank.WalkRows032
import T20.Rank.WalkRows040
import T20.Rank.WalkRows048
import T20.Rank.WalkRows056
import T20.Rank.WalkRows064
import T20.Rank.WalkRows072
import T20.Rank.WalkRows080
import T20.Rank.WalkRows088
import T20.Rank.WalkRows096
import T20.Rank.WalkRows104
import T20.Rank.WalkRows112
import T20.Rank.WalkRows120
import T20.Rank.WalkRows128
import T20.Rank.WalkRows136
import T20.Rank.WalkRows144

namespace T20.Rank.Traverse
open Tile
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 180000
set_option Elab.async false

def select (r : R) : PathRow :=
  let j := r.val/64
  let q := r.val%64
  match j with
  | 0 => rows0[q]?.getD ⟨0,sheets0,walked0⟩
  | 1 => rows8[q]?.getD ⟨64,sheets64,walked64⟩
  | 2 => rows16[q]?.getD ⟨128,sheets128,walked128⟩
  | 3 => rows24[q]?.getD ⟨192,sheets192,walked192⟩
  | 4 => rows32[q]?.getD ⟨256,sheets256,walked256⟩
  | 5 => rows40[q]?.getD ⟨320,sheets320,walked320⟩
  | 6 => rows48[q]?.getD ⟨384,sheets384,walked384⟩
  | 7 => rows56[q]?.getD ⟨448,sheets448,walked448⟩
  | 8 => rows64[q]?.getD ⟨512,sheets512,walked512⟩
  | 9 => rows72[q]?.getD ⟨576,sheets576,walked576⟩
  | 10 => rows80[q]?.getD ⟨640,sheets640,walked640⟩
  | 11 => rows88[q]?.getD ⟨704,sheets704,walked704⟩
  | 12 => rows96[q]?.getD ⟨768,sheets768,walked768⟩
  | 13 => rows104[q]?.getD ⟨832,sheets832,walked832⟩
  | 14 => rows112[q]?.getD ⟨896,sheets896,walked896⟩
  | 15 => rows120[q]?.getD ⟨960,sheets960,walked960⟩
  | 16 => rows128[q]?.getD ⟨1024,sheets1024,walked1024⟩
  | 17 => rows136[q]?.getD ⟨1088,sheets1088,walked1088⟩
  | 18 => rows144[q]?.getD ⟨1152,sheets1152,walked1152⟩
  | _ => ⟨0,sheets0,walked0⟩

private theorem selected_aux (r : R) (j : Fin 19) (eq : j.val=r.val/64) : (select r).id = r := by
  apply Fin.ext
  have q : r.val = j.val*64+r.val%64 := by omega
  unfold select
  rw [←eq]
  fin_cases j
  · change 0 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows0[r.val%64]?.getD ⟨0,sheets0,walked0⟩).id.val=r.val
    rw [routes0 ⟨r.val%64,bound⟩]
    change 0 + r.val%64 = r.val
    omega
  · change 1 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows8[r.val%64]?.getD ⟨64,sheets64,walked64⟩).id.val=r.val
    rw [routes8 ⟨r.val%64,bound⟩]
    change 64 + r.val%64 = r.val
    omega
  · change 2 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows16[r.val%64]?.getD ⟨128,sheets128,walked128⟩).id.val=r.val
    rw [routes16 ⟨r.val%64,bound⟩]
    change 128 + r.val%64 = r.val
    omega
  · change 3 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows24[r.val%64]?.getD ⟨192,sheets192,walked192⟩).id.val=r.val
    rw [routes24 ⟨r.val%64,bound⟩]
    change 192 + r.val%64 = r.val
    omega
  · change 4 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows32[r.val%64]?.getD ⟨256,sheets256,walked256⟩).id.val=r.val
    rw [routes32 ⟨r.val%64,bound⟩]
    change 256 + r.val%64 = r.val
    omega
  · change 5 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows40[r.val%64]?.getD ⟨320,sheets320,walked320⟩).id.val=r.val
    rw [routes40 ⟨r.val%64,bound⟩]
    change 320 + r.val%64 = r.val
    omega
  · change 6 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows48[r.val%64]?.getD ⟨384,sheets384,walked384⟩).id.val=r.val
    rw [routes48 ⟨r.val%64,bound⟩]
    change 384 + r.val%64 = r.val
    omega
  · change 7 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows56[r.val%64]?.getD ⟨448,sheets448,walked448⟩).id.val=r.val
    rw [routes56 ⟨r.val%64,bound⟩]
    change 448 + r.val%64 = r.val
    omega
  · change 8 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows64[r.val%64]?.getD ⟨512,sheets512,walked512⟩).id.val=r.val
    rw [routes64 ⟨r.val%64,bound⟩]
    change 512 + r.val%64 = r.val
    omega
  · change 9 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows72[r.val%64]?.getD ⟨576,sheets576,walked576⟩).id.val=r.val
    rw [routes72 ⟨r.val%64,bound⟩]
    change 576 + r.val%64 = r.val
    omega
  · change 10 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows80[r.val%64]?.getD ⟨640,sheets640,walked640⟩).id.val=r.val
    rw [routes80 ⟨r.val%64,bound⟩]
    change 640 + r.val%64 = r.val
    omega
  · change 11 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows88[r.val%64]?.getD ⟨704,sheets704,walked704⟩).id.val=r.val
    rw [routes88 ⟨r.val%64,bound⟩]
    change 704 + r.val%64 = r.val
    omega
  · change 12 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows96[r.val%64]?.getD ⟨768,sheets768,walked768⟩).id.val=r.val
    rw [routes96 ⟨r.val%64,bound⟩]
    change 768 + r.val%64 = r.val
    omega
  · change 13 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows104[r.val%64]?.getD ⟨832,sheets832,walked832⟩).id.val=r.val
    rw [routes104 ⟨r.val%64,bound⟩]
    change 832 + r.val%64 = r.val
    omega
  · change 14 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows112[r.val%64]?.getD ⟨896,sheets896,walked896⟩).id.val=r.val
    rw [routes112 ⟨r.val%64,bound⟩]
    change 896 + r.val%64 = r.val
    omega
  · change 15 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows120[r.val%64]?.getD ⟨960,sheets960,walked960⟩).id.val=r.val
    rw [routes120 ⟨r.val%64,bound⟩]
    change 960 + r.val%64 = r.val
    omega
  · change 16 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows128[r.val%64]?.getD ⟨1024,sheets1024,walked1024⟩).id.val=r.val
    rw [routes128 ⟨r.val%64,bound⟩]
    change 1024 + r.val%64 = r.val
    omega
  · change 17 = r.val/64 at eq
    have bound : r.val%64<64 := by omega
    change (rows136[r.val%64]?.getD ⟨1088,sheets1088,walked1088⟩).id.val=r.val
    rw [routes136 ⟨r.val%64,bound⟩]
    change 1088 + r.val%64 = r.val
    omega
  · change 18 = r.val/64 at eq
    have bound : r.val%64<17 := by omega
    change (rows144[r.val%64]?.getD ⟨1152,sheets1152,walked1152⟩).id.val=r.val
    rw [routes144 ⟨r.val%64,bound⟩]
    change 1152 + r.val%64 = r.val
    omega

theorem selected (r : R) : (select r).id = r :=
  selected_aux r ⟨r.val/64,by omega⟩ rfl

def catalog (r : R) : Fin 36 → Tape := (select r).page

theorem route_covered (r : R) : Traversed r (catalog r) := by
  have p := (select r).trace
  rw [selected r] at p
  exact p

#print axioms route_covered
end
end T20.Rank.Traverse
