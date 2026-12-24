import T20.Rank.MaskJoin
import T20.FaceFast.Plane

namespace T20.Rank.Traverse
open FaceTile FacePlan
noncomputable section

open Tile Bulk Routing

def lines8 (r : R) (f : Fin 36) (l : Scale) (p : Position) (a : A) :=
  let i := Bulk.origin p a * 8
  let row := Block.row (lineWord r f a) (Block.pickPart l i)
  bytes row (16*(i%64)) 128

theorem nested (w x y : ℕ) (b : y+8 ≤ 128) :
    bytes (bytes w x 128) y 8 = bytes w (x+y) 8 := by
  simp only [bytes,Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,
    Nat.mul_add,Nat.shiftRight_eq_div_pow]
  have e : 8*128 = 8*y + (8*128-8*y) := by omega
  rw [e,Nat.pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _
    (Nat.pow_dvd_pow _ (by omega)),Nat.div_div_eq_div_mul,←Nat.pow_add]

theorem line_slice (r : R) (f : Fin 36) (l : Scale) (p : Position) (a : A) (q : Bin) (b : Bool) :
    FaceSparse.Sliced.limb (lines8 r f l p a) q b = (stored r f l p).line a q b := by
  have y : 8*(2*q.val+b.toNat) + 8 ≤ 128 := by cases b <;> simp <;> omega
  have pick : Block.pickPart l (Bulk.origin p a*8+q.val) = Block.pickPart l (Bulk.origin p a*8) := by
    unfold Block.pickPart
    split_ifs <;> first | rfl | omega
  have off : 16*((Bulk.origin p a*8)%64)+8*(2*q.val+b.toNat) =
      8*(2*((Bulk.origin p a*8+q.val)%64)+b.toNat) := by omega
  simp only [stored,panel,rankLines,FaceSparse.Sliced.limb,FaceBanks.Sliced.field,lines8,
    nested _ _ _ y,pick,off]

theorem patched (r : R) (f : Fin 36) (l : Scale) (p : Position) :
    FaceWide.Fast.patched (stored r f l p) (lines8 r f l p) = stored r f l p := by
  have h : (fun a q b => FaceSparse.Sliced.limb (lines8 r f l p a) q b) =
      (stored r f l p).line := funext fun a => funext fun q => funext fun b => line_slice r f l p a q b
  rw [FaceWide.Fast.patched,h]

#print axioms patched
end
end T20.Rank.Traverse
