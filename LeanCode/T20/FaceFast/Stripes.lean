import T20.FaceFast.Bias
namespace T20.FaceWide.Fast
open FaceTile FaceSparse Finset
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

def compress (v s : Nat) :=
  (((v >>> 0) &&& 18446744073709551615) <<< (0*s)) +
  (((v >>> 128) &&& 18446744073709551615) <<< (1*s)) +
  (((v >>> 256) &&& 18446744073709551615) <<< (2*s)) +
  (((v >>> 384) &&& 18446744073709551615) <<< (3*s)) +
  (((v >>> 512) &&& 18446744073709551615) <<< (4*s)) +
  (((v >>> 640) &&& 18446744073709551615) <<< (5*s)) +
  (((v >>> 768) &&& 18446744073709551615) <<< (6*s)) +
  (((v >>> 896) &&& 18446744073709551615) <<< (7*s))

def spread (s m v : Nat) : ℤ :=
  let x := compress (v ^^^ ((CAP.ones 128 8) <<< 63)) s
  ((x*m:Nat):ℤ) - 2^63*unit
def phases (a : Axis) :=
  if a=0 then (6144,CAP.ones 96 64)
  else if a=1 then (768,(CAP.ones 96 8)*(CAP.ones 6144 8))
  else (96,CAP.ones 768 64)
def stripe (ls : Axis → Nat) (a : Axis) (b : Bool) :=
  spread (phases a).1 (phases a).2 ((ls a) >>> (if b then 64 else 0))

theorem compress_sum (v s : Nat) :
    (compress v s:ℤ) = ∑ q : Bin,(atOffset v q:ℤ) * 2^(q.val*s) := by
  simp only [compress,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

theorem factors : ∀ a : Axis, ∀ q : Bin, (2:ℤ)^(q.val*(phases a).1)*(phases a).2 =
    centered (stripes a q) := by decide +kernel

theorem all_stripes : ∀ a : Axis, FaceEnum.sumF (fun q => centered (stripes a q)) = unit := by
  decide +kernel

theorem stripe_eq (ls : Axis → ℕ) (a : Axis) (b : Bool) :
    stripe ls a b =
      FaceEnum.sumF (fun q => Sliced.limb (ls a) q b * centered (stripes a q)) := by
  have h := all_stripes a
  rw [FaceEnum.sumF_spec] at h
  change ((compress (rebase (ls a) b) (phases a).1 * (phases a).2:ℕ):ℤ) - 2^63*unit = _
  rw [Nat.cast_mul,compress_sum,sum_mul,FaceEnum.sumF_spec,←h,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc,factors,←sub_mul,at_rebase]

#print axioms stripe_eq
end
end T20.FaceWide.Fast
