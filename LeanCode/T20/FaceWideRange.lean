import T20.FaceWideAlgebra
namespace T20.FaceWide.Algebra
open FaceTile Finset
noncomputable section
private theorem addR {u v : ℤ} {a b : Lane → ℤ} (p : represents u a) (q : represents v b) : represents (u+v) (fun j => a j+b j) := by simp only [represents,add_mul,sum_add_distrib] at *; rw [p,q]
private theorem subR {u v : ℤ} {a b : Lane → ℤ} (p : represents u a) (q : represents v b) : represents (u-v) (fun j => a j-b j) := by simp only [represents,sub_mul,sum_sub_distrib] at *; rw [p,q]
private theorem smulR (s : ℤ) {u : ℤ} {a : Lane → ℤ} (p : represents u a) : represents (s*u) (fun j => s*a j) := by
  unfold represents at *; rw [p,mul_sum]; exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

private theorem absDiff (x y : ℤ) : |x-y| ≤ |x|+|y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)


theorem group_range (g : Group) (f : Face) (p : Raw) (r : Row) (src : Source p r)
    (bs : DataBounds r) (valid : small f=true) (vg : validGroup g=true) (c : Corner) :
    0≤groupWord g (base f p c) (p.support c) ∧ groupWord g (base f p c) (p.support c)<2^step := by
  obtain ⟨⟨_,hd⟩,hn⟩ : (0<g.den ∧ g.den<2^20) ∧ g.num<2^45 := by simpa only [validGroup,Bool.and_eq_true_iff,decide_eq_true_eq] using vg
  let D (i : Lane) := (g.den:ℤ)*residual f r c i - (g.num:ℤ)*r.support c i
  have rep : represents (groupWord g (base f p c) (p.support c)) (fun i => D i + 2^88) := by
    have d := subR (smulR (g.den:ℤ) (base_rep f p r src c)) (smulR (g.num:ℤ) (src.support c))
    have full := addR d (smulR (2^88) oneR)
    change represents (2^88*unit + (g.den:ℤ)*base f p c-(g.num:ℤ)*p.support c) _
    rw [show 2^88*unit+(g.den:ℤ)*base f p c-(g.num:ℤ)*p.support c = ((g.den:ℤ)*base f p c-(g.num:ℤ)*p.support c)+2^88*unit by ring]
    simpa only [D,mul_one] using full
  have bound (i : Lane) : |D i|≤2^87 := by
    have d : (g.den:ℤ) ≤ 2^20 := by exact_mod_cast hd.le
    have n : (g.num:ℤ) ≤ 2^45 := by exact_mod_cast hn.le
    unfold D
    calc
      _ ≤ |(g.den:ℤ)*residual f r c i|+|(g.num:ℤ)*r.support c i| := absDiff _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
        have ud := mul_le_mul d (residual_bound f r bs valid c i) (abs_nonneg _) (by positivity)
        have un := mul_le_mul n (bs.support c i) (abs_nonneg _) (by positivity)
        linarith only [ud,un]
  let digits (j : Nat) := (D (Fin.ofNat 512 j)+2^88).toNat
  have positive (j : Lane) : 0≤D j+2^88 := by have := (abs_le.mp (bound j)).1;omega
  have rangeDigits (j : Nat) (_ : j<512) : digits j<2^96 := by
    have := (abs_le.mp (bound (Fin.ofNat 512 j))).2
    change (D _+2^88).toNat < _;omega
  have eq : groupWord g (base f p c) (p.support c)=(CAP.packSum 96 512 digits:ℤ) := by
    rw [rep,CAP.packSum,Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl;intro j _
    simp only [digits,basis,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      show Fin.ofNat 512 j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt),Int.toNat_of_nonneg (positive j)]
  rw [eq]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast CAP.packSum_lt 96 512 digits rangeDigits⟩
#print axioms group_range
end
end T20.FaceWide.Algebra
