import T20.PairBernWeights
namespace T20.Pair.Bern
theorem chord_knots : ∀ s : Fin 12,
    0 < (chord s).1 ∧ (chord s).1 < (chord s).2 ∧
    (((chord s).1:ℚ)/10^9)^2 ≤ 2-2*(productBand s).2 ∧
    2-2*(productBand s).1 ≤ (((chord s).2:ℚ)/10^9)^2 := by decide +kernel

private theorem uniform (x l w : ℝ) (first : l≤x) : ∀ n : Nat, 0<n → x≤l+(n:ℝ)*w →
    ∃ k<n, l+(k:ℝ)*w≤x ∧ x≤l+((k+1:Nat):ℝ)*w
  | 0,hn,_ => by omega
  | n+1,_,h => by
    by_cases hn : n=0
    · subst n; exact ⟨0,by decide,by simpa using first,h⟩
    · by_cases old : x≤l+(n:ℝ)*w
      · obtain ⟨k,hk,h₁,h₂⟩ := uniform x l w first n (by omega) old
        exact ⟨k,by omega,h₁,h₂⟩
      · exact ⟨n,by omega,le_of_not_ge old,h⟩

theorem segment_of_band (d : Nat) (s : Fin 12) (t r : ℝ)
    (lo : ((productBand s).1:ℝ)≤t) (hi : t≤((productBand s).2:ℝ))
    (nonneg : 0≤r) (ch : r^2=2-2*t) : 0<r ∧ ∃ k<2^d, ∃ u v : ℝ,
    0≤u ∧ 0≤v ∧ u+v=1 ∧ (edge d s k:ℝ)*u+(edge d s (k+1):ℝ)*v=(scale d:ℝ)*r := by
  let L := (chord s).1; let U := (chord s).2; let m := 2^d
  have hh := chord_knots s
  have hx : 0<L := hh.1
  have hy : L<U := hh.2.1
  have a : ((L:ℝ)/10^9)^2 ≤ 2-2*((productBand s).2:ℝ) := by
    have hy := (Rat.cast_le (K := ℝ)).2 hh.2.2.1
    push_cast at hy
    exact hy
  have b : 2-2*((productBand s).1:ℝ) ≤ ((U:ℝ)/10^9)^2 := by
    have hy := (Rat.cast_le (K := ℝ)).2 hh.2.2.2
    push_cast at hy
    exact hy
  have lower : (L:ℝ)/10^9 ≤ r := le_of_sq_le_sq (by linarith) nonneg
  have upper : r ≤ (U:ℝ)/10^9 := le_of_sq_le_sq (by linarith) (by positivity)
  have hlow := (div_le_iff₀ (by norm_num : (0:ℝ)<10^9)).mp lower
  have hupp := (le_div_iff₀ (by norm_num : (0:ℝ)<10^9)).mp upper
  have hr : 0<r := lt_of_lt_of_le (by positivity) lower
  refine ⟨hr,?_⟩
  have gap : 0 < (U:ℝ)-(L:ℝ) := sub_pos.mpr (by exact_mod_cast hy)
  have hm : 0<m := Nat.two_pow_pos _
  have sc : (scale d:ℝ)=(10^9:ℝ)*(m:ℝ) := by norm_num [scale,m]
  have boundL := mul_le_mul_of_nonneg_right hlow (show 0 ≤ (m:ℝ) by positivity)
  have boundU := mul_le_mul_of_nonneg_right hupp (show 0 ≤ (m:ℝ) by positivity)
  have left : (L:ℝ)*m ≤ (scale d:ℝ)*r := by rw [sc]; nlinarith only [boundL]
  have right : (scale d:ℝ)*r ≤ (L:ℝ)*m+m*((U:ℝ)-L) := by rw [sc]; nlinarith only [boundU]
  obtain ⟨k,hk,h0,h1⟩ := uniform _ _ _ left m hm right
  have simpEdge (i : Nat) : (edge d s i:ℝ)=(L:ℝ)*m+i*((U:ℝ)-L) := by
    have hab : (chord s).1 ≤ (chord s).2 := hy.le
    simp only [edge,L,U,m,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub hab]
  have AA : (edge d s k:ℝ) ≤ (scale d:ℝ)*r := by rw [simpEdge]; exact h0
  have BB : (scale d:ℝ)*r ≤ (edge d s (k+1):ℝ) := by rw [simpEdge]; exact h1
  have dpos : (0:ℝ) < (edge d s (k+1):ℝ)-(edge d s k:ℝ) := by rw [simpEdge,simpEdge]; push_cast; nlinarith only [gap]
  let v := ((scale d:ℝ)*r-edge d s k)/((edge d s (k+1):ℝ)-edge d s k)
  have v0 : 0≤v := div_nonneg (sub_nonneg.mpr AA) dpos.le
  have v1 : v≤1 := (div_le_iff₀ dpos).mpr (by linarith)
  refine ⟨k,hk,1-v,v,by linarith,v0,by ring,?_⟩
  dsimp [v]; field_simp [dpos.ne'] <;> ring
end T20.Pair.Bern
