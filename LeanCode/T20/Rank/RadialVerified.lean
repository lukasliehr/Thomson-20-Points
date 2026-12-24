import T20.Rank.RadialPrice
import T20.Rank.RadialAll
namespace T20.Rank.Radial
open Finset
noncomputable section

theorem vertex (i : Fin 5933) (l : Fin 7) :
    (sample i l:ℝ) ≤ 2^26*feature (point i) l ∧ 2^26*feature (point i) l < (sample i l:ℝ)+1 :=
  floor_at i (all_slabs (idx i)) l

/-- The signed integer comparison and its stored curvature charge apply to
every product between the two endpoints, including either closed endpoint. -/
theorem interval_price (g : Fin 7 → ℤ) (g0 : 0≤g 0) (a b : Fin 5933) (fee : ℤ) (t : ℝ)
    (range : point a ≤ t ∧ t ≤ point b)
    (signedRows : ∀ k : Fin 5933, a≤k → k≤b → fee+(rate g+1)/2 ≤ paidRow g k) :
    (fee:ℝ) ≤ 2^26*price g t := by
  have floors (k : Fin 5933) := endpoint_price g k (vertex k)
  let x := 4096*t+4096
  have lo : (a.val:ℝ) ≤ x := by dsimp [x]; have h := range.1; unfold point at h; linarith
  have hi : x ≤ (b.val:ℝ) := by dsimp [x]; have h := range.2; unfold point at h; linarith
  have x0 : 0≤x := (by positivity : (0:ℝ)≤a.val).trans lo
  let k := ⌊x⌋₊
  have ku : k ≤ b.val := Nat.floor_le_of_le hi
  have kl : a.val≤k := Nat.le_floor lo
  by_cases eq : t=point b
  · subst t
    have pay := signedRows b (by exact kl.trans ku) le_rfl
    have nn : 0≤rate g := add_nonneg (mul_nonneg (by norm_num) g0) (sum_nonneg fun l _ => mul_nonneg (abs_nonneg _) (Int.natCast_nonneg _))
    have z : fee≤paidRow g b := by omega
    exact (by exact_mod_cast z : (fee:ℝ) ≤ paidRow g b).trans (floors _)
  have be : x<(b.val:ℝ) := by
    apply lt_of_le_of_ne hi
    intro e
    apply eq
    unfold point; dsimp only [x] at e; linarith
  have klt : k<b.val := (Nat.floor_lt x0).mpr be
  let s : ℝ := x-k
  have h1 := Nat.floor_le x0
  have h2 := Nat.lt_floor_add_one x
  have hs : s ∈ Set.Icc (0:ℝ) 1 := by change 0 ≤ x-⌊x⌋₊ ∧ x-⌊x⌋₊ ≤ 1; constructor <;> linarith
  let i : Fin 5933 := ⟨k,by omega⟩
  let j : Fin 5933 := ⟨k+1,by omega⟩
  have left := signedRows i (by exact kl) (by exact ku)
  have right := signedRows j (by change a.val≤k+1; omega) (by change k+1≤b.val; omega)
  have h := between_prices g g0 i j rfl s hs fee left right floors
  have atT : GridSupport.lerp s (point i) (point j) = t := by
    unfold GridSupport.lerp point; dsimp only [s,x,i,j]; push_cast; ring
  simpa only [atT] using h
#print axioms interval_price
end
end T20.Rank.Radial
