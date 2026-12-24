import T20.GapOrdinary.Inflate

noncomputable section
namespace T20.GapOrdinary.Raise
open CAP CAP.Bernstein Bern Finset

def encode (m i j k : ℕ) := i + m*(j + m*k)

theorem encode_lt {m i j k} (hi : i<m) (hj : j<m) (hk : k<m) :
    encode m i j k < m*m*m :=
  (index_lt hi (index_lt hj hk)).trans_eq (Nat.mul_assoc _ _ _).symm

def pulse (c pos q : ℕ) := if q = pos then c else 0

theorem pack_pulse {m e : ℕ} (he : e<m) (w c : ℕ) :
    packSum w m (pulse c e) = c * 2^(w*e) := by
  simp [packSum, pulse, ite_mul, he]

theorem phi_pulse {m e : ℕ} (he : e<m*m*m) (ω : ℕ → ℕ → ℝ) (c : ℕ) :
    Phi m ω (pulse c e) = (c:ℝ) * W3 m ω e := by
  simp [Phi, pulse, ite_mul, he]

theorem phi_sum {ι : Type*} (m : ℕ) (ω : ℕ → ℕ → ℝ) (s : Finset ι) (f : ι → ℕ → ℕ) :
    Phi m ω (fun q => ∑ i ∈ s, f i q) = ∑ i ∈ s, Phi m ω (f i) := by
  simp only [Phi, Nat.cast_sum, sum_mul]
  exact sum_comm

theorem hw_up {n i a} (hi : i<n+1) (ha : a<2) (u v : ℝ) :
    hw (n+1) u v (i+a) = hw n u v i * hw 1 u v a := by
  simp only [hw, show n+1-(i+a)=n-i+(1-a) by omega, pow_add]
  exact mul_mul_mul_comm _ _ _ _

def push (n a b c : ℕ) (f : ℕ → ℕ) := fun q =>
  ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
    pulse (f (encode (n+1) i j k)) (encode (n+2) (i+a) (j+b) (k+c)) q

variable {n a b c : ℕ}

theorem bump {i : ℕ} (hi : i ∈ range (n+1)) (ha : a < 2) : i+a<n+2 :=
  have bound := mem_range.mp hi
  by omega

theorem pack_push (ha : a<2) (hb : b<2) (hc : c<2)
    {w depth : ℕ} {f : ℕ → ℕ}
    (hn : n+1 ≤ 2^depth) (hn2 : (n+1)*(n+1) ≤ 2^depth)
    (hf : ∀ j < cube n, f j < 2^w) :
    packSum w (cube (n+1)) (push n a b c f) =
      expand w (n+1) depth (packSum w (cube n) f) * 2^(w*encode (n+2) a b c) := by
  change _ = expand w (n+1) depth (packSum w ((n+1)*(n+1)*(n+1)) f) * _
  unfold push
  simp only [packSum_sum, expand_spec hn hn2 hf]
  conv_rhs => simp only [packSum, group, sum_mul]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  rw [pack_pulse (show encode (n+2) (i+a) (j+b) (k+c) < cube (n+1) from
     encode_lt (bump hi ha) (bump hj hb) (bump hk hc))]
  simp only [encode, mul_assoc, ← pow_add]
  exact congrArg (fun q : ℕ => f (encode (n+1) i j k) * 2^q) (by ring)

theorem phi_push (ha : a<2) (hb : b<2) (hc : c<2)
    (u v : ℕ → ℝ) (f : ℕ → ℕ) :
    Phi (n+2) (hwω (n+1) u v) (push n a b c f) =
      Phi (n+1) (hwω n u v) f *
        (hw 1 (u 0) (v 0) a * hw 1 (u 1) (v 1) b * hw 1 (u 2) (v 2) c) := by
  rw [Phi_cube (n+1)]
  unfold push
  simp only [phi_sum, sum_mul]
  refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  exact
    have ix : i+a<n+2 := bump hi ha
    have jx : j+b<n+2 := bump hj hb
    have kx : k+c<n+2 := bump hk hc
    by
      rw [phi_pulse (encode_lt ix jx kx), encode, encode, W3_at _ _ _ _ _ ix jx]
      simp only [hwω, hw_up (mem_range.mp hi) ha, hw_up (mem_range.mp hj) hb,
        hw_up (mem_range.mp hk) hc, mul_comm, mul_assoc, mul_left_comm]

end T20.GapOrdinary.Raise
