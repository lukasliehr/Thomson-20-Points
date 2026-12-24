import T20.Gap.Square

noncomputable section
namespace T20.Gap
open Real Rank T20.Inner T20.Separation Finset Bern
open scoped RealInnerProductSpace

def wave (x D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,0)
  | m+1 => let p := wave x D m
           (x*p.1 - D*p.2, p.1 + x*p.2)

theorem wave_succ {x y z D : ℝ} (hz : y^2 = D) {v : ℂ} (hr : z*v.re = x)
    (hi : z*v.im = y) (m : ℕ)
    (ha : z^m*(v^m).re = (wave x D m).1)
    (hb : z^m*(v^m).im = y*(wave x D m).2) :
    z^(m+1)*(v^(m+1)).re = (wave x D (m+1)).1 ∧
      z^(m+1)*(v^(m+1)).im = y*(wave x D (m+1)).2 := by
  rw [pow_succ, pow_succ, Complex.mul_re, Complex.mul_im, wave]
  exact ⟨show _ = x * (wave x D m).1 - D * (wave x D m).2 from by
    linarith only [congrArg₂ (· * ·) ha hr, congrArg₂ (· * ·) hb hi,
      congrArg (fun t => t * (wave x D m).2) hz],
    show _ = y * ((wave x D m).1 + x * (wave x D m).2) from by
      linarith only [congrArg₂ (· * ·) ha hi,congrArg₂ (· * ·) hb hr]⟩

theorem wave_eq {x y z D : ℝ} (hz : y^2 = D) {v : ℂ} (hr : z*v.re = x)
    (hi : z*v.im = y) :
    ∀ m : ℕ, z^m*(v^m).re = (wave x D m).1 ∧ z^m*(v^m).im = y*(wave x D m).2
  | 0 => by simp [wave]
  | m+1 => wave_succ hz hr hi m (wave_eq hz hr hi m).1 (wave_eq hz hr hi m).2

def base (w : Witness) : ℝ :=
  ((Nat.sqrt (10^36 / (10^6 - w.endpoint.natAbs^2)) : ℕ) : ℝ) / 10^15

def side (w : Witness) (m : Mode) : ℝ := (base w)^m.val

def marker (w : Witness) (b : Block) (m : Mode) (q : ℕ) : Vec b :=
  fun l => if m.val < w.force.length+1 ∧ l.val + m.val = w.force.length+1+q then side w m else 0

def gain (w : Witness) (m : Mode) (t a c v : ℝ) : ℝ :=
  let b := block w m
  let r := wave (c-t*a) (det t a c) m.val
  r.1 * J b (basis b m a) (marker w b m 0) +
    v * (r.2 * J b (basis b m a) (marker w b m 1))

def fee (w : Witness) (m : Mode) (t : ℝ) : ℝ :=
  let b := block w m
  let e := marker w b m 0
  let g := marker w b m 1
  (1-t^2)^m.val * (J b (basis b m t) e - (pairing b e e + pairing b g g))

def bonus (w : Witness) (t a c v : ℝ) : ℝ :=
  (∑ m, gain w m t a c v) + (∑ m, fee w m t)/18

theorem J_mul (b : Block) (x y : Vec b) (r s : ℝ) :
    J b (r • x) (s • y) = (s*r)*J b x y := by
  rw [J,pairing_smul,pairing_smul,J]
  ring

variable {Y : Config} {i j : I} {n : V}

def tx (w : Witness) (m : Mode) (t : ℝ) (d : ℕ) :=
  (√(1-t^2)^m.val) • marker w (block w m) m d

def act (Y : Config) (i j : I) (n : V) (w : Witness) (m : Mode) (k : I) : ℝ :=
  let t := gram Y i j
  signal (block w m) m (tx w m t 0) (tx w m t 1)
    (radial Y i k (block w m) m) (direction Y i j n k)

theorem gain_eq (w : Witness) (m : Mode) (ht : 0 < 1 - gram Y i j ^ 2)
    {k : I} (hk : i ≠ k)
    (hd : (√(1-gram Y i j ^ 2)*⟪n,Y k⟫)^2 = det (gram Y i j) (gram Y i k) (gram Y j k)) :
    act Y i j n w m k = gain w m (gram Y i j) (gram Y i k) (gram Y j k)
      (√(1-gram Y i j ^ 2)*⟪n,Y k⟫) :=
  let v := direction Y i j n k
  have hr : √(1-gram Y i j ^ 2)*v.re = gram Y j k - gram Y i j * gram Y i k :=
    mul_div_cancel₀ _ (sqrt_pos.mpr ht).ne'
  have h := wave_eq hd hr (rfl : √(1-gram Y i j ^ 2)*v.im = _) m.val
  by simp only [act,signal,tx,radial,if_neg hk,J_mul,gain,← show v = direction Y i j n k from rfl,
    h.1,h.2,mul_assoc]

theorem self_eq (w : Witness) (m : Mode) (Y : Config) (i j : I) (n : V) :
    act Y i j n w m i = 0 := by simp [act,signal,radial,J,pairing]

theorem mutual_eq (ha : admissible Y) (w : Witness) (m : Mode) (hij : i ≠ j)
    (ht : 0 < 1 - gram Y i j ^ 2) (hn : ⟪n,Y j⟫ = 0) :
    let t := gram Y i j
    let b := block w m
    let e := tx w m t 0
    let g := tx w m t 1
    act Y i j n w m j - (pairing b e e + pairing b g g) = fee w m t := by
  have hu : direction Y i j n j = (↑(√(1 - gram Y i j ^2)) : ℂ) := by
    apply Complex.ext
    · simp only [direction,show gram Y j j = 1 from diag ha j,Complex.ofReal_re,← sq]
      exact (div_eq_iff (sqrt_pos.mpr ht).ne').mpr (by rw [← sq,sq_sqrt ht.le])
    · exact hn
  have sqr : (√(1-gram Y i j^2))^m.val * (√(1-gram Y i j^2))^m.val =
      (1-gram Y i j^2)^m.val := by rw [← mul_pow, ← sq, sq_sqrt ht.le]
  simp only [act,hu,signal,tx,radial,if_neg hij,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.ofReal_im,J_mul,pairing_smul,sqr,fee]
  ring

end T20.Gap
