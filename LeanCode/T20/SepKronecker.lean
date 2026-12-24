import T20.SepPoly

/-!
The sign test uses a dense cube of biased coefficients. The identity test
compares the cube with an arithmetic expression at a single Kronecker point.
The bias and the expression's negative part move to opposite sides.
-/
open CAP CAP.Bernstein Finset MvPolynomial
noncomputable section
namespace T20.Separation.Poly

def bias (P : Params) := Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones P.V (cube P.n))

def magnitude (e : Expr) : ℕ :=
  let vals := Expr.unsigned (fun _ => (1:ℕ)) e
  Nat.add vals.1 vals.2

def degOK (q : ℕ) (e : Expr) : Bool :=
  Nat.blt (e.deg 0) q && Nat.blt (e.deg 1) q && Nat.blt (e.deg 2) q

def bitsOK (P : Params) (c : ℕ) (e : Expr) : Bool :=
  Nat.blt (Nat.add (magnitude e) (Nat.mul c (Nat.shiftLeft 1 P.aH))) (Nat.shiftLeft 1 P.V)

def wordOK (P : Params) (data c : ℕ) (e : Expr) : Bool :=
  let a := e.unsigned (kpt P.V (Nat.succ P.n))
  Nat.beq (Nat.add a.1 (Nat.mul c (bias P))) (Nat.add a.2 (Nat.mul c data))

def check (P : Params) (data c : ℕ) (e : Expr) : Bool :=
  Nat.ble 1 P.V && dataOk P data && degOK (Nat.succ P.n) e &&
    bitsOK P c e && wordOK P data c e

theorem deg_sound {e : Expr} {q : ℕ} (h : degOK q e = true) (i : Fin 3) : e.deg i < q := by
  simp only [degOK, Bool.and_eq_true, Nat.blt_eq] at h
  fin_cases i <;> first | exact h.1.1 | exact h.1.2 | exact h.2

theorem bits_sound {P : Params} {c : ℕ} {e : Expr} (h : bitsOK P c e = true) :
    magnitude e + c*2^P.aH < 2^P.V := by
  have e : magnitude e + c*(1 <<< P.aH) < (1 <<< P.V) := Nat.blt_eq.mp h
  simpa only [Nat.one_shiftLeft] using e

theorem pack_equiv {V N c D U : ℕ} {f g a b : ℕ → ℕ}
    (hfg : ∀ j, f j + g j ≤ D)
    (ha : ∀ j, j < N → a j ≤ U)
    (hb : ∀ j, j < N → b j ≤ U)
    (hB : D + c*U < 2^V)
    (he : packSum V N f + c * packSum V N a = packSum V N g + c * packSum V N b)
    (j : ℕ) (hj : j < N) : f j + c*a j = g j + c*b j := by
  refine packSum_injective V N (fun i => f i + c*a i) (fun i => g i + c*b i) ?f ?g ?h j hj
  case f => exact fun u hu => (Nat.add_le_add
    ((Nat.le_add_right _ _).trans (hfg u)) (Nat.mul_le_mul_left c (ha u hu))).trans_lt hB
  case g => exact fun u hu => (Nat.add_le_add
    ((Nat.le_add_left _ _).trans (hfg u)) (Nat.mul_le_mul_left c (hb u hu))).trans_lt hB
  case h => simpa only [packSum_add, packSum_mul] using he

theorem packed_match {P : Params} {data c : ℕ} {e : Expr} (h : check P data c e = true)
    (p : ℕ) (hp : p < (P.n+1)*((P.n+1)*(P.n+1))) :
    coeff (unpos (P.n+1) p) e.polys.1 + c*2^(P.aH-1) =
    coeff (unpos (P.n+1) p) e.polys.2 + c*slot P.V data p := by
  simp only [check, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨hV, hdata⟩, hdeg⟩, hbits⟩, hword⟩ := h
  have hd := data_rep P data hV hdata
  have hk : (e.unsigned (kpt P.V (P.n+1))).1 + c*bias P =
      (e.unsigned (kpt P.V (P.n+1))).2 + c*data :=
    Nat.eq_of_beq_eq_true hword
  exact
    have dataShape : data = packSum P.V ((P.n+1)*((P.n+1)*(P.n+1))) (slot P.V data) :=
      by simpa only [Nat.mul_assoc] using hd.1.1
    have biasShape : bias P = packSum P.V ((P.n+1)*((P.n+1)*(P.n+1))) (fun _ => 2^(P.aH-1)) :=
      by simpa only [bias, Nat.mul_assoc] using hd.2.1
    pack_equiv (f := fun u => coeff (unpos (P.n+1) u) e.polys.1)
      (g := fun u => coeff (unpos (P.n+1) u) e.polys.2)
      (a := fun _ => 2^(P.aH-1)) (b := slot P.V data)
      (fun j => e.coeff_cap _) (fun j hj => hd.2.2 j (by rwa [Nat.mul_assoc]))
      (fun j hj => hd.1.2 j (by rwa [Nat.mul_assoc])) (bits_sound hbits)
      (by simpa only [Expr.eval_nat, eval_kpt _ _ _ (e.degree1 (deg_sound hdeg)),
        eval_kpt _ _ _ (e.degree2 (deg_sound hdeg)), ← biasShape, ← dataShape] using hk)
      p hp

theorem getDeg {P : Params} {data c : ℕ} {e : Expr} (h : check P data c e = true) :
    ∀ i, e.deg i < P.n+1 :=
  deg_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).2

theorem getSlot {P : Params} {data c : ℕ} {e : Expr} (h : check P data c e = true)
    {i j k : ℕ} (hi : i < P.n+1) (hj : j < P.n+1) (hk : k < P.n+1) :
    (↑(coeff (expo i j k) e.polys.1 : ℕ) : ℝ) - ↑(coeff (expo i j k) e.polys.2 : ℕ) =
    (c:ℝ) * (coef P data (i + (P.n+1)*(j+(P.n+1)*k)) : ℝ) := by
  have he := packed_match h _ (digit_lt hi (digit_lt hj hk))
  rw [unpos_digits hi hj hk] at he
  have hreal := congrArg (Nat.cast (R := ℝ)) he
  simp only [coef, Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hreal ⊢
  linarith only [hreal]

theorem check_sound {P : Params} {data c : ℕ} {e : Expr} (h : check P data c e = true)
    (x y t : ℝ) : e.value x y t = c * pEval P data x y t := by
  simp only [Expr.value, Expr.eval_polys, Expr.real_eval _ _ (e.degree1 (getDeg h)),
    Expr.real_eval _ _ (e.degree2 (getDeg h)), pEval, ← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun k hk => sum_congr rfl fun j hj =>
    sum_congr rfl fun i hi => by
      linear_combination (x^i*y^j*t^k) *
        getSlot h (mem_range.mp hi) (mem_range.mp hj) (mem_range.mp hk)

end T20.Separation.Poly

