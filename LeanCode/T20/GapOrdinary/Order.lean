import T20.GapOrdinary.Low

noncomputable section
namespace T20.GapOrdinary
open CAP.Bernstein Gap Bern

theorem det12 (a b c : ℝ) : det b a c = det a b c := by
  unfold det
  ring

theorem det23 (a b c : ℝ) : det a c b = det a b c := by
  unfold det
  ring

theorem slack12 (w : Witness) (a b c : ℝ) : slack w b a c = slack w a b c := by
  simp only [slack, add_assoc, add_comm, add_left_comm]

theorem slack23 (w : Witness) (a b c : ℝ) : slack w a c b = slack w a b c := by
  simp only [slack, add_assoc, add_comm, add_left_comm]

def axis (x : ℝ) := productAt (chord x)

def Claim (w : Witness) (x y z : ℝ) : Prop :=
  OnArc x → OnArc y → OnArc z →
    0 ≤ det (axis x) (axis y) (axis z) → 0 ≤ slack w (axis x) (axis y) (axis z)

theorem claim12 {w x y z} (h : Claim w y x z) : Claim w x y z :=
  fun hx hy hz hdet =>
    (h hy hx hz (hdet.trans_eq (det12 _ _ _).symm)).trans_eq (slack12 _ _ _ _)

theorem claim23 {w x y z} (h : Claim w x z y) : Claim w x y z :=
  fun hx hy hz hdet =>
    (h hx hz hy (hdet.trans_eq (det23 _ _ _).symm)).trans_eq (slack23 _ _ _ _)

theorem unorder {w : Witness} (h : ∀ x y z : ℝ, x ≤ y → y ≤ z → Claim w x y z) :
    ∀ x y z : ℝ, Claim w x y z :=
  have first (x y z : ℝ) (e : x ≤ y) : Claim w x y z :=
    (le_total y z).elim (fun q => h _ _ _ e q)
      fun q => claim23 ((le_total x z).elim
        (fun p => h _ _ _ p q) fun p => claim12 (h _ _ _ p e))
  fun x y z => (le_total x y).elim (first x y z) fun p => claim12 (first y x z p)

def OrderedSign (P : Params) (X Y : ℕ) :=
  ∀ x y z : ℝ, x ≤ y → y ≤ z → OnArc x → OnArc y → OnArc z →
    pEval P Y x y z ≤ 0 → 0 ≤ pEval P X x y z

theorem from_order {w : Witness} {u : Radial.Table} (h : u.check w = true)
    {P : Params} {X Y d e : ℕ} (hd : 0 < d) (he : 0 < e)
    (px : signedIdentity (Low.source w u) P X d = true)
    (py : signedIdentity obstruction P Y e = true)
    (ok : OrderedSign P X Y) : Ordinary w := by
  have sorted (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z) : Claim w x y z := by
    intro hx hy hz det0
    exact
      have neg : pEval P Y x y z ≤ 0 := by
        simpa only [zero_mul] using
          (div_le_iff₀ (show (0:ℝ)<e by exact_mod_cast he)).mp
            (((signed_sound_R he py x y z).symm.trans (obstruction_val x y z)).le.trans
              (neg_nonpos.mpr det0))
      have mul := (div_nonneg (ok x y z xy yz hx hy hz neg) (Nat.cast_nonneg d)).trans_eq
        ((signed_sound_R hd px x y z).symm.trans
          ((Low.eval_eq h x y z hy.1 hz.1).trans (Compact.chart_val w x y z hx.1 hy.1 hz.1)))
      nonneg_of_mul_nonneg_right mul
        (pow_pos (mul_pos (mul_pos (chord_pos hx.1) (chord_pos hy.1)) (chord_pos hz.1)) _)
  exact fun x y z hx hy hz hd0 =>
    have hd1 : 0 ≤ det (axis (coordinate x)) (axis (coordinate y)) (axis (coordinate z)) := by
      simpa only [axis, product_coordinate hx, product_coordinate hy, product_coordinate hz] using hd0
    by simpa only [axis, product_coordinate hx, product_coordinate hy, product_coordinate hz] using
      (unorder sorted _ _ _ (at_coord hx) (at_coord hy) (at_coord hz) hd1)

#print axioms from_order

end T20.GapOrdinary
