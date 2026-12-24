import T20.GapOrdinary.InnerChart
import T20.GapOrdinary.FlexSorted

noncomputable section
namespace T20.GapOrdinary.Enclose
open CAP.Bernstein Gap Bern Bern.Sorted

def UnitI (x : ℝ) := x ∈ Set.Icc (0:ℝ) 1
def Claim (w : Witness) (x y z : ℝ) : Prop :=
  UnitI x → UnitI y → UnitI z →
    0 ≤ det (point x) (point y) (point z) → 0 ≤ slack w (point x) (point y) (point z)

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
  ∀ x y z : ℝ, x ≤ y → y ≤ z → UnitI x → UnitI y → UnitI z →
    pEval P Y x y z ≤ 0 → 0 ≤ pEval P X x y z

theorem ordered {P : Params} {r : Compression} {X Y x0 y0 : ℕ} (pre : Pre P)
    (cap : Capacity P r)
    (px : rootOk P X = true ∧ dominates P r (rootX P X) x0 = true)
    (py : rootOk P Y = true ∧ dominates P r (rootX P Y) y0 = true)
    (std : Gap.Unit.Standard P)
    (safe : SafeOn (slim P r) origin x0 y0) : OrderedSign P X Y := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,_⟩ := std
  intro x y z xy yz ax ay az det
  let w : ℕ → ℝ := fun a => if a=0 then x else if a=1 then y else z
  let u : ℕ → ℝ := fun a => 1-w a
  have walls (q : ℕ) : UnitI (w q) := by
    dsimp [w]
    split_ifs <;> assumption
  exact
    have hu : ∀ i, 0 ≤ u i := fun j => sub_nonneg.mpr (walls j).2
    have hv : ∀ i, 0 ≤ w i := fun j => (walls j).1
    have ready : Guard origin u w := ⟨w,xy,yz,fun j => by simp [u,origin,Bin.At,Sorted.base]⟩
    have e1 : P.q1*x = P.c1+P.w1*x-P.o1 := by simp [a,b,c,d]
    have e2 : P.q2*y = P.c2+P.w2*y-P.o2 := by simp [e,f,g,h]
    have e3 : P.q3*z = P.c3+P.w3*z-P.o3 := by simp [i,j,k,l]
    le_of_not_gt (fun bad =>
      let XX := root_bad P X px.1 x y z x y z e1 e2 e3 true bad.le (fun _ => bad)
      let YY := root_bad P Y py.1 x y z x y z e1 e2 e3 false det (by simp)
      safe u w hu hv ready (bad_slim pre cap px.2 hu hv XX) (bad_slim pre cap py.2 hu hv YY))


def coord (x : ℝ) := (389 - 500*x)/889

theorem coord_point (x : ℝ) : point (coord x) = x := by
  unfold point coord
  ring

theorem coord_mem {x : ℝ} (hx : x ∈ Set.Icc (-1:ℝ) 0.778) : UnitI (coord x) := by
  unfold UnitI coord
  constructor <;> linarith [hx.1,hx.2]

theorem apply_sign {w : Witness} (hs : Small w)
    {P : Params} {X Y d : ℕ} (hd : 0 < d)
    (px : signedIdentity (source w) P X d = true)
    (py : signedIdentity barrier P Y d = true)
    (ok : OrderedSign P X Y) : Ordinary w := by
  have sorted (x y z : ℝ) (xy : x ≤ y) (yz : y ≤ z) : Claim w x y z := by
    intro hx hy hz h
    have pos := mul_pos (mul_pos (scaled_pos hx) (scaled_pos hy)) (scaled_pos hz)
    have neg : pEval P Y x y z ≤ 0 := by
      simpa only [zero_mul] using
        (div_le_iff₀ (show (0:ℝ)<d by exact_mod_cast hd)).mp
          (((signed_sound_R hd py x y z).symm.trans (barrier_val x y z)).le.trans
            (mul_nonpos_of_nonneg_of_nonpos pos.le (neg_nonpos.mpr h)))
    have sign := (div_nonneg (ok x y z xy yz hx hy hz neg) (Nat.cast_nonneg d)).trans_eq
      ((signed_sound_R hd px x y z).symm.trans (source_val w hx hy hz))
    exact (nonneg_of_mul_nonneg_right sign pos).trans (surrogate hs hx hy hz)
  intro x y z hx hy hz h
  have orderedAll := unorder sorted (coord x) (coord y) (coord z)
    (coord_mem hx) (coord_mem hy) (coord_mem hz)
  simpa only [coord_point] using orderedAll (by simpa only [coord_point] using h)
#print axioms ordered
#print axioms apply_sign
end T20.GapOrdinary.Enclose
