import T20.NumericGeometry

namespace T20.Numeric
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

theorem energyNumerics :
    eFloor.ltTest (totalEnergy nominal) && (totalEnergy nominal).ltTest eCeil := by decide +kernel

def vb (x : V3) := (x.1.ball,x.2.1.ball,x.2.2.ball)

theorem rowsBall {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball) (i : ℕ) :
    vb (rows p i) = vb (rows q i) := by
  unfold rows
  split <;> simp [vb, rot, Value.add, Value.sub, Value.mul, Value.sqrt, h]

private def gb (x y : Ball × Ball × Ball) : Ball :=
  CAP.Interval.fadd offset (CAP.Interval.fadd offset (CAP.Interval.fmul precision offset x.1 y.1)
    (CAP.Interval.fmul precision offset x.2.1 y.2.1)) (CAP.Interval.fmul precision offset x.2.2 y.2.2)

theorem gramBall {x y u v : V3} (hx : vb x = vb u) (hy : vb y = vb v) :
    (gram x y).ball = (gram u v).ball := by
  change gb (vb x) (vb y) = gb (vb u) (vb v)
  rw [hx,hy]

theorem chargeBall {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball) (i j : ℕ) :
    (charge p i j).ball = (charge q i j).ball := by
  simp only [charge,Value.inv,Value.sqrt,Value.sub,Value.mul,gramBall (rowsBall h i) (rowsBall h j)]

theorem foldBall (l : List ℕ) {f g : ℕ → Value} (h : ∀ i, (f i).ball = (g i).ball)
    (a b : Value) (hab : a.ball = b.ball) :
    (l.foldl (fun x i => x.add (f i)) a).ball = (l.foldl (fun x i => x.add (g i)) b).ball := by
  induction l generalizing a b with
  | nil => exact hab
  | cons j tl ih =>
    simp only [List.foldl_cons]
    apply ih
    exact congrArg₂ (CAP.Interval.fadd offset) hab (h j)

theorem totalBall {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball) :
    (totalEnergy p).ball = (totalEnergy q).ball :=
  foldBall _ (fun i => foldBall _ (fun k => chargeBall h i (i+k+1)) _ _ rfl) _ _ rfl

theorem narrowEnergy (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    let E := (totalEnergy (fun i => narrow i (u i) (hu i))).real
    eFloor.real < E ∧ E < eFloor.real + 1 / 10^100 := by
  let p := fun i => narrow i (u i) (hu i)
  have hb : (totalEnergy p).ball = (totalEnergy nominal).ball := totalBall (fun _ => rfl)
  have hc := Bool.and_eq_true_iff.mp energyNumerics
  constructor
  · apply Value.lt_of_test eFloor (totalEnergy p)
    simpa only [Value.ltTest,Value.sub,hb] using hc.1
  · have heq : eCeil.real = eFloor.real + 1 / 10^100 := by
      change eFloor.real + (↑(1 : ℕ) : ℝ) / ↑((10 : ℕ)^100) = _
      norm_num
    rw [← heq]
    apply Value.lt_of_test (totalEnergy p) eCeil
    simpa only [Value.ltTest,Value.sub,hb] using hc.2

#print axioms narrowEnergy
end T20.Numeric
