import T20.GridFastCells
namespace T20.FineCells
open AngleCells GridFraction
noncomputable section

def denominator (m : ℕ) : ℤ := ↑(1000000*m)
def suppNum (D x y z : ℤ) := 14079*(D^3-D*(x^2+y^2+z^2)+2*x*y*z)-51842*(D-x)*(D-y)*(D-z)
def stepSq (m i : ℕ) : ℤ := ((GridAngle.knotNum m (i+1):ℤ)-(GridAngle.knotNum m i:ℤ))^2
def squareSum (m i j k : ℕ) := stepSq m i + stepSq m j + stepSq m k
def cornerNumS (m i j k : ℕ) (c : Fin 8) :=
  let atK := fun (i : ℕ) (b : Bool) => (GridAngle.knotNum m (if b then i+1 else i):ℤ)
  suppNum (denominator m) (atK i (c.val.testBit 0)) (atK j (c.val.testBit 1)) (atK k (c.val.testBit 2))
def fastNode (m i j k row : ℕ) : Prop :=
  suppNum (denominator m) (GridAngle.knotNum m i) (GridAngle.knotNum m j) (GridAngle.knotNum m k)*2^24 ≤
    signed row (k*16+3) * (14079*(denominator m)^3)
def fastSupport (m i j k raw : ℕ) : Prop :=
  let d := denominator m
  let w := squareSum m i j k
  if field m j k 0 raw < 0 then weak m i j k ∨ ∀ c : Fin 8, 4*cornerNumS m i j k c + 14079*d*w < 0
  else w*2^24 ≤ field m j k 0 raw*(4*d^2)
instance (m i j k r) : Decidable (fastNode m i j k r) := by unfold fastNode; infer_instance
instance (m i j k r) : Decidable (fastSupport m i j k r) := by unfold fastSupport; dsimp only; infer_instance

private theorem denPos (m : ℕ) (hm : 0 < m) : (0:ℚ)<(denominator m:ℚ) := by
  simp [denominator,hm]

theorem suppQ_eval (D x y z : ℤ) (hD : D≠0) :
    support ((x:ℚ)/D) ((y:ℚ)/D) ((z:ℚ)/D) = (suppNum D x y z:ℚ)/(14079*(D:ℚ)^3) := by
  have zd : (D:ℚ)≠0 := by exact_mod_cast hD
  unfold support Support8.supportQ Support8.q suppNum
  push_cast
  field_simp
  <;> ring

theorem kn (m i : ℕ) : FaceBinning.qk m i = (GridAngle.knotNum m i:ℚ)/(denominator m:ℚ) := by simp [FaceBinning.qk,denominator]

theorem corner_eval (m i j k : ℕ) (hm : 0 < m) (c : Fin 8) :
    cornerR (box m i) (box m j) (box m k) c = (cornerNumS m i j k c:ℚ)/(14079*(denominator m:ℚ)^3) := by
  have nz : denominator m≠0 := by exact_mod_cast (denPos m hm).ne'
  unfold cornerR AngleCells.endpoint box cornerNumS
  cases ex : c.val.testBit 0 <;> cases ey : c.val.testBit 1 <;> cases ez : c.val.testBit 2 <;>
    simp only [ex,ey,ez,Bool.false_eq_true,if_false,if_true,↓reduceIte,kn] <;> exact suppQ_eval _ _ _ _ nz

theorem err_eval (m i j k : ℕ) : errQ (box m i) (box m j) (box m k)= (squareSum m i j k:ℚ)/(4*(denominator m:ℚ)^2) := by
  simp only [errQ,box,kn,squareSum,stepSq,Int.cast_add,Int.cast_pow,Int.cast_sub,Int.cast_natCast]
  ring

theorem fastNode_sound {m i j k row : ℕ} (hm : 0 < m) (h : fastNode m i j k row) : supportNode m i j k row := by
  unfold supportNode
  rw [kn,kn,kn]
  have dc := denPos m hm
  have nz : denominator m≠0 := by exact_mod_cast dc.ne'
  rw [show (GridAngle.knotNum m i:ℚ)=((GridAngle.knotNum m i:ℤ):ℚ) by simp,
      show (GridAngle.knotNum m j:ℚ)=((GridAngle.knotNum m j:ℤ):ℚ) by simp,
      show (GridAngle.knotNum m k:ℚ)=((GridAngle.knotNum m k:ℤ):ℚ) by simp,suppQ_eval _ _ _ _ nz]
  apply (div_le_div_iff₀ (by positivity) (by norm_num [scale] : (0:ℚ)<scale)).mpr
  unfold fastNode at h
  exact_mod_cast h

theorem fastSupport_sound {m i j k raw : ℕ} (hm : 0 < m) (h : fastSupport m i j k raw) : supportCell m i j k raw := by
  let d := (denominator m:ℚ)
  have dp : 0<d := denPos m hm
  unfold fastSupport at h
  unfold supportCell
  dsimp only
  dsimp only at h
  rw [err_eval]
  split <;> rename_i e
  · rw [if_pos e] at h
    rcases h with weak|cut
    · exact Or.inl weak
    right
    intro c
    rw [corner_eval _ _ _ _ hm c]
    have hk : 4*(cornerNumS m i j k c:ℚ)+14079*d*(squareSum m i j k:ℚ)<0 := by dsimp only [d]; exact_mod_cast cut c
    change (cornerNumS m i j k c:ℚ)/(14079*d^3) + (squareSum m i j k:ℚ)/(4*d^2) < 0
    field_simp
    <;> linarith only [hk]
  · rw [if_neg e] at h
    apply (div_le_div_iff₀ (by change (0:ℚ)<4*d^2; positivity) (by norm_num [scale] : (0:ℚ)<scale)).mpr
    exact_mod_cast h
#print axioms fastSupport_sound
end
end T20.FineCells
