import T20.GridFractionBudget
import T20.GridFineCells
namespace T20.FineCells
open GridFraction AngleCells
noncomputable section

def fastBox (m : ℕ) (hm : 0 < m) (i : ℕ) : I :=
  ⟨GridAngle.knotNum m i,GridAngle.knotNum m (i+1),1000000*m,Nat.mul_pos (by decide) hm⟩
def fastRecip (m j k d : ℕ) : Q :=
  let n : ℕ := (d >>> (64*(j*(4*m)+k))) &&& (2^64-1)
  ⟨(n:ℤ),2^40,by decide⟩
theorem fastBox_range (m hm i) : (fastBox m hm i).range=box m i := by
  simp [I.range,fastBox,box,FaceBinning.qk]
theorem fastRecip_val (m j k d) : (fastRecip m j k d).val=recip m j k d := by norm_num [Q.val,fastRecip,recip]

def endI (a : I) (b : Bool) := if b then a.h else a.l
def cornerNum (u v w : I) (c : Fin 8) :=
  let D : ℤ := u.d
  let x := endI u (c.val.testBit 0)
  let y := endI v (c.val.testBit 1)
  let z := endI w (c.val.testBit 2)
  D^3-D*(x^2+y^2+z^2)+2*x*y*z
def checkDet (u v w : I) (r : Q) : Prop := 0<r.n ∧
  ∀ c : Fin 8, (u.d:ℤ)^3*(r.d:ℤ)^2 ≤ cornerNum u v w c*r.n^2
instance (u v w r) : Decidable (checkDet u v w r) := by unfold checkDet; infer_instance

private theorem end_val (a : I) (b : Bool) : ((endI a b:ℤ):ℚ)/a.d=endpoint a.range b := by
  cases b <;> rfl
theorem cornerNum_val (u v w : I) (dv : v.d=u.d) (dw : w.d=u.d) (c : Fin 8) :
    ((cornerNum u v w c:ℤ):ℚ)/(u.d:ℚ)^3=cornerD u.range v.range w.range c := by
  have ud : (u.d:ℚ)≠0 := by exact_mod_cast u.pos.ne'
  unfold cornerD dpoly
  rw [←end_val,←end_val,←end_val,dv,dw]
  unfold cornerNum
  push_cast
  field_simp
  <;> ring

theorem checkDet_sound {u v w : I} (dv : v.d=u.d) (dw : w.d=u.d) {r : Q} (h : checkDet u v w r) :
    detPass u.range v.range w.range r.val := by
  have ud : (0:ℚ)<u.d := by exact_mod_cast u.pos
  have rd : (0:ℚ)<r.d := by exact_mod_cast r.pos
  have rn : (0:ℚ)<r.n := by exact_mod_cast h.1
  refine ⟨div_pos rn rd,fun c => ?_⟩
  rw [←cornerNum_val u v w dv dw]
  change 1 ≤ ((cornerNum u v w c:ℤ):ℚ)/(u.d:ℚ)^3 * ((r.n:ℚ)/r.d)^2
  rw [div_pow,div_mul_div_comm,le_div_iff₀ (mul_pos (pow_pos ud _) (pow_pos rd _)),one_mul]
  exact_mod_cast h.2 c

def fastRot (u v w : I) (a : Fin 3) := if a=0 then (u,v,w) else if a=1 then (v,w,u) else (w,u,v)
def fastAngle (m : ℕ) (hm : 0 < m) (i j k raw invRaw : ℕ) : Prop :=
  let u := fastBox m hm i; let v := fastBox m hm j; let w := fastBox m hm k
  let r := fastRecip m j k invRaw
  0≤field m j k 0 raw → checkDet u v w r ∧ ∀ a : Fin 3,
    let (x,y,z) := fastRot u v w a
    y.h^2 < (y.d:ℤ)^2 ∧ z.h^2 < (z.d:ℤ)^2 ∧ ∀ neg : Bool,
      (budgetFast neg x y z r).le (Q.atom (field m j k ((if neg then 4 else 1)+a.val) raw))
instance (m hm i j k raw invRaw) : Decidable (fastAngle m hm i j k raw invRaw) := by
  unfold fastAngle
  dsimp only
  infer_instance

theorem fastAngle_sound (m hm i j k raw invRaw) (h : fastAngle m hm i j k raw invRaw) :
    angular m i j k raw invRaw := by
  intro active
  obtain ⟨d,cuts⟩ := h active
  have checked := checkDet_sound (u:=fastBox m hm i) (v:=fastBox m hm j) (w:=fastBox m hm k) rfl rfl d
  simp only [fastBox_range,fastRecip_val] at checked
  refine ⟨checked,fun a neg => ?_⟩
  have f := cuts a
  generalize he : fastRot (fastBox m hm i) (fastBox m hm j) (fastBox m hm k) a = t at f
  obtain ⟨x,y,z⟩ := t
  have price := Q.le_sound.mp (f.2.2 neg)
  rw [budget_val neg x y z _ f.1 f.2.1,Q.atom_val,fastRecip_val] at price
  have eq : (x.range,y.range,z.range)=rot (box m i) (box m j) (box m k) a := by
    fin_cases a <;> simp only [fastRot,rot,Fin.isValue,reduceCtorEq,↓reduceIte] at he ⊢ <;>
      rcases he with ⟨⟩ <;> simp [fastBox_range]
  rw [←eq]
  exact price
#print axioms fastAngle_sound
end
end T20.FineCells
