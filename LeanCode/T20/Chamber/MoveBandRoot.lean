import T20.Chamber.MoveBandUpper
namespace T20.Chamber.Move.Bands
open T20.Rank (lowIdx highIdx)
open CaseGeometry Finset
open FaceLeaf0 (firstV secondV)
open scoped RealInnerProductSpace
noncomputable section

def scale : ℕ := 10^12
def lowerWord (d : ℕ) (e : E) := bottom d e * 62500
def upperWord (d : ℕ) (e : E) := top d e * 62500
def H2 : ℕ := 648025000000
def Hreal : ℝ := 0.805^2
def pWord (d : ℕ) (e : E) := (scale+upperWord d e)/2
def pmax (d : ℕ) (e : E) : ℝ := (1+high d e)/2
def rootWord (d : ℕ) (e : E) := Nat.sqrt ((pWord d e-H2)*(scale-H2))+1
def planeWord (d : ℕ) (e : E) := 2*(H2-rootWord d e)
def faceWord (d : ℕ) (e : E) :=
  max (planeWord d e) (if top d e < 6800000 then 850000000000 else 721050000000)
def val (n : ℕ) : ℝ := n/scale

theorem lowerVal (d : ℕ) (e : E) : val (lowerWord d e)=low d e := by
  unfold val lowerWord scale low size; push_cast; ring
theorem upperVal (d : ℕ) (e : E) : val (upperWord d e)=high d e := by
  unfold val upperWord scale high size;push_cast;ring
theorem val_add (x y : ℕ) : val (x+y)=val x+val y := by simp [val,add_div]
theorem val_max (x y : ℕ) : val (max x y)=max (val x) (val y) := by
  unfold val
  rw [Nat.cast_max]
  exact (max_div_div_right (Nat.cast_nonneg scale : (0:ℝ) ≤ scale) _ _).symm
theorem val_nonneg (x : ℕ) : 0 ≤ val x := by unfold val;positivity
theorem pVal (d : ℕ) (e : E) : val (pWord d e)=pmax d e := by
  have eq : pWord d e * 2=scale+upperWord d e := by unfold pWord scale upperWord;omega
  have real := congrArg val eq
  rw [val_add,upperVal] at real
  unfold val scale at real ⊢
  unfold pmax
  push_cast at real ⊢
  linarith only [real]

theorem sqrt_bound (d : ℕ) (e : E) (p : Hreal≤pmax d e) :
    Real.sqrt ((pmax d e-Hreal)*(1-Hreal))≤ val (rootWord d e) := by
  have h : val H2=Hreal := by norm_num [val,H2,Hreal,scale]
  have one : val scale=1 := by norm_num [val,scale]
  rw [←pVal,←h] at p
  have ps : H2 ≤ pWord d e := by
    unfold val at p
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num [scale] : (0:ℝ)<scale)).mp p
  have up : H2 ≤ scale := by decide
  have q := Nat.sqrt_lt.mp (show Nat.sqrt ((pWord d e-H2)*(scale-H2))<rootWord d e from Nat.lt_succ_self _)
  have qr : ((pWord d e:ℝ)-H2)*(scale-H2) ≤ (rootWord d e:ℝ)^2 := by
    have z := congrArg (fun n : ℕ => (n:ℝ)) (show rootWord d e * rootWord d e=(rootWord d e)^2 from (sq _).symm)
    have a := (Nat.cast_le (α:=ℝ)).mpr q.le
    push_cast [Nat.cast_sub ps,Nat.cast_sub up] at a z
    linarith only [a,z]
  apply (Real.sqrt_le_iff).mpr
  refine ⟨val_nonneg _,?_⟩
  rw [←pVal,←h,←one]
  dsimp only [val,scale] at *
  push_cast at qr ⊢
  linarith only [qr]

theorem plane_floor {Y : Config} {m} (hy : admissible Y) (h : Hull m Y) {x y z : Label}
    (tri : triangle m x y z) {d : ℕ} {e : E} (upper : product Y x y ≤ high d e) :
    val (planeWord d e) ≤ product Y z x + product Y z y := by
  obtain ⟨n,s,hn,hh,on,_⟩ := h.support _ (triangle_in_faces h.symmetric tri)
  have bound := edge_product_of_support hn (hy.2 x) (hy.2 y) (by norm_num : (0:ℝ)≤0.805)
    (hh.trans_eq (on x (by simp)).symm) (hh.trans_eq (on y (by simp)).symm)
  have he : (1+inner ℝ (Y x) (Y y))/2 ≤ pmax d e := by unfold pmax;unfold product at upper;linarith only [upper]
  have pp : Hreal≤pmax d e := by unfold Hreal;linarith only [bound,he]
  have root := sqrt_bound d e pp
  have support := T20.Rank.Geometry.support_sum (hy.2 x) (hy.2 y) (hy.2 z) hn
    (show Hreal ≤ s^2 by unfold Hreal;nlinarith only [hh]) (on x (by simp)) (on y (by simp)) (on z (by simp)) he
  have small : rootWord d e ≤ H2 := by
    have le : top d e ≤ 12448000 := by
      have chk : ∀ i : Fin 65, GridAngle.knotNum 16 i.val≤12448000 := by decide +kernel
      exact chk ⟨cutHi d e,by unfold cutHi;omega⟩
    apply Nat.succ_le_of_lt
    apply Nat.sqrt_lt.mpr
    unfold pWord upperWord scale H2
    omega
  have eq : val (planeWord d e)=2*(Hreal-val (rootWord d e)) := by
    unfold planeWord val scale
    push_cast [Nat.cast_sub small]
    norm_num [H2,Hreal];ring
  rw [eq]
  unfold product
  linarith only [support,root]
#print axioms plane_floor
end
end T20.Chamber.Move.Bands
