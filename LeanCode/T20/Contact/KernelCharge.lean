import T20.Contact.Estimates
namespace T20.Counts.Data
open T20.Inner Rank Finset T20.Separation
noncomputable section
set_option maxHeartbeats 220000

variable (D : Data) (Y : Config)

def mass := ∑ i, D.z i ^ 2
def zvalue (i j : I) := wideSum D.z (gram Y i j)
def price (i j : I) := 2*D.zvalue Y i j
theorem trace_pos (ha : admissible Y) : 0 ≤ (20:ℝ)*D.mass + pairs (D.price Y) := by
  have pos : 0≤∑ i,∑ j,D.zvalue Y i j := by
    simp only [zvalue,wideSum]
    rw [Packed.rotate_sum]
    apply sum_nonneg
    intro k _
    let t : Fin 25 := ⟨k.val+1,by omega⟩
    simpa only [wideLeg,gram,←Zonal.bank_value,t,pow_two] using
      Zonal.legendre_positive t univ Y ha.2 (fun _ => D.z k)
  have diag (i : I) : D.zvalue Y i i=D.mass := by
    have one (k : Fin 24) : (wideLeg k).val 1=1 :=
      (Zonal.bank_value ⟨k.val+1,by omega⟩ 1).symm.trans (Zonal.legendre_one _)
    simp [zvalue,wideSum,mass,gram,ha.2,one]
  have eq : (∑ i,∑ j,D.zvalue Y i j)=20*D.mass+pairs (D.price Y) := by
    have e (i j : I) : D.zvalue Y i j = (if i=j then D.mass else 0) + (if i≠j then D.zvalue Y i j else 0) := by
      by_cases h : i=j
      · subst j; simp [diag]
      · simp [h]
    conv_lhs => enter [2,i,2,j];rw [e i j]
    simp only [sum_add_distrib]
    rw [split_pair]
    have pair_eq : (fun i j => D.zvalue Y i j+D.zvalue Y j i)=D.price Y := by
      funext i j
      simp only [price,zvalue,gram_symm Y j i,two_mul]
    rw [pair_eq]
    simp [I]
  exact pos.trans_eq eq

def weights (i j : I) := (D.rad (flag Y i j)).linear (gram Y i j)
def columns : Roots where
  count := 13
  rank := 18
  amp := fun i m r j => if i = j then 0 else D.amp m r (tag Y i j)

def corrected := (D.columns Y).S Y - mixedForce Y (D.weights Y)
def allocated (i j _ : I) := D.pair (tag Y i j)/18
def bonus (i j k : I) := D.credit (tag Y i j) (tag Y i k) (tag Y j k)

theorem zero : rootConst (D.corrected Y) = 0 := by
  simp [rootConst, corrected, columns, mixedForce, Roots.S]

theorem at_root {i j k : I} (h : i ≠ j) (g : i ≠ k) :
    (D.columns Y).S Y i j k = D.kernel (tag Y i j) (tag Y i k) (tag Y j k) := by
  simp only [Roots.S,columns,if_neg h,if_neg g,kernel]
  rfl

variable {D Y}
structure Inputs (D : Data) (Y : Config) : Prop where
  prep : D.Prepared
  adm : admissible Y
  cap : Cap Y

theorem Inputs.pair (h : D.Inputs Y) (i j : I) (ij : i < j) :
    shareSum (D.allocated Y) i j + rootPair (D.corrected Y) i j + D.price Y i j ≤
      ‖Y i-Y j‖⁻¹ + 0 + 0 := by
  have radial := h.prep.approx (x:=tag Y i j) (allowed h.adm h.cap ij.ne)
  rw [show (tag Y i j).t=gram Y i j by rfl,Valence.rootlen h.adm] at radial
  have dist : shareSum (D.allocated Y) i j = D.pair (tag Y i j) := by
    unfold shareSum allocated
    rw [Valence.Data.fifteen ij.ne]
    ring
  have split : rootPair (D.corrected Y) i j = rootPair ((D.columns Y).S Y) i j -
      rootPair (mixedForce Y (D.weights Y)) i j := by
    simp only [rootPair, corrected, Pi.sub_apply]
    ring
  have sym (a b : I) : D.weights Y a b=D.weights Y b a := by
    rw [weights,weights,flag_swap Y a b,gram_symm Y a b]
  have e (a b) : (D.columns Y).S Y a a b = 0 := by simp [Roots.S,columns]
  have f (a b) : (D.columns Y).S Y a b a = 0 := by simp [Roots.S,columns]
  have diag (a : I) : tag Y a a=⟨false,1⟩ := by simp [tag,flag_diag,gram,h.adm.2]
  rw [dist,split,force_diagonal h.adm sym ij.ne]
  simp only [rootPair,e,f,D.at_root Y ij.ne ij.ne,D.at_root Y ij.ne' ij.ne',diag,tag_swap Y j i,price,zvalue,Data.pair]
  simp only [tag,weights] at radial ⊢
  linarith only [radial]

theorem Inputs.corner (h : D.Inputs Y) {i j k : I} (a : i ≠ j) (b : i ≠ k) :
    D.corrected Y i j k ≤ D.term (tag Y i j) (tag Y i k) (tag Y j k) := by
  have der := h.prep.deriv (x:=tag Y i k) (allowed h.adm h.cap b)
  rw [show (tag Y i k).t=gram Y i k by rfl,Valence.rootlen h.adm] at der
  have w : |-(D.weights Y i j)| ≤ D.bound (flag Y i j) := by
    rw [abs_neg]; exact h.prep.coeff (x:=tag Y i j) (allowed h.adm h.cap a)
  have r := Valence.estimate (s:=-D.weights Y i j) (t:=(‖Y i-Y k‖⁻¹)^3) (Valence.mixed_abs h.adm i j k) w der
  rw [corrected,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,D.at_root Y a b,mixed_eq _ _ a,term]
  apply sub_le_sub_left
  simp only [correction,tag,weights] at r ⊢
  linarith only [r]
#print axioms Inputs.pair
#print axioms Inputs.corner
#print axioms trace_pos
end
end T20.Counts.Data
