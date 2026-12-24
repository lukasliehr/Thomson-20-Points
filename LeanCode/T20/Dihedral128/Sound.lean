import T20.Dihedral128.Kernel
import T20.DihedralGrid
namespace T20.Dihedral128
open T20.Dihedral T20.Dihedral.Scalar CertRange Interpolation AngleCells
noncomputable section
def band (i : Fin 128) : Band := ⟨(bd 32 (axis128 i)).x,
  ⟨(roots i.castSucc:ℚ)/2^80,(bd 32 (axis128 i)).f.hi⟩⟩
set_option maxRecDepth 45000 in
set_option maxHeartbeats 0 in
theorem bandSpec : ∀ i : Fin 128, (band i).Good ∧ (band i).x.hi ≤ 0.778 ∧
    (band i).x.lo=FaceBinning.qk 32 i.val ∧ (band i).x.hi=FaceBinning.qk 32 (i.val+1) := by decide +kernel

theorem scalar_sound (i j k : Fin 128) (e : Fin 4) (loss : ℤ)
    (ok : Scalar.check 32 (2*e.val+1) (axis128 i) (axis128 j) (axis128 k) loss=true) :
    allowance (2*e.val+1) (band i) (band j) (band k) ≤ (loss:ℝ) := by
  let n := 2*e.val+1
  have h : Scalar.numer 32 n (axis128 i) (axis128 j) (axis128 k) ≤ loss*Scalar.denom 32 n := of_decide_eq_true ok
  have hr : (Scalar.numer 32 n (axis128 i) (axis128 j) (axis128 k):ℝ) ≤ (loss:ℝ)*(Scalar.denom 32 n:ℝ) := by exact_mod_cast h
  have pd : (0:ℝ)<Scalar.denom 32 n := by dsimp [Scalar.denom,Scalar.D,Scalar.E,Scalar.Q]; positivity
  exact (allow_bd 32 (by decide) e (axis128 i) (axis128 j) (axis128 k)).trans_le ((div_le_iff₀ pd).mpr hr)

private theorem cr (m base : Nat) (x y z : Scalar.Axis) (w mask : Nat) (h : selectC m x y z w base mask=true) (e : Fin 4)
    (on : mask.testBit e=true) : Scalar.check m (2*e.val+1) x y z (Planes.signed w (base+e.val))=true := by
  simp only [selectC,Bool.and_eq_true] at h
  fin_cases e <;> simp_all
private theorem vr (m i j k base w mask : Nat) (h : selectV m i j k w base mask=true) (e : Fin 4)
    (on : mask.testBit e=true) : nodePass m i j k (2*e.val+1) (Planes.signed w (base+e.val))=true := by
  simp only [selectV,Bool.and_eq_true] at h
  change Planes.nodeCut m i j k (2*e.val+1) (Planes.signed w (base+e.val))=true
  fin_cases e <;> simp_all

private theorem forceN {α} (z) (k : Nat → α) : CAP.frcN z k = k z := rfl
private theorem forceI {α} (z) (k : ℤ → α) : Planes.rank z k=k z := by cases z <;> rfl
private theorem fixedE {α} (v : Scalar.Axis) (fn : Scalar.Axis → α) : Planes.fixed v fn=fn v := by simp only [Planes.fixed,forceI]
private theorem nibble (m : Nat) (a : Fin 3) (e : Fin 4) :
    (part m a.val).testBit e.val = m.testBit (4*a.val+e.val) := by
  simp [part,Nat.testBit_and,Nat.testBit_shiftRight,show (15:Nat).testBit e.val=true by fin_cases e <;> decide,Nat.add_comm]

private theorem cell0 (i j k : Fin 128) (data fm : Nat) (hd : data<2^(32*(128*19))) (hf : fm<2^(32*64)) (ok : checkedCells i j 1 data fm=true)
    (active : mask16 fm k≠0) :
    let m := mask16 fm k; let w := Planes.chunk data k 19
    selectC 32 (axis128 i) (axis128 j) (axis128 k) w 7 (part m 0)=true ∧
    selectC 32 (axis128 j) (axis128 k) (axis128 i) w 11 (part m 1)=true ∧
    selectC 32 (axis128 k) (axis128 i) (axis128 j) w 15 (part m 2)=true := by
  have wd (w : Nat) (s : Nat) (h : w<2^(32*s)) : Planes.chunk w 0 s=w := by
    unfold Planes.chunk; simp [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,h,Nat.mod_eq_of_lt h]
  simp only [checkedCells,forceN,fixedE] at ok
  have row := (CAP.Enum.allBelow_iff _ _).mp ok
  have first := row 0 (by decide)
  simp only [forceN,fixedE,Nat.add_zero,wd _ _ hf] at first
  have ne : fm≠0 := by intro eq; simp [mask16,eq] at active
  rw [if_neg ne,wd _ _ hd] at first
  have val := (CAP.Enum.allBelow_iff _ _).mp first k.val k.isLt
  simp only [forceN,fixedE,if_neg active,Bool.and_eq_true] at val
  exact ⟨val.1.1,val.1.2,val.2⟩
private theorem word_mod (w b : Nat) (h : w<2^b) : (w >>> 0) &&& ((1 <<< b)-1) = w := by
  simp [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt h]

theorem cellBound (i j k : Fin 128) (a : Fin 3) (e : Fin 4) (data fm : Nat)
    (hd : data<2^(32*(128*19))) (hf : fm<2^(32*64)) (ok : checkedCells i j 1 data fm=true)
    (on : (mask16 fm k).testBit (4*a.val+e.val)=true) :
    let q := rotated i j k a
    allowance (2*e.val+1) (band q.1) (band q.2.1) (band q.2.2) ≤
      (Planes.signed data (k.val*19+7+4*a.val+e.val):ℝ) := by
  have nz : mask16 fm k≠0 := by intro eq; simp [eq] at on
  have hh := cell0 i j k data fm hd hf ok nz
  have hbit := (nibble (mask16 fm k) a e).trans on
  have cut : let q := rotated i j k a
             Scalar.check 32 (2*e.val+1) (axis128 q.1) (axis128 q.2.1) (axis128 q.2.2)
               (Planes.signed (Planes.chunk data k 19) (7+4*a.val+e.val))=true := by
    fin_cases a
    · exact cr _ _ _ _ _ _ _ hh.1 e hbit
    · exact cr _ _ _ _ _ _ _ hh.2.1 e hbit
    · exact cr _ _ _ _ _ _ _ hh.2.2 e hbit
  let q := rotated i j k a
  have rwWord (s) (h : s<19) : Planes.signed (Planes.chunk data k 19) s = Planes.signed data (k.val*19+s) := by
    have zr : Planes.chunk data 0 (19*128)=data := word_mod data _ hd
    have w := read_loss 32 0 k data s k.isLt h
    simpa only [Planes.lossWord,zr,Nat.zero_mul,Nat.zero_add] using w
  have val := scalar_sound q.1 q.2.1 q.2.2 e _ cut
  rw [rwWord _ (by have := a.isLt; have := e.isLt; omega)] at val
  simpa only [Nat.add_assoc] using val

theorem nodeBound (i j k : Fin 129) (a : Fin 3) (e : Fin 4) (data fm : Nat)
    (hd : data<2^(32*(129*16))) (hf : fm<2^(16*129)) (ok : checkedNodes i j 1 data fm=true)
    (on : (mask16 fm k).testBit (4*a.val+e.val)=true) :
    2^24*rotatedVal a (2*e.val+1) (FaceBinning.qk 32 i) (FaceBinning.qk 32 j) (FaceBinning.qk 32 k) ≤
    (Planes.signed data (k.val*16+4+4*a.val+e.val):ℝ) := by
  have nz : mask16 fm k≠0 := by intro eq; simp [eq] at on
  have mask0 : fm≠0 := by intro eq; simp [mask16,eq] at nz
  simp only [checkedNodes,forceN] at ok
  have row := (CAP.Enum.allBelow_iff _ _).mp ok 0 (by decide)
  have eq0 : Planes.chunk data 0 (129*16)=data := word_mod data _ hd
  simp only [Nat.mul_zero,Nat.add_zero,word_mod fm _ hf,if_neg mask0,eq0] at row
  have pick := (CAP.Enum.allBelow_iff _ _).mp row k.val k.isLt
  simp only [if_neg nz,Bool.and_eq_true] at pick
  have hb := (nibble (mask16 fm k) a e).trans on
  have cut : 2^24*rotatedVal a (2*e.val+1) (FaceBinning.qk 32 i) (FaceBinning.qk 32 j) (FaceBinning.qk 32 k) ≤
          (Planes.signed (Planes.chunk data k 16) (4+4*a.val+e.val):ℝ) := by
    fin_cases a
    · exact nodePass_sound 32 i j k _ (by decide) _ (vr _ _ _ _ _ _ _ pick.1.1 e hb)
    · exact nodePass_sound 32 j k i _ (by decide) _ (vr _ _ _ _ _ _ _ pick.1.2 e hb)
    · exact nodePass_sound 32 k i j _ (by decide) _ (vr _ _ _ _ _ _ _ pick.2 e hb)
  have shift := read_node 32 0 k data (4+4*a.val+e.val) k.isLt (by have := a.isLt; have := e.isLt; omega)
  simp only [Planes.nodeWord,eq0,Nat.zero_mul,Nat.zero_add] at shift
  rw [shift] at cut; simpa only [Nat.add_assoc] using cut
#print axioms cellBound
#print axioms nodeBound
end
end T20.Dihedral128
