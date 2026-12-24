import T20.DihedralExact
namespace T20.Dihedral
open CertRange
noncomputable section
namespace Box
def stage {α} (b : Box) (k : Box → α) : α :=
  Pair.forceInt b.l fun l => Pair.forceInt b.h fun h => k ⟨l,h,b.d,b.pos⟩
@[simp] theorem stage_eq {α} (b : Box) (k : Box → α) : stage b k = k b := by simp only [stage,Pair.forceInt_eq]
end Box

def axisBox (m i : Nat) (hm : 0 < m) : Box :=
  ⟨GridAngle.knotNum m i,GridAngle.knotNum m (i+1),1000000*m,by positivity⟩
def radBox (m i : Nat) : Box := ⟨rootWords (Fin.ofNat 65 (i*(16/m))),
  ((rootWords (Fin.ofNat 65 ((i+1)*(16/m))):ℤ)+1),2^80,by decide⟩
structure FastBand where
  x : Box
  f : Box
def fastBin (m i : Nat) (hm : 0 < m) : FastBand := ⟨axisBox m i hm,radBox m i⟩
def decode (b : FastBand) : Band := ⟨b.x.read,b.f.read⟩
theorem bin_eq (m i) (hm : 0 < m) : decode (fastBin m i hm) = bin m i := by
  norm_num [fastBin,decode,axisBox,radBox,bin,Box.read,FaceBinning.qk]

def fastBudget (n : Nat) (u v w : FastBand) : Box :=
  Box.stage (Box.rat stepQ) fun stepB =>
  Box.stage (((Box.pt 1).add u.x).sub v.x |>.sub w.x) fun L =>
  Box.stage (((Box.rat 0.778).sub u.x).mul stepB) fun Z =>
  Box.stage ((Box.rat ((n:ℚ)*((n-1:Nat):ℚ)*stepQ^2)).mul (Z.pow (n-2)) |>.mul L) fun A =>
  Box.stage ((Box.rat (2*(n:ℚ)*stepQ)).mul (Z.pow (n-1))) fun B =>
  Box.stage (A.sub B |>.mul v.f |>.mul w.f) fun X =>
  let side (v w : FastBand) := let Q := ((Box.pt 3).mul L).sub ((Box.pt 4).mul ((Box.pt 1).sub v.x))
    ((Z.pow n).mul Q |>.mul (v.f.pow 5) |>.mul w.f)
  Box.stage (side v w) fun Y => Box.stage (side w v) fun Z2 =>
  (((u.x.width.pow 2).mul X.cost).add ((v.x.width.pow 2).mul Y.cost) |>.add ((w.x.width.pow 2).mul Z2.cost)) |>.mul (Box.pt (2^21))

private theorem pt_add (a b : ℚ) : (R.pt a).add (R.pt b) = R.pt (a+b) := rfl
private theorem pt_mul (a b : ℚ) : (R.pt a).mul (R.pt b) = R.pt (a*b) := by simp [R.pt,R.mul]
private theorem pt_pow (a : ℚ) (n : Nat) : (R.pt a).pow n = R.pt (a^n) := by induction n with
  | zero => simp [R.pow]
  | succ n ih => simp [R.pow,ih,pt_mul,pow_succ]
private theorem linSwap (x y z : R) : linR x y z = linR x z y := by
  unfold linR R.add R.sub; congr 1 <;> ring
theorem fast_correct (n : Nat) (u v w : FastBand) :
    (fastBudget n u v w).read = R.pt (budget n (decode u) (decode v) (decode w)) := by
  unfold fastBudget budget decode xr yr linR zetaR
  simp only [Box.stage_eq,Box.read_pow,Box.read_mul,Box.read_sub,Box.read_add,Box.read_pt,Box.read_rat,Box.cost_val,Box.width_val,pt_pow,pt_mul,pt_add]
  simp only [show ((R.pt 1).add u.x.read |>.sub w.x.read |>.sub v.x.read) = ((R.pt 1).add u.x.read |>.sub v.x.read |>.sub w.x.read) from linSwap ..,Int.cast_ofNat,Int.cast_pow] 
  congr 1 <;> simp [AngleCells.cost] <;> ring
end
end T20.Dihedral
