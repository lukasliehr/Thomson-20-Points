import T20.FineSupportSound
import T20.AngleAllLevels
import T20.GridAngleRows
namespace T20.FineCells
open AngleCells CertRange Interpolation
noncomputable section

abbrev C (m : ℕ) := Fin (4*m)
abbrev Node (m : ℕ) := Fin (4*m+1)
def sub {m} (i : C m) (b : Bool) : Node m := if b then i.succ else i.castSucc
def wordAt {m} (rows : Node m → ℕ → ℕ) (i j k : C m) (ax : Fin 3) (p : Fin 8) : ℤ :=
  GridAngle.angularWord (rows (sub i (p.val.testBit 0)) (sub j (p.val.testBit 1)).val) (sub k (p.val.testBit 2)).val ax.val
def supAt {m} (rows : Node m → ℕ → ℕ) (i j k : C m) (p : Fin 8) : ℤ :=
  signed (rows (sub i (p.val.testBit 0)) (sub j (p.val.testBit 1)).val) ((sub k (p.val.testBit 2)).val*16+3)

private theorem scale_floor {n : ℕ} {θ : ℝ}
    (h : (n:ℝ)/GridAngle.S < θ ∧ θ < ((n:ℝ)+1)/GridAngle.S) :
    (n:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ (n:ℝ)+1 := by
  norm_num [GridAngle.S] at h ⊢
  constructor <;> linarith only [h.1,h.2]

theorem node_angles {m i j k raw : ℕ} (h : GridAngle.actualBounds m i j k raw) (a : Fin 3) :
    let θ := thetaAt (GridAngle.knot m i) (GridAngle.knot m j) (GridAngle.knot m k) a
    (GridAngle.angularWord raw k a.val:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ (GridAngle.angularWord raw k a.val:ℝ)+1 := by
  fin_cases a
  · exact scale_floor h.1
  · exact scale_floor h.2.1
  · exact scale_floor h.2.2

def cubeLoss (m j k raw : ℕ) (neg : Bool) (a : Fin 3) := field m j k ((if neg then 4 else 1)+a.val) raw

theorem angle_cell {m : ℕ} (rows : Node m → ℕ → ℕ) {i j k : C m} {raw invRaw : ℕ}
    (reg : ∀ i : C m, regular (box m i.val))
    (allNodes : ∀ (a b c : Node m), GridAngle.actualBounds m a.val b.val c.val (rows a b.val))
    (ok : angular m i.val j.val k.val raw invRaw) (active : 0≤field m j.val k.val 0 raw)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) (a : Fin 3) :
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (wordAt rows i j k a p:ℝ))
    let θ := thetaAt (coord (box m i.val) s) (coord (box m j.val) t) (coord (box m k.val) d) a
    M-(cubeLoss m j.val k.val raw false a:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ M+(cubeLoss m j.val k.val raw true a:ℝ) := by
  have v := ok active
  apply physical_all (reg i) (reg j) (reg k) v.1 hs ht hd (wordAt rows i j k) _ v.2 _ a
  intro ax p
  have hw := node_angles (allNodes (sub i (p.val.testBit 0)) (sub j (p.val.testBit 1)) (sub k (p.val.testBit 2))) ax
  simp only [← FaceBinning.grid_real] at hw
  dsimp only [vertexValues,segFor,box,GridSupport.corner,wordAt]
  push_cast
  cases ex : p.val.testBit 0 <;> cases ey : p.val.testBit 1 <;> cases ez : p.val.testBit 2 <;>
    simpa only [ex,ey,ez,sub,Fin.val_succ,Fin.val_castSucc,Bool.false_eq_true,if_false,if_true,↓reduceIte] using hw

theorem support_cell {m : ℕ} (rows : Node m → ℕ → ℕ) {i j k : C m} {raw : ℕ}
    (nodes : ∀ a b c : Node m, supportNode m a.val b.val c.val (rows a b.val))
    (ok : supportCell m i.val j.val k.val raw) (nw : ¬weak m i.val j.val k.val)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box m i.val) s) (coord (box m j.val) t) (coord (box m k.val) d)) :
    0 ≤ field m j.val k.val 0 raw ∧ 0 ≤ FaceCell.mean (GridSupport.weight s t d) (fun p => (supAt rows i j k p:ℝ))+
      (field m j.val k.val 0 raw:ℝ) := by
  apply support_sound ok nw _ _ hs ht hd feas
  intro p
  have h := nodes (sub i (p.val.testBit 0)) (sub j (p.val.testBit 1)) (sub k (p.val.testBit 2))
  unfold supportNode at h
  dsimp only [supAt,cornerR,box,AngleCells.endpoint]
  cases ex : p.val.testBit 0 <;> cases ey : p.val.testBit 1 <;> cases ez : p.val.testBit 2 <;>
    simpa only [ex,ey,ez,sub,Fin.val_succ,Fin.val_castSucc,Bool.false_eq_true,if_false,if_true,↓reduceIte] using h
#print axioms angle_cell
#print axioms support_cell
end
end T20.FineCells
