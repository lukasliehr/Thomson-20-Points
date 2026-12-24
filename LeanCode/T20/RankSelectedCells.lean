import T20.FinePhysicalCells
import T20.RankSparseLink
import T20.RankVisitBits
namespace T20.RankAngles
open T20.FineCells
noncomputable section

theorem valid128 : ∀ i : Fin 128, AngleCells.regular (box 32 i.val) := by unfold AngleCells.regular; decide +kernel

def corner128 (i : Fin 128) (c : Fin 8) (j : ℕ) := sub (m:=32) i (c.val.testBit j)

theorem marked_node {i j k : Fin 128} {n : Fin 129 → ℕ} {a : ℕ} {c : Fin 8}
    (h : RankVisit.cornerBit (n i.castSucc) (n i.succ) j.val k.val c a=true) :
    (n (corner128 i c 0)).testBit (8*((corner128 j c 1).val*129+(corner128 k c 2).val)+a)=true := by
  cases ha : c.val.testBit 0 <;> cases hb : c.val.testBit 1 <;> cases hc : c.val.testBit 2 <;>
    simpa [corner128,RankVisit.cornerBit,sub,ha,hb,hc] using h

theorem flags_at {a : Fin 3} {j k : Fin 129} {slab : ℕ}
    (h : slab.testBit (8*(j.val*129+k.val)+a.val)=true) :
    axisBit ((slab >>> (8*129*j.val)) &&& (2^(8*129)-1)) k.val a.val=true := by
  have small : 8*k.val+a.val < 8*129 := by omega
  unfold axisBit
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one,decide_eq_true small,Bool.and_true]
  convert h using 2 <;> omega

theorem of_components (i j k : Fin 129) (word : ℕ)
    (h : ∀ a : Fin 3, GridAngle.Bound (GridAngle.angularWord word k.val a.val) (argument i j k a)) :
    GridAngle.actualBounds 32 i.val j.val k.val word := ⟨h 0,h 1,h 2⟩
open AngleCells CertRange Interpolation
theorem selected_angle {m : ℕ} (rows : Node m → ℕ → ℕ) {i j k : C m} {raw invRaw : ℕ}
    (reg : ∀ i : C m, regular (box m i.val))
    (allNodes : ∀ p : Fin 8, let a:=sub i (p.val.testBit 0); let b:=sub j (p.val.testBit 1); let c:=sub k (p.val.testBit 2)
      GridAngle.actualBounds m a.val b.val c.val (rows a b.val))
    (ok : angular m i.val j.val k.val raw invRaw) (active : 0≤field m j.val k.val 0 raw)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1) (a : Fin 3) :
    let M := FaceCell.mean (GridSupport.weight s t d) (fun p => (wordAt rows i j k a p:ℝ))
    let θ := thetaAt (coord (box m i.val) s) (coord (box m j.val) t) (coord (box m k.val) d) a
    M-(cubeLoss m j.val k.val raw false a:ℝ) ≤ (2^24:ℝ)*θ ∧ (2^24:ℝ)*θ ≤ M+(cubeLoss m j.val k.val raw true a:ℝ) := by
  have v := ok active
  apply physical_all (reg i) (reg j) (reg k) v.1 hs ht hd (wordAt rows i j k) _ v.2 _ a
  intro ax p
  have hw := node_angles (allNodes p) ax
  simp only [← FaceBinning.grid_real] at hw
  dsimp only [vertexValues,segFor,box,GridSupport.corner,wordAt]
  push_cast
  cases ex : p.val.testBit 0 <;> cases ey : p.val.testBit 1 <;> cases ez : p.val.testBit 2 <;>
    simpa only [ex,ey,ez,sub,Fin.val_succ,Fin.val_castSucc,Bool.false_eq_true,if_false,if_true,↓reduceIte] using hw

theorem selected_support {m : ℕ} (rows : Node m → ℕ → ℕ) {i j k : C m} {raw : ℕ}
    (nodes : ∀ p : Fin 8, let a:=sub i (p.val.testBit 0); let b:=sub j (p.val.testBit 1); let c:=sub k (p.val.testBit 2)
      supportNode m a.val b.val c.val (rows a b.val))
    (ok : supportCell m i.val j.val k.val raw) (nw : ¬weak m i.val j.val k.val)
    {s t d : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (hd : d ∈ Set.Icc 0 1)
    (feas : 0 ≤ GridSupport.support (Support8.q:ℝ) (coord (box m i.val) s) (coord (box m j.val) t) (coord (box m k.val) d)) :
    0 ≤ field m j.val k.val 0 raw ∧ 0 ≤ FaceCell.mean (GridSupport.weight s t d) (fun p => (supAt rows i j k p:ℝ))+
      (field m j.val k.val 0 raw:ℝ) := by
  apply support_sound ok nw _ _ hs ht hd feas
  intro p
  have h := nodes p
  dsimp only at h
  unfold supportNode at h
  dsimp only [supAt,cornerR,box,AngleCells.endpoint]
  cases ex : p.val.testBit 0 <;> cases ey : p.val.testBit 1 <;> cases ez : p.val.testBit 2 <;>
    simpa only [ex,ey,ez,sub,Fin.val_succ,Fin.val_castSucc,Bool.false_eq_true,if_false,if_true,↓reduceIte] using h
#print axioms selected_angle
#print axioms selected_support
end
end T20.RankAngles
