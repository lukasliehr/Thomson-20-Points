import T20.DihedralTensor
import CAP.Core.PackedLemmas
namespace T20.Dihedral
open CertRange Interpolation AngleCells
noncomputable section
private theorem read_chunk (raw index size off : Nat) (lt : off<size) :
    Planes.signed (Planes.chunk raw index size) off = Planes.signed raw (size*index+off) := by
  have w (u j : Nat) : (u >>> (32*j) &&& 4294967295) = CAP.slot 32 u j := rfl
  have c : Planes.chunk raw index size=(raw/2^(32*(size*index)))%2^(32*size) := by
    unfold Planes.chunk
    rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
      show index*32*size=32*(size*index) by ring]
  have eq := (CAP.slot_mod 32 _ size off lt).trans (CAP.slot_div 32 raw (size*index) off)
  simp only [Planes.signed,w,c,eq]

theorem read_loss (m j k raw f : Nat) (hk : k<4*m) (hf : f<19) :
    Planes.signed (Planes.lossWord m j k raw) f = Planes.signed raw ((j*(4*m)+k)*19+f) := by
  unfold Planes.lossWord
  rw [read_chunk _ _ _ _ hf,read_chunk _ _ _ _ (by omega : 19*k+f < 19*(4*m))]
  congr 1; ring
theorem read_node (m j k raw f : Nat) (hk : k<4*m+1) (hf : f<16) :
    Planes.signed (Planes.nodeWord m j k raw) f = Planes.signed raw ((j*(4*m+1)+k)*16+f) := by
  unfold Planes.nodeWord
  rw [read_chunk _ _ _ _ hf,read_chunk _ _ _ _ (by omega : 16*k+f < 16*(4*m+1))]
  congr 1; ring
def gridAt (m i : Nat) (s : ℝ) := GridSupport.lerp s (FaceBinning.qk m i) (FaceBinning.qk m (i+1))
def bumpNode {n : Nat} (i : Fin n) (b : Bool) : Fin (n+1) := if b then i.succ else i.castSucc

theorem grid_bound (l : FaceBinning.Level)
    (nodes : Fin (4*FaceBinning.sub l+1) → Nat) (cells : Fin (4*FaceBinning.sub l) → Nat)
    (hn : ∀ i : Fin (4*FaceBinning.sub l+1), Planes.nodes (FaceBinning.sub l) i (nodes i)=true)
    (hc : ∀ i : Fin (4*FaceBinning.sub l), Planes.plane (FaceBinning.sub l) i (cells i)=true)
    (i j k : Fin (4*FaceBinning.sub l)) (active : 0 ≤ Planes.signed (cells i) ((j.val*(4*FaceBinning.sub l)+k.val)*19))
    (a : Fin 3) (e : Fin 4) {s t d : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    let m := FaceBinning.sub l
    let row (p : Fin 8) := Planes.signed (nodes (bumpNode i (p.val.testBit 0)))
      ((((bumpNode j (p.val.testBit 1)).val*(4*m+1)+(bumpNode k (p.val.testBit 2)).val)*16)+4+4*a.val+e.val)
    2^24*rotatedVal a (2*e.val+1) (gridAt m i s) (gridAt m j t) (gridAt m k d) ≤
      FaceCell.mean (GridSupport.weight s t d) (fun p => (row p:ℝ)) +
      (Planes.signed (cells i) ((j.val*(4*m)+k.val)*19+7+4*a.val+e.val):ℝ) := by
  let m := FaceBinning.sub l
  let n := 2*e.val+1
  let X := segFor (bin m i).x (bands l i).1 hs
  let Y := segFor (bin m j).x (bands l j).1 ht
  let Z := segFor (bin m k).x (bands l k).1 hd
  have hm : 0 < m := by fin_cases l <;> decide
  have ok : 0 ≤ Planes.signed (Planes.lossWord m j k (cells i)) 0 := by
    rw [read_loss _ _ _ _ _ k.isLt (by decide),Nat.add_zero]; exact active
  let r := rotated (bin m i) (bin m j) (bin m k) a
  let raw := Planes.signed (cells i) ((j.val*(4*m)+k.val)*19+7+4*a.val+e.val)
  have ac : allowance n r.1 r.2.1 r.2.2 ≤ (raw:ℝ) := by
    have hj := Planes.plane_cut hm (hc i) j k j.isLt k.isLt ok a e
    rw [read_loss _ _ _ _ _ k.isLt (by have := a.isLt; have := e.isLt; omega)] at hj
    simp only [Nat.add_assoc] at hj
    dsimp only [r,raw,n]
    simp only [Nat.add_assoc]
    fin_cases a <;> exact hj
  have c := tensor a n (bands l i) (bands l j) (bands l k) (capOn l i) (capOn l j) (capOn l k) hs ht hd
  apply c.trans
  apply add_le_add _ ac
  unfold FaceCell.mean; rw [Finset.mul_sum]
  apply Finset.sum_le_sum; intro p _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (GridSupport.weight_nonneg hs ht hd p)
  let A := bumpNode i (p.val.testBit 0); let B := bumpNode j (p.val.testBit 1); let C := bumpNode k (p.val.testBit 2)
  have h := Planes.plane_node hm (hn A) B C B.isLt C.isLt a e
  rw [read_node _ _ _ _ _ C.isLt (by have := a.isLt; have := e.isLt; omega)] at h
  have pt (q : Fin (4*m)) (v : Bool) : (if v then ((bin m q).x.hi:ℝ) else ((bin m q).x.lo:ℝ)) =
      (FaceBinning.qk m (bumpNode q v):ℝ) := by cases v <;> rfl
  change 2^24*rotatedVal a n (if p.val.testBit 0 then ((bin m i).x.hi:ℝ) else ((bin m i).x.lo:ℝ))
    (if p.val.testBit 1 then ((bin m j).x.hi:ℝ) else ((bin m j).x.lo:ℝ))
    (if p.val.testBit 2 then ((bin m k).x.hi:ℝ) else ((bin m k).x.lo:ℝ)) ≤ _
  rw [pt,pt,pt]
  simpa only [Nat.add_assoc] using h
#print axioms grid_bound
end
end T20.Dihedral
