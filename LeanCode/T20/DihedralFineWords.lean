import T20.DihedralNodeCheck
namespace T20.Dihedral
open AngleCells Interpolation
noncomputable section
def nodeAt16 (i : Fin 16) (b : Bool) : Fin 17 := if b then i.succ else i.castSucc
def corner16 (i j k : Fin 16) (a : Fin 3) (e : Fin 4) (p : Fin 8) :=
  node16 (nodeAt16 i (p.val.testBit 0)) (nodeAt16 j (p.val.testBit 1)) (nodeAt16 k (p.val.testBit 2)) a e
private theorem good16 (i : Fin 16) : (bin 4 i).Good := bands 1 i
def at16 (i : Fin 16) (s : ℝ) := GridSupport.lerp s (FaceBinning.qk 4 i) (FaceBinning.qk 4 (i.val+1))
set_option maxHeartbeats 1500000 in
theorem physical16_from (i j k : Fin 16) (cut : check16 i j k) (vert : ∀ i j k, verifyNode16 i j k)
    (hx : 0≤err16 i j k 0) (a : Fin 3) (e : Fin 4) {s t d : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1) :
    2^24*rotatedVal a (2*e.val+1) (at16 i s) (at16 j t) (at16 k d) ≤
      FaceCell.mean (GridSupport.weight s t d) (fun p => (corner16 i j k a e p:ℝ)) + (loss16 i j k a e:ℝ) := by
  have vertex : ∀ p, 2^24 * vertexValues (rotatedVal a (2*e.val+1)) (segFor (bin 4 i).x (good16 i).1 hs)
      (segFor (bin 4 j).x (good16 j).1 ht) (segFor (bin 4 k).x (good16 k).1 hd) p ≤ (corner16 i j k a e p:ℝ) := by
    intro p
    let ix := nodeAt16 i (p.val.testBit 0)
    let jx := nodeAt16 j (p.val.testBit 1)
    let kx := nodeAt16 k (p.val.testBit 2)
    have endpoint (v : Fin 16) (vbit : Bool) : (if vbit then ((bin 4 v).x.hi:ℝ) else ((bin 4 v).x.lo:ℝ)) =
        (FaceBinning.qk 4 (nodeAt16 v vbit):ℝ) := by cases vbit <;> rfl
    change 2^24*rotatedVal a (2*e.val+1)
      (if p.val.testBit 0 then ((bin 4 i).x.hi:ℝ) else ((bin 4 i).x.lo:ℝ))
      (if p.val.testBit 1 then ((bin 4 j).x.hi:ℝ) else ((bin 4 j).x.lo:ℝ))
      (if p.val.testBit 2 then ((bin 4 k).x.hi:ℝ) else ((bin 4 k).x.lo:ℝ)) ≤ (node16 ix jx kx a e:ℝ)
    rw [endpoint,endpoint,endpoint]
    exact fromNode16 ix jx kx (vert ix jx kx) a e
  exact words_bound a (2*e.val+1) (good16 i) (good16 j) (good16 k) hs ht hd _ _
    (fastCheck_sound _ _ _ _ _ _ _ _ (cut hx a e)) vertex
#print axioms physical16_from
end
end T20.Dihedral
