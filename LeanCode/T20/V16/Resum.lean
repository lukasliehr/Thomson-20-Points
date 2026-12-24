import T20.V16.Wedges
namespace T20.V16
open T20.Inner Finset CaseGeometry
noncomputable section

variable {Y : Config} {F : Faceted Y}

theorem pairs_edges (hd : Degrees Y F) : pairs (contact Y F) = 54 := by
  have e := Crossing.cross_split_sum (contact Y F) (contact_swap Y F)
  have t : ∑ i,(degree Y F i:ℝ) = 108 := by exact_mod_cast hd.total
  simp only [contact_sum,contact_zero,sum_const_zero] at e
  linarith only [e,t]

def lift3 (Y : Config) (F : Faceted Y) (f : Side → Side → Side → ℝ) (i j k : I) :=
  f (tag Y F i j) (tag Y F i k) (tag Y F j k)

theorem pairs_scale (r : ℝ) (f : Products) :
    pairs (fun i j => r*f i j)=r*pairs f := by
  simp only [pairs,mul_sum,mul_ite,mul_zero]

theorem triples_scale (r : ℝ) (f : Triple) :
    triples (fun i j k => r*f i j k)=r*triples f := by
  simp only [triples,mul_sum,mul_ite,mul_zero]

theorem triples_const (r : ℝ) : triples (fun _ _ _ => r)=1140*r := by
  have h : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℕ) else 0)=1140 := by decide +kernel
  have c : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℝ) else 0)=1140 := by exact_mod_cast h
  rw [←c]
  simp only [triples,sum_mul,ite_mul,one_mul,zero_mul]

theorem edge_total (hd : Degrees Y F) : triples (lift3 Y F edgeSum)=18*54 := by
  let s := fun i j (_:I) => contact Y F i j
  change triples (shares s)=_
  rw [← share_identity]
  have eq : pairs (shareSum s) = pairs (fun i j => 18*contact Y F i j) := by
    unfold pairs
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rename_i h; exact Valence.Data.fifteen h.ne _
    · rfl
  rw [eq,pairs_scale,pairs_edges hd]

theorem wedge_total (hd : Degrees Y F) : triples (lift3 Y F wedgeSum) = (wedgeCount F : ℝ) :=
  let s := fun i j k => contact Y F i k * contact Y F j k
  have hs : shareSum s = shared Y F :=
    funext fun i => funext fun j => (third_sum s i j).trans (third_product Y F i j)
  have ht : lift3 Y F wedgeSum = shares s :=
    funext fun i => funext fun j => funext fun k => by
      simp only [lift3,wedgeSum,shares,s,
        show ∀ u v, bit (tag Y F u v) = contact Y F u v from fun _ _ => rfl,
        contact_swap Y F k j,contact_swap Y F k i,contact_swap Y F j i]
      ring
  (congrArg triples ht).trans ((share_identity s).symm.trans
    ((congrArg pairs hs).trans (pairs_shared hd)))

theorem tri_total (hd : Degrees Y F) : triples (lift3 Y F triSum) = 36 := by
  let s : Triple := fun i j k => contact Y F i j*(contact Y F i k*contact Y F j k)
  have same : shares s = fun i j k => 3*lift3 Y F triSum i j k := by
    funext i j k
    simp only [lift3,triSum,shares,s,
      show ∀ u v,bit (tag Y F u v)=contact Y F u v from fun _ _ => rfl,
      contact_swap Y F k j,contact_swap Y F k i,contact_swap Y F j i]
    ring
  have e (i j : I) : shareSum s i j = 2*contact Y F i j := by
    rw [third_sum]
    simp only [s,← Finset.mul_sum,third_product]
    by_cases h : j∈neighbors Y F i
    · simp [shared,hd.both i j h,mul_comm]
    · simp [contact_as,h]
  have z := share_identity s
  rw [same,triples_scale,show shareSum s=fun i j=>2*contact Y F i j from funext fun i=>funext fun j=>e i j,
      pairs_scale,pairs_edges hd] at z
  linarith only [z]

theorem affine_total (hd : Degrees Y F) : triples (lift3 Y F dataH.affine) =
    GeometryC12Weights.linearEdge*54 + GeometryC12Weights.linearWedge*(wedgeCount F:ℝ) +
      GeometryC12Weights.offset := by
  have eq : lift3 Y F dataH.affine = fun i j k =>
      (dataH.a/18/2^49)*lift3 Y F edgeSum i j k+(dataH.b/2^49)*lift3 Y F triSum i j k +
      (dataH.g/2^49)*lift3 Y F wedgeSum i j k+dataH.d/1140/2^49 := by
    funext i j k; unfold lift3 Data.affine; ring
  rw [eq,triples_add,triples_add,triples_add,triples_scale,triples_scale,triples_scale,
    triples_const,edge_total hd,tri_total hd,wedge_total hd]
  rw [show dataH.a=246190084239425 by rfl,show dataH.b= -329213909612974 by rfl,
    show dataH.g= -2861204983258 by rfl,show dataH.d= -755874606879964 by rfl]
  unfold GeometryC12Weights.linearEdge GeometryC12Weights.linearWedge GeometryC12Weights.offset
  ring
#print axioms affine_total
end
end T20.V16
