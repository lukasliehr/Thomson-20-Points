import T20.Contact.Cardinality
import T20.Contact.Aggregate
import T20.HullContactMatching
namespace T20.Counts
open T20.Inner Finset T20.CaseGeometry.Contact
open scoped Classical
noncomputable section

def triangleValue (Y : Config) (i j k : I) := triSum (tag Y i j) (tag Y i k) (tag Y j k)
def edgeValue (Y : Config) (i j k : I) := edgeSum (tag Y i j) (tag Y i k) (tag Y j k)

theorem edge_total (Y : Config) : triples (edgeValue Y) = 18*((graph Y).card:ℝ) := by
  let s : Triple := fun i j _ => contact Y i j
  change triples (shares s) = _
  rw [←share_identity,←pairs_edges]
  have e : pairs (shareSum s)=pairs (fun i j => 18*contact Y i j) := by
    unfold pairs
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split
    · rename_i lt
      exact Valence.Data.fifteen lt.ne _
    · rfl
  rw [e]
  simp only [pairs,mul_sum,mul_ite,mul_zero]

theorem triangle_total (Y : Config) :
    triples (triangleValue Y) = ((cliques (graph Y)).card:ℝ) := by
  have e (i j k : I) : triangleValue Y i j k = if hasTriangle Y i j k then 1 else 0 := by
    unfold triangleValue triSum bit tag hasTriangle
    cases flag Y i j <;> cases flag Y i k <;> cases flag Y j k <;> simp
  rw [←triangles_card,triangles,card_filter,Nat.cast_sum]
  simp only [triples,Fintype.sum_prod_type,e,ite_and,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem triple_const (r : ℝ) : triples (fun _ _ _ => r)=1140*r := by
  have h : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℕ) else 0)=1140 := by decide +kernel
  have c : (∑ i:I,∑ j:I,∑ k:I,if i<j ∧ j<k then (1:ℝ) else 0)=1140 := by exact_mod_cast h
  rw [←c]
  simp only [triples,sum_mul,ite_mul,one_mul,zero_mul]

theorem triple_scale (r : ℝ) (f : Triple) :
    triples (fun i j k => r*f i j k)=r*triples f := by
  simp only [triples,mul_sum,mul_ite,mul_zero]

def affineH (Y : Config) (i j k : I) := dataH.affine (tag Y i j) (tag Y i k) (tag Y j k)

theorem total_affine (Y : Config) :
    triples (affineH Y)=FaceCount.H425P.linear (graph Y).card (cliques (graph Y)).card 0 := by
  have e : affineH Y = fun i j k => ((30869266915214:ℝ)/18/2^49)*edgeValue Y i j k +
      (-15434633457607/2^49)*triangleValue Y i j k + (-1111293608947716/1140/2^49) := by
    funext i j k
    unfold affineH Data.affine edgeValue triangleValue
    rw [show dataH.a=30869266915214 by rfl,show dataH.b= -15434633457607 by rfl,
      show dataH.g=0 by rfl,show dataH.d= -1111293608947716 by rfl]
    ring
  rw [e,triples_add,triples_add,triple_scale,triple_scale,triple_const,edge_total,triangle_total]
  unfold FaceCount.H425P.linear
  ring
#print axioms total_affine
end
end T20.Counts
