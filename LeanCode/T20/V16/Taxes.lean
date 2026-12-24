import T20.V16.Aggregate
import T20.HullDegreeBudget
import T20.GeometryOuterCrossModel
namespace T20.V16
open T20.Inner Finset CaseGeometry
noncomputable section

def neighbors (Y : Config) (F : Faceted Y) (i : I) := F.atlas.nbr i
theorem neighbor {Y : Config} {F : Faceted Y} {i j : I} :
    j ∈ neighbors Y F i ↔ flag Y F i j=true := Hull20.Atlas.mem_nbr
def degree (Y : Config) (F : Faceted Y) (i : I) := (neighbors Y F i).card
structure Degrees (Y : Config) (F : Faceted Y) : Prop where
  lower : ∀ i, 4≤degree Y F i
  upper : ∀ i, degree Y F i≤7
  total : (∑ i,degree Y F i)=108
  both : ∀ i j, j∈neighbors Y F i → (neighbors Y F i ∩ neighbors Y F j).card=2

theorem degrees {Y : Config} (F : Faceted Y) (ha : admissible Y) (hs : stationary Y) (hu : lowEnergy Y)
    (upper : ∀ i, (F.atlas.nbr i).card ≤ 7) : Degrees Y F := by
  refine ⟨(F.physical_faces ha hs hu).2,upper,(F.physical_sphere ha hs hu).2.2.2,?_⟩
  intro i j h
  have e := neighbor.mp h
  have ne : i≠j := ((F.edge i j).mp e).1
  have eq : neighbors Y F i ∩ neighbors Y F j=univ.filter (triangle F.mask i j) := by
    ext k
    simp only [mem_inter,neighbor,flag,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨ne,((F.edge j k).mp b).1,((F.edge i k).mp a).1.symm,e,b,(F.mask_sym ..).trans a⟩
    · intro t
      exact ⟨(F.mask_sym ..).trans t.2.2.2.2.2,t.2.2.2.2.1⟩
  rw [eq]
  exact F.two_incident ha (by norm_num : (0:ℝ)≤0.798) (Faceted.cap798 ha hs hu)
    (F.all_faces ha hs hu) _ _ e

def contact (Y : Config) (F : Faceted Y) (i j : I) : ℝ := bit (tag Y F i j)
def shared (Y : Config) (F : Faceted Y) (i j : I) : ℝ := (neighbors Y F i ∩ neighbors Y F j).card

theorem contact_as (Y : Config) (F : Faceted Y) (i j : I) :
    contact Y F i j = if j ∈ neighbors Y F i then 1 else 0 :=
  by
    simp only [neighbor]
    unfold contact bit tag
    cases flag Y F i j <;> simp

theorem contact_swap (Y : Config) (F : Faceted Y) (i j : I) : contact Y F i j = contact Y F j i :=
  congrArg bit (tag_swap _ _ _ _)

theorem contact_zero (Y : Config) (F : Faceted Y) (i : I) : contact Y F i i = 0 := by
  simp [contact,bit,tag,flag_diag]

theorem contact_pos (Y : Config) (F : Faceted Y) (i j : I) : 0 ≤ contact Y F i j :=
  Nat.cast_nonneg _

theorem contact_sum (Y : Config) (F : Faceted Y) (i : I) : ∑ j, contact Y F i j = (degree Y F i : ℝ) := by
  simp [contact_as,degree]

theorem contact_col (Y : Config) (F : Faceted Y) (k : I) : ∑ i, contact Y F i k = (degree Y F k : ℝ) :=
  (sum_congr rfl (fun _ _ => contact_swap _ _ _ _)).trans (contact_sum Y F k)

theorem shared_sum (Y : Config) (F : Faceted Y) (i j : I) :
    ∑ k, contact Y F i k * contact Y F j k = shared Y F i j :=
  have e (k : I) : contact Y F i k * contact Y F j k =
      if k ∈ neighbors Y F i ∩ neighbors Y F j then (1:ℝ) else 0 := by
    simp only [contact_as,mem_inter,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,ite_and]
    split_ifs <;> simp_all
  by
    simp only [e,shared,sum_boole]
    exact congrArg (fun t : Finset I => (t.card : ℝ)) (by ext x; simp)

theorem shared_swap (Y : Config) (F : Faceted Y) (i j : I) : shared Y F i j = shared Y F j i := by
  rw [shared,shared,inter_comm]

theorem shared_self (Y : Config) (F : Faceted Y) (i : I) : shared Y F i i = degree Y F i := by
  simp [shared,degree]

def thirds (i j : I) := univ.filter (fun k : I => i ≠ k ∧ j ≠ k)

variable {i j : I}

theorem third_sum (s : Triple) (i j : I) :
    shareSum s i j = ∑ k ∈ thirds i j, s i j k := (sum_filter _ _).symm

theorem third_count (h : i ≠ j) : (thirds i j).card = 18 :=
  have he : thirds i j = (univ.erase i).erase j := by
    ext k
    simp [thirds,ne_comm,and_comm]
  by simp [he,Ne.symm h,I]

theorem third_linear (Y : Config) (F : Faceted Y) (h : i ≠ j) :
    ∑ k ∈ thirds i j, (contact Y F i k+contact Y F j k) =
      degree Y F i + (degree Y F j : ℝ) - 2*contact Y F i j :=
  have he (k : I) :
      (if i ≠ k ∧ j ≠ k then contact Y F i k+contact Y F j k else 0) =
        contact Y F i k + contact Y F j k - (if i = k then contact Y F i j else 0) -
        (if j = k then contact Y F i j else 0) :=
    if hi : i = k then by simp [← hi,Ne.symm h,contact_zero,contact_swap Y F j i]
    else if hj : j = k then by simp [← hj,h,contact_zero] else by simp [hi,hj]
  by
    simp only [thirds,sum_filter,he]
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true,contact_sum]
    ring

theorem third_product (Y : Config) (F : Faceted Y) (i j : I) :
    ∑ k ∈ thirds i j, contact Y F i k * contact Y F j k = shared Y F i j :=
  have he (k : I) :
      (if i ≠ k ∧ j ≠ k then contact Y F i k * contact Y F j k else 0) =
        contact Y F i k * contact Y F j k :=
    if hi : i = k then by simp [←hi,contact_zero]
    else if hj : j = k then by simp [←hj,contact_zero] else by simp [hi,hj]
  by simp only [thirds,sum_filter,he,shared_sum]

namespace Data
variable (D : Data) (Y : Config) (F : Faceted Y)

def charge (i j k : I) := D.tax (tag Y F i j) (tag Y F i k) (tag Y F j k)

theorem charge_sum (h : i ≠ j) :
    shareSum (D.charge Y F) i j =
      ((degree Y F i : ℝ) + degree Y F j - 8) * D.lo (tag Y F i j) +
      (14 - (degree Y F i : ℝ) - degree Y F j) * D.hi (tag Y F i j) +
      (2-shared Y F i j)*contact Y F i j*(D.common (tag Y F i j) - D.spokePrice (tag Y F i j)) := by
  rw [third_sum]
  simp only [charge,tax,show ∀ u v, bit (tag Y F u v) = contact Y F u v from fun _ _ => rfl,
    sum_add_distrib,sum_sub_distrib, ← sum_mul,sum_const,nsmul_eq_mul,third_count h,
    Nat.cast_ofNat,third_product]
  exact
    have eq := (sum_add_distrib (s := thirds i j) (f := contact Y F i) (g := contact Y F j)).symm.trans
      (third_linear Y F h)
    by linarith only [congrArg (fun u => u * D.lo (tag Y F i j)) eq,
      congrArg (fun u => u * D.hi (tag Y F i j)) eq]

theorem charge_nonneg (hd : Degrees Y F) (h : i ≠ j) :
    0 ≤ shareSum (D.charge Y F) i j :=
  have hl : 8 ≤ (degree Y F i : ℝ) + degree Y F j :=
    by exact_mod_cast (show 8 ≤ degree Y F i + degree Y F j from Nat.add_le_add (hd.lower i) (hd.lower j))
  have hu : (degree Y F i : ℝ) + degree Y F j ≤ 14 :=
    by exact_mod_cast (show degree Y F i + degree Y F j ≤ 14 from Nat.add_le_add (hd.upper i) (hd.upper j))
  have hcommon : (2-shared Y F i j) * contact Y F i j = 0 := by
    by_cases e : j∈neighbors Y F i
    · simp [shared,hd.both i j e]
    · simp [contact_as,e]
  by
    rw [D.charge_sum Y F h,hcommon,zero_mul,add_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sos_nonneg D.lowF _))
      (mul_nonneg (by linarith only [hu]) (sos_nonneg D.highF _))

theorem tax_nonneg (hd : Degrees Y F) :
    0 ≤ triples (shares (D.charge Y F)) :=
  have h : pairs (fun _ _ => 0) ≤ pairs (shareSum (D.charge Y F)) :=
    Inner.pairs_mono fun _ _ e => D.charge_nonneg Y F hd e.ne
  by simpa only [show pairs (fun _ _ => 0) = 0 by simp [pairs],share_identity] using h

#print axioms tax_nonneg
end Data
end
end T20.V16
