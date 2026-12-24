import T20.Contact.Estimates
import T20.GeometryAllDegrees
namespace T20.Counts
open T20.Inner Finset
noncomputable section
def neighbors (Y : Config) (i : I) := DegreeEvents.neighbors Y i 0.425
def degree (Y : Config) (i : I) := (neighbors Y i).card
structure Degrees (Y : Config) : Prop where
  lower : ∀ i,4≤degree Y i
  upper : ∀ i,degree Y i≤7

theorem degrees_of_energy {Y : Config} (ha : admissible Y) (hs : stationary Y) (hc : Cap Y)
    (hu : energy Y≤150.881568334) : Degrees Y := by
  constructor
  · intro i
    by_contra! h
    have e := Valence.low_energy ha hs hc i (show degree Y i≤3 by omega)
    linarith only [hu,e]
  · intro i
    by_contra! h
    have sub : degree Y i≤(DegreeEvents.neighbors Y i 0.415).card :=
      card_le_card (DegreeEvents.neighbors_antitone Y i (by norm_num : (0.415:ℝ)≤0.425))
    have e := Valence.high_energy ha hs hc i (by omega)
    linarith only [hu,e]
#print axioms degrees_of_energy

def CommonLimit (Y : Config) := ∀ i j, j∈neighbors Y i → (neighbors Y i ∩ neighbors Y j).card≤2
def contact (Y : Config) (i j : I) : ℝ := bit (tag Y i j)
def shared (Y : Config) (i j : I) : ℝ := (neighbors Y i ∩ neighbors Y j).card

theorem contact_as (Y : Config) (i j : I) :
    contact Y i j = if j ∈ neighbors Y i then 1 else 0 :=
  if h : j ∈ neighbors Y i then by unfold neighbors at h; simp [contact,bit,tag,flag,neighbors,h]
  else by unfold neighbors at h; simp [contact,bit,tag,flag,neighbors,h]

theorem contact_swap (Y : Config) (i j : I) : contact Y i j = contact Y j i :=
  congrArg bit (tag_swap _ _ _)

theorem contact_zero (Y : Config) (i : I) : contact Y i i = 0 := by
  simp [contact,bit,tag,flag_diag]

theorem contact_pos (Y : Config) (i j : I) : 0 ≤ contact Y i j :=
  Nat.cast_nonneg _

theorem contact_sum (Y : Config) (i : I) : ∑ j, contact Y i j = (degree Y i : ℝ) := by
  simp [contact_as,degree]

theorem contact_col (Y : Config) (k : I) : ∑ i, contact Y i k = (degree Y k : ℝ) :=
  (sum_congr rfl (fun _ _ => contact_swap _ _ _)).trans (contact_sum Y k)

theorem shared_sum (Y : Config) (i j : I) :
    ∑ k, contact Y i k * contact Y j k = shared Y i j :=
  have e (k : I) : contact Y i k * contact Y j k =
      if k ∈ neighbors Y i ∩ neighbors Y j then (1:ℝ) else 0 := by
    simp only [contact_as,mem_inter,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,ite_and]
    split_ifs <;> simp_all
  by
    simp only [e,shared,sum_boole]
    exact congrArg (fun t : Finset I => (t.card : ℝ)) (by ext x; simp)

theorem shared_swap (Y : Config) (i j : I) : shared Y i j = shared Y j i := by
  rw [shared,shared,inter_comm]

theorem shared_self (Y : Config) (i : I) : shared Y i i = degree Y i := by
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

theorem third_linear (Y : Config) (h : i ≠ j) :
    ∑ k ∈ thirds i j, (contact Y i k+contact Y j k) =
      degree Y i + (degree Y j : ℝ) - 2*contact Y i j :=
  have he (k : I) :
      (if i ≠ k ∧ j ≠ k then contact Y i k+contact Y j k else 0) =
        contact Y i k + contact Y j k - (if i = k then contact Y i j else 0) -
        (if j = k then contact Y i j else 0) :=
    if hi : i = k then by simp [← hi,Ne.symm h,contact_zero,contact_swap Y j i]
    else if hj : j = k then by simp [← hj,h,contact_zero] else by simp [hi,hj]
  by
    simp only [thirds,sum_filter,he]
    simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true,contact_sum]
    ring

theorem third_product (Y : Config) (i j : I) :
    ∑ k ∈ thirds i j, contact Y i k * contact Y j k = shared Y i j :=
  have he (k : I) :
      (if i ≠ k ∧ j ≠ k then contact Y i k * contact Y j k else 0) =
        contact Y i k * contact Y j k :=
    if hi : i = k then by simp [←hi,contact_zero]
    else if hj : j = k then by simp [←hj,contact_zero] else by simp [hi,hj]
  by simp only [thirds,sum_filter,he,shared_sum]

namespace Data
variable (D : Data) (Y : Config)

def charge (i j k : I) := D.tax (tag Y i j) (tag Y i k) (tag Y j k)

theorem charge_sum (h : i ≠ j) :
    shareSum (D.charge Y) i j =
      ((degree Y i : ℝ) + degree Y j - 8) * D.lo (tag Y i j) +
      (14 - (degree Y i : ℝ) - degree Y j) * D.hi (tag Y i j) +
      (2-shared Y i j)*contact Y i j*D.common (tag Y i j) := by
  rw [third_sum]
  simp only [charge,tax,show ∀ u v, bit (tag Y u v) = contact Y u v from fun _ _ => rfl,
    sum_add_distrib,sum_sub_distrib, ← sum_mul,sum_const,nsmul_eq_mul,third_count h,
    Nat.cast_ofNat,third_product]
  exact
    have eq := (sum_add_distrib (s := thirds i j) (f := contact Y i) (g := contact Y j)).symm.trans
      (third_linear Y h)
    by linarith only [congrArg (fun u => u * D.lo (tag Y i j)) eq,
      congrArg (fun u => u * D.hi (tag Y i j)) eq]

theorem charge_nonneg (hd : Degrees Y) (hc : CommonLimit Y) (h : i ≠ j) :
    0 ≤ shareSum (D.charge Y) i j :=
  have hl : 8 ≤ (degree Y i : ℝ) + degree Y j :=
    by exact_mod_cast (show 8 ≤ degree Y i + degree Y j from Nat.add_le_add (hd.lower i) (hd.lower j))
  have hu : (degree Y i : ℝ) + degree Y j ≤ 14 :=
    by exact_mod_cast (show degree Y i + degree Y j ≤ 14 from Nat.add_le_add (hd.upper i) (hd.upper j))
  have hcommon : 0 ≤ (2-shared Y i j) * contact Y i j :=
    if he : j ∈ neighbors Y i then
      have hs : shared Y i j ≤ 2 :=
        show ((neighbors Y i ∩ neighbors Y j).card : ℝ) ≤ 2 by exact_mod_cast hc i j he
      mul_nonneg (sub_nonneg.mpr hs) (contact_pos _ _ _)
    else by simp [contact_as,he]
  (add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hl) (sos_nonneg D.lowF _))
    (mul_nonneg (show 0 ≤ 14 - (degree Y i : ℝ) - degree Y j by linarith only [hu])
      (sos_nonneg D.highF _))) (mul_nonneg hcommon (sos_nonneg D.commonF _))).trans_eq
    (D.charge_sum Y h).symm

theorem tax_nonneg (hd : Degrees Y) (hc : CommonLimit Y) :
    0 ≤ triples (shares (D.charge Y)) :=
  have h : pairs (fun _ _ => 0) ≤ pairs (shareSum (D.charge Y)) :=
    Inner.pairs_mono fun _ _ e => D.charge_nonneg Y hd hc e.ne
  by simpa only [show pairs (fun _ _ => 0) = 0 by simp [pairs],share_identity] using h

end Data
end
end T20.Counts
