import T20.Gap.Slack

/-! Summing the ordinary slack over all 1,140 triples. The two bordered
anchor rows are retained in full until the normal has been oriented. -/
noncomputable section
namespace T20.Gap
open Rank T20.Inner T20.Separation Finset CAP.ThreePoint
open scoped RealInnerProductSpace

def roots (w : Witness) (Y : Config) : Triple :=
  fun i j k => if i = j ∨ i = k then 0 else root w (gram Y i j) (gram Y i k) (gram Y j k)

def terms (w : Witness) (Y : Config) : Triple :=
  roots w Y + mixedForce Y (fun i j => multiplier w (gram Y i j))

def localSlack (w : Witness) (Y : Config) : Triple :=
  fun i j k => slack w (gram Y i j) (gram Y i k) (gram Y j k)

variable {Y : Config} {i j k : I}

theorem diag (hy : admissible Y) (i : I) : gram Y i i=1 := by simp [gram,hy.2]

theorem f_eq (hy : admissible Y) (i j : I) :
    f (gram Y i j) = ‖Y i - Y j‖⁻¹ :=
  have he : 2-2*gram Y i j = ‖Y i - Y j‖^2 := by
    rw [norm_sub_sq_real, hy.2,hy.2,Separation.gram]; ring
  by rw [f,he,Real.sqrt_sq (norm_nonneg _)]

theorem terms_eq (hy : admissible Y) (w : Witness) (hij : i ≠ j) (hik : i ≠ k) :
    terms w Y i j k = term w (gram Y i j) (gram Y i k) (gram Y j k) := by
  simp only [terms, Pi.add_apply, roots, if_neg (not_or.mpr ⟨hij,hik⟩),
    mixed_eq Y _ hij, term, f_eq hy]

theorem zero_left (w : Witness) (Y : Config) (i j : I) : terms w Y i i j = 0 := by
  simp [terms,roots,mixedForce]

theorem zero_right (w : Witness) (Y : Config) (i j : I) : terms w Y i j i = 0 := by
  simp [terms, roots, self_force]

theorem exchange (Y : Config) (i j : I) : gram Y j i = gram Y i j :=
  real_inner_comm _ _

theorem radial_eq (hy : admissible Y) (w : Witness) (ij : i < j) :
    pair w (gram Y i j) + rootPair (terms w Y) i j + 2*zonal w (gram Y i j) =
      ‖Y i-Y j‖⁻¹ := by
  simp only [rootPair, zero_left, zero_right, terms_eq hy _ ij.ne ij.ne,
    terms_eq hy _ ij.ne.symm ij.ne.symm, exchange Y i j,
    show ∀ a, gram Y a a = 1 from diag hy, pair, f_eq hy]
  ring

theorem cross_eq (hy : admissible Y) (w : Witness) (ij : i < j) (jk : j < k) :
    localSlack w Y i j k + (bound w + τ w + 20 * mass w / 1140) +
      rootMixed (terms w Y) i j k =
    shares (fun a b _ => pair w (gram Y a b) / 18) i j k :=
  have ik := ij.trans jk
  by
    simp only [localSlack, slack, rootMixed, shares,
      terms_eq hy _ ij.ne ik.ne, terms_eq hy _ ik.ne ij.ne,
      terms_eq hy _ ij.ne.symm jk.ne, terms_eq hy _ jk.ne ij.ne.symm,
      terms_eq hy _ ik.ne.symm jk.ne.symm, terms_eq hy _ jk.ne.symm ik.ne.symm,
      exchange Y i j, exchange Y i k, exchange Y j k, sub_add_cancel]

theorem weighted_pos (hy : admissible Y) (w : Witness) :
    0 ≤ ∑ i, ∑ j, zonal w (gram Y i j) := by
  unfold zonal
  rw [Packed.rotate_sum]
  apply sum_nonneg
  intro k _
  let m : Fin 18 := ⟨k.val,by omega⟩
  have t := Zonal.leg_psd m hy (fun _ => 1)
  simp only [one_mul] at t
  simpa only [mul_sum] using mul_nonneg (weight_nonneg w k) t

theorem weighted_bound (hy : admissible Y) (w : Witness) :
    0 ≤ 20 * mass w + pairs (fun i j => 2 * zonal w (gram Y i j)) :=
  have hp (a : I) : zonal w (gram Y a a) = mass w := by
    simp only [zonal,mass,show gram Y a a = 1 from diag hy _,Zonal.leg_one,mul_one]
  have hz := (weighted_pos hy w).trans_eq
    (Crossing.cross_split_sum (fun i j => zonal w (gram Y i j)) fun i j => congrArg _ (exchange Y i j).symm)
  by simpa only [V16.pairs_scale,hp,sum_const,card_univ,I,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat] using! hz

theorem spread (r : Products) {i j : I} (ij : i ≠ j) :
    shareSum (fun a b _ => r a b / 18) i j = r i j :=
  by unfold shareSum; rw [Valence.Data.fifteen ij];ring

theorem ledger (ha : admissible Y) (hs : stationary Y) (w : Witness) :
    1140 * (bound w + τ w) + triples (localSlack w Y) + sum3 (roots w Y) ≤ energy Y :=
  let T := terms w Y
  have ht : sum3 T = sum3 (roots w Y) :=
    have he : sum3 T = sum3 (roots w Y) + sum3 (mixedForce Y
        (fun i j => multiplier w (gram Y i j))) := by
      simp only [T, terms, sum3, Pi.add_apply, sum_add_distrib]
    he.trans (by rw [force_zero hs, add_zero])
  have hc : rootConst T = 0 := sum_eq_zero fun i _ => zero_left w Y i i
  have h0 : 0 ≤ -sum3 (roots w Y) + pairs (rootPair T) + triples (rootMixed T) :=
    by linarith only [root_identity T,hc,ht]
  let R := fun i j => pair w (gram Y i j)
  let Z := fun i j => 2 * zonal w (gram Y i j)
  let e := bound w + τ w + 20 * mass w / 1140
  have h := T20.Inner.account (Y := Y) (fun a b _ => R a b / 18)
    (rootMixed T) (fun i j k => localSlack w Y i j k + e) (fun _ _ _ => 0)
    (rootPair T) Z (fun _ _ => 0) (fun _ _ => 0) _ _ h0 (weighted_bound ha w)
    (fun _ _ ij => by rw [spread R ij.ne,add_zero,add_zero]; exact (radial_eq ha w ij).le)
    (fun _ _ _ ij jk => (cross_eq ha w ij jk).trans_le (by simp [R]))
  by
    rw [triples_add (localSlack w Y) (fun _ _ _ => e), V16.triples_const,
      show pairs (fun _ _ => (0:ℝ)) = 0 by simp [pairs], V16.triples_const] at h
    dsimp only [e] at h
    linarith only [h]

#print axioms ledger
end T20.Gap
