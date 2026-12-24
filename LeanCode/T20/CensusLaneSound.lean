import T20.CensusLaneStage
namespace T20.PackedCensus.Lanes
open CAP T20.Hull20 T20.CensusAssociation
noncomputable section
set_option maxHeartbeats 45000
set_option exponentiation.threshold 4000

theorem shift_bound {x a d : Nat} (h : x<2^a) (b : a+d≤1024) : x<<<d<2^1024 := by
  rw [Nat.shiftLeft_eq]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)).trans_le
    ((Nat.pow_add 2 a d).symm.le.trans (Nat.pow_le_pow_right (by decide) b))

theorem toggle_bound {g m d : Nat} (hg : g<2^1024) (hm : m<2^480) (hd : d≤384) :
    Net.toggle g m d < 2^1024 := by
  simp only [Net.toggle,force_apply]
  have lo : (g ^^^ (g>>>d)) &&& m < 2^480 := Nat.and_le_right.trans_lt hm
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hg (lo.trans_le (by decide))) (shift_bound lo (by omega))

theorem column_bound {m : Nat} (h : m<2^20) : m*mask24 < 2^480 :=
  (show m*mask24<2^20*2^460 from Nat.mul_lt_mul_of_lt_of_le h (by decide) (by decide)).trans_le (by decide)

theorem row_bound (m : Nat) : PackedCensus.spread m*1048575<2^480 :=
  (show PackedCensus.spread m*1048575<2^460*2^20 from Nat.mul_lt_mul_of_lt_of_le
    (show PackedCensus.spread m < 2^460 from Nat.and_le_right.trans_lt (by decide)) (by decide) (by decide)).trans_le (by decide)

theorem stage_eq {n s d : Nat} {f c : Nat → Nat} (hf : Fits n f) (hc : Fits n c) (hs : s≤8) (hd : Dists d) :
    stage (units n) (pack n f) (pack n c) d s = pack n (fun i => scalarStage (f i) (deposited d (c i >>> (10*s))) d) := by
  let m (i) := deposited d (c i >>> (10*s))
  have m20 (i) : m i < 2^20 := (deposited_eq d _ hd).2
  have distance : d≤16 := by rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have cB (i) : m i*mask24 < 2^480 := column_bound (m20 i)
  have fitMul (i) : m i*CAP.ones 23 20 < 2^1024 :=
    (show m i * CAP.ones 23 20 < 2^20*2^450 from Nat.mul_lt_mul_of_lt_of_le (m20 i) (by decide) (by decide)).trans_le (by decide)
  have spreadEq : (pack n m * CAP.ones 23 20) &&& (units n*mask24) = pack n (fun i => PackedCensus.spread (m i)) := by
    rw [pmul,uniform,CAP.packSum_and _ _ _ _ (fun i _ => fitMul i) (fun _ _ => by decide)]
    rfl
  simp only [stage,force_apply,pselect hc hs]
  change Net.toggle (Net.toggle (pack n f) (pack n m*mask24) d)
      (((pack n m * CAP.ones 23 20) &&& (units n*mask24))*1048575) (24*d) = _
  rw [spreadEq,pmul,pmul,ptoggle (by omega : d≤1024) hf (fun i _ => (cB i).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 480≤1024-d)))]
  exact ptoggle (by omega) (fun i hi => toggle_bound (hf i hi) (cB i) (by omega))
    (fun i _ => (row_bound (m i)).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 480≤1024-24*d)))

theorem scalar_iso (g m d : Nat) (ok : Net.validMask d m=true) :
    Same (laneGraph 24 (scalarStage g m d)) (laneGraph 24 g) :=
  Net.toggle_pair g d m _ _ (Net.valid_wires d m ok)

def represents (n : Nat) (w : Nat) (graphs : Nat → Nat) : Prop :=
    ∃ f, Fits n f ∧ pack n f = w ∧ ∀ i<n, Same (laneGraph 24 (f i)) (laneGraph 24 (graphs i))

theorem step {n g d s : Nat} {graphs c : Nat → Nat} (h : represents n g graphs) (hc : Fits n c)
    (hd : Dists d) (hs : s≤8) : represents n (stage (units n) g (pack n c) d s) graphs := by
  obtain ⟨f,hf,rfl,iso⟩ := h
  refine ⟨_,?_,(stage_eq hf hc hs hd).symm,fun i hi => Net.same_trans (scalar_iso _ _ _ (admissible _ _ hd)) (iso i hi)⟩
  intro j hj
  exact scalar_bound (by rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide) (hf j hj) (deposited_eq d _ hd).2

def layers (p c : Nat) := [
  (fun g => stage p g c 1 0), (fun g => stage p g c 2 1), (fun g => stage p g c 4 2),
  (fun g => stage p g c 8 3), (fun g => stage p g c 16 4), (fun g => stage p g c 8 5),
  (fun g => stage p g c 4 6), (fun g => stage p g c 2 7), (fun g => stage p g c 1 8)]
def run (n g c : Nat) := frcN (units n) fun p => Net.sequence (layers p c) g
theorem preserveSeq (P : Nat → Prop) (fs : List (Nat → Nat))
    (h : ∀ f ∈ fs, ∀ g, P g → P (f g)) (g : Nat) (hg : P g) : P (Net.sequence fs g) := by
  induction fs generalizing g with
  | nil => exact hg
  | cons f fs ih =>
    rw [Net.sequence,force_apply]
    exact ih (fun k hk => h k (List.mem_cons_of_mem f hk)) _ (h f List.mem_cons_self g hg)

theorem route_rep {n : Nat} {f c : Nat → Nat} (hf : Fits n f) (hc : Fits n c) :
    represents n (run n (pack n f) (pack n c)) f := by
  unfold run; rw [force_apply]
  have inst (d s : Nat) (hd : Dists d) (hs : s≤8) (g : Nat) (h : represents n g f) :
      represents n (stage (units n) g (pack n c) d s) f := step h hc hd hs
  apply preserveSeq (fun x => represents n x f)
  · simp only [layers,List.forall_mem_cons]
    exact ⟨inst 1 0 (by simp [Dists]) (by decide),inst 2 1 (by simp [Dists]) (by decide),
      inst 4 2 (by simp [Dists]) (by decide),inst 8 3 (by simp [Dists]) (by decide),
      inst 16 4 (by simp [Dists]) (by decide),inst 8 5 (by simp [Dists]) (by decide),
      inst 4 6 (by simp [Dists]) (by decide),inst 2 7 (by simp [Dists]) (by decide),
      inst 1 8 (by simp [Dists]) (by decide),fun _ bad => nomatch bad⟩
  · exact ⟨f,hf,rfl,fun _ _ => ⟨Equiv.refl _,fun _ _ => rfl⟩⟩

theorem route_sound {n : Nat} {f t c : Nat → Nat} (hf : Fits n f) (ht : Fits n t) (hc : Fits n c)
    (check : run n (pack n f) (pack n c)=pack n t) (i : Nat) (hi : i<n) :
    Same (laneGraph 24 (t i)) (laneGraph 24 (f i)) := by
  obtain ⟨out,b,e,iso⟩ := route_rep hf hc
  have eq := CAP.packSum_injective 1024 n out t b ht (e.trans check) i hi
  rw [←eq]
  exact iso i hi
#print axioms route_sound
end
end T20.PackedCensus.Lanes
