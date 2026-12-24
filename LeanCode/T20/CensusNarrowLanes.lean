import T20.CensusLaneToggle512
import T20.CensusLaneStage
import T20.CensusLaneSound
namespace T20.PackedCensus.Lanes512
open CAP T20.Hull20 T20.CensusAssociation
open T20.PackedCensus.Lanes (Dists maskFor deposited deposited_eq bounded_code admissible scalarStage scalar_iso)
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000

theorem finite_rows (d : Nat) (hd : Dists d) : ∀ c : Fin 1024,
    PackedCensus.spread (deposited d c.val)*1048575 < 2^(512-24*d) := by
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem certified_rows (d c : Nat) (hd : Dists d) :
    PackedCensus.spread (deposited d c)*1048575 < 2^(512-24*d) := by
  have t := finite_rows d hd ⟨c &&& maskFor d,bounded_code d c⟩
  simpa only [deposited,Nat.and_assoc,Nat.and_self] using t

theorem shift_bound {x a d : Nat} (h : x<2^a) (b : a+d≤512) : x<<<d<2^512 := by
  rw [Nat.shiftLeft_eq]
  exact (Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)).trans_le
    ((Nat.pow_add 2 a d).symm.le.trans (Nat.pow_le_pow_right (by decide) b))

theorem toggle_bound {g m d : Nat} (hg : g<2^512) (hm : m<2^(512-d)) (hd : d≤512) :
    Net.toggle g m d < 2^512 := by
  simp only [Net.toggle,force_apply]
  have lo : (g ^^^ (g>>>d)) &&& m < 2^(512-d) := Nat.and_le_right.trans_lt hm
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hg (lo.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))))
    (shift_bound lo (by omega))

theorem scalar_bound {g c d : Nat} (hg : g<2^512) (hd : Dists d) : scalarStage g (deposited d c) d < 2^512 := by
  have lim : d≤16 := by rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have cm := (Lanes.column_bound (deposited_eq d c hd).2).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 480≤512-d))
  exact toggle_bound (toggle_bound hg cm (by omega)) (certified_rows _ _ hd) (by omega)

theorem pselect {n d s : Nat} {c : Nat → Nat} (fc : Fits n c) (sh : s≤8) :
    select (units n) (pack n c) d s = pack n (fun j => deposited d (c j >>> (10*s))) := by
  have mc : maskFor d <1024 := by unfold maskFor;split_ifs <;> decide
  have bound : maskFor d<2^(512-10*s) := mc.trans_le (show 2^10≤2^(512-10*s) from Nat.pow_le_pow_right (by decide) (by omega))
  change spreadCodes _ _ ((pack n c >>> (10*s)) &&& (units n * maskFor d)) = _
  rw [uniform,pmasked fc (fun _ _ => mc.trans_le (by decide)) (fun _ _ => bound),
      pspread (fun j _ => (bounded_code d (c j >>> (10*s))).trans_le (by decide))]
  rfl

theorem stage_eq {n s d : Nat} {f c : Nat → Nat} (hf : Fits n f) (hc : Fits n c) (hs : s≤8) (hd : Dists d) :
    stage (units n) (pack n f) (pack n c) d s = pack n (fun i => scalarStage (f i) (deposited d (c i >>> (10*s))) d) := by
  let m (i) := deposited d (c i >>> (10*s))
  have m20 (i) : m i < 2^20 := (deposited_eq d _ hd).2
  have distance : d≤16 := by rcases hd with rfl|rfl|rfl|rfl|rfl <;> decide
  have cB (i) : m i*mask24 < 2^480 := Lanes.column_bound (m20 i)
  have fitMul (i) : m i*CAP.ones 23 20 < 2^512 :=
    (show m i * CAP.ones 23 20 < 2^20*2^450 from Nat.mul_lt_mul_of_lt_of_le (m20 i) (by decide) (by decide)).trans_le (by decide)
  have spreadEq : (pack n m * CAP.ones 23 20) &&& (units n*mask24) = pack n (fun i => PackedCensus.spread (m i)) := by
    rw [pmul,uniform,CAP.packSum_and _ _ _ _ (fun i _ => fitMul i) (fun _ _ => by decide)]
    rfl
  simp only [stage,force_apply,pselect hc hs]
  change Net.toggle (Net.toggle (pack n f) (pack n m*mask24) d)
      (((pack n m * CAP.ones 23 20) &&& (units n*mask24))*1048575) (24*d) = _
  rw [spreadEq,pmul,pmul,ptoggle (by omega : d≤512) hf (fun i _ => (cB i).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : 480≤512-d)))]
  exact ptoggle (by omega) (fun i hi => toggle_bound (hf i hi) ((cB i).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 480≤512-d))) (by omega))
    (fun i _ => certified_rows _ _ hd)

def represents (n : Nat) (w : Nat) (graphs : Nat → Nat) : Prop :=
    ∃ f, Fits n f ∧ pack n f = w ∧ ∀ i<n, Same (laneGraph 24 (f i)) (laneGraph 24 (graphs i))

theorem step {n g d s : Nat} {graphs c : Nat → Nat} (h : represents n g graphs) (hc : Fits n c)
    (hd : Dists d) (hs : s≤8) : represents n (stage (units n) g (pack n c) d s) graphs := by
  obtain ⟨f,hf,rfl,iso⟩ := h
  refine ⟨_,?_,(stage_eq hf hc hs hd).symm,fun i hi => Net.same_trans (scalar_iso _ _ _ (admissible _ _ hd)) (iso i hi)⟩
  intro j hj
  exact scalar_bound (hf j hj) hd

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
  have eq := CAP.packSum_injective 512 n out t b ht (e.trans check) i hi
  rw [←eq]
  exact iso i hi
#print axioms route_sound
end
end T20.PackedCensus.Lanes512
