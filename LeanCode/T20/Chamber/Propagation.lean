import T20.Chamber.Kernel
namespace T20.Chamber
open CaseGeometry Routing TerminalDomain FaceBinning
noncomputable section
set_option maxRecDepth 20000

def perm (r : Row) (g : Fin (groupSize r)) : Equiv.Perm Label :=
  ⟨vmap r g,imap r g,fun i => ((automorphisms r g).1 i).1,fun i => ((automorphisms r g).1 i).2⟩

def raw (Y : Config) (p : PairId) := product Y (endpoints p).1 (endpoints p).2
def index (x : ℝ) : Nat := if h : 5921/20000 ≤ x then (bin x h).val else 0
def position (r : Row) (Y : Config) (p : PairId) : ℝ :=
  if contact r p then (index (raw Y p):ℝ) else 4096*raw Y p

private theorem product_ordered (Y : Config) (x y : Label) :
    product Y (ordered x y).1 (ordered x y).2 = product Y x y := by
  by_cases h : x≤y
  · simp [ordered,min_eq_left h,max_eq_right h]
  · simp [ordered,min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h),product,real_inner_comm]

theorem position_perm (r : Row) (g : Fin (groupSize r)) (Y : Config) (p : PairId) :
    position r (Y∘perm r g) p = position r Y (image r g p) := by
  obtain ⟨labels,co,_⟩ := (automorphisms r g).2.2 p
  have hr : raw (Y∘perm r g) p = raw Y (image r g p) := by
    rw [raw,raw,labels,product_ordered]
    rfl
  simp only [position,hr,co]

def Eligible (r : Row) (Y : Config) := admissible Y ∧ stationary Y ∧ Hull (matrix r) Y ∧ lowEnergy Y
def Elt (r : Row) (n : Nat) (Y : Config) (p : PairId) :=
  (state r n (cls r p) false:ℝ) ≤ position r Y p ∧
  (if contact r p then position r Y p < (state r n (cls r p) true:ℝ)
    else position r Y p ≤ (state r n (cls r p) true:ℝ))
def InState (r : Row) (n : Nat) (Y : Config) := ∀ p, Elt r n Y p

private theorem eligible_pull {r : Row} {Y : Config} (hy : Eligible r Y) (σ : Equiv.Perm Label)
    (adj : ∀ i j, adjacent (matrix r) i j=adjacent (matrix r) (σ i) (σ j)) : Eligible r (Y∘σ) := by
  have hz : Congruent (Y∘σ) Y := ⟨LinearIsometryEquiv.refl ℝ V,σ,fun _ => rfl⟩
  have fit : Pair.FitsRows (matrix r) := (schema r).2.2.2.2.2.2.2.2.2
  refine ⟨admissible_congruent hz hy.1,?_,hy.2.2.1.relabel fit fit σ adj,(energy_congruent hz).trans_le hy.2.2.2⟩
  intro i
  exact (Equiv.sum_comp σ (fun j => forceTerm (Y (σ i)) (Y j))).trans (hy.2.1 (σ i))

private theorem transport {r : Row} {Y : Config} (hy : Eligible r Y) (p q : PairId) (hc : cls r p=cls r q) :
    ∃ Z : Config, Eligible r Z ∧ position r Z p = position r Y q ∧ contact r p=contact r q := by
  let g := moveId r p
  let f := moveId r q
  let W := Y ∘ perm r f
  let Z := W ∘ (perm r g).symm
  let base := rep r (cls r p)
  have p0 : image r g base=p := (classes r p).2
  have q0 : image r f base=q := by simpa [base,hc] using (classes r q).2
  have hg := (automorphisms r g).2.1
  have hg' (i j) : adjacent (matrix r) i j = adjacent (matrix r) ((perm r g).symm i) ((perm r g).symm j) := by
    have hh := hg ((perm r g).symm i) ((perm r g).symm j)
    change _ = adjacent (matrix r) ((perm r g) ((perm r g).symm i)) ((perm r g) ((perm r g).symm j)) at hh
    simpa only [Equiv.apply_symm_apply] using hh.symm
  have eW : Eligible r W := eligible_pull hy _ (automorphisms r f).2.1
  have Zg : Z∘perm r g = W := by ext i; simp [Z]
  have res := position_perm r g Z base
  rw [Zg,p0] at res
  have qeq := position_perm r f Y base
  rw [q0] at qeq
  have cp := ((automorphisms r g).2.2 base).2.1
  have cq := ((automorphisms r f).2.2 base).2.1
  rw [p0] at cp
  rw [q0] at cq
  exact ⟨Z,eligible_pull eW _ hg',res.symm.trans qeq,cp.symm.trans cq⟩

/-- Test on the side eliminated by the indicated signed witness. Edge-bin upper ends are exclusive. -/
def TrialAt (r : Row) (n : Nat) (Y : Config) (p : PairId) :=
  if side r n then (if contact r p then position r Y p < (cut r n:ℝ) else position r Y p ≤ (cut r n:ℝ))
  else (cut r n:ℝ) ≤ position r Y p

def CutComparisons (r : Row) := ∀ n < count r, ∀ Y : Config,
  Eligible r Y → InState r n Y → TrialAt r n Y (axis r n) → False

private theorem step {r : Row} {n : Nat} {Y : Config} (ok : rowOK r n = true)
    (prior : InState r n Y) (no : ∀ p, cls r p = cls r (axis r n) → ¬TrialAt r n Y p) :
    InState r (n+1) Y := by
  intro p
  have h := prior p
  unfold Elt at h ⊢
  rw [update_sound _ _ _ (classes r p).1 ok false,update_sound _ _ _ (classes r p).1 ok true]
  by_cases hc : cls r p = cls r (axis r n)
  · have deny := no p hc
    cases hs : side r n <;> cases he : contact r p <;>
      simp [newEnd,TrialAt,hc,hs,he] at h deny ⊢ <;> constructor <;> linarith
  · simpa only [newEnd,hc,false_and,if_false] using h

def BaseOK (r : Row) (p : PairId) : Prop :=
  let band := hullBand (matrix r) (endpoints p).1 (endpoints p).2
  if contact r p then (5921/20000:ℚ) ≤ band.1 ∧ band.2 ≤ 389/500
    else (-1:ℚ) ≤ band.1 ∧ band.2 ≤ 1823/4096
instance (r p) : Decidable (BaseOK r p) := by unfold BaseOK;infer_instance
theorem bases : ∀ r : Row, ∀ p : PairId, BaseOK r p := by decide +kernel

theorem start {r : Row} {Y : Config} (h : Hull (matrix r) Y) : InState r 0 Y := by
  intro p
  have bounds := hullBand_sound h _ _ (labels_sorted p).ne
  have b := bases r p
  obtain ⟨hl,hu⟩ := initial r p
  unfold Elt position
  rw [hl,hu]
  cases he : contact r p
  · simp [BaseOK,he] at b
    have lo := ((Rat.cast_le (K:=ℝ)).mpr b.1).trans bounds.1
    have hi := bounds.2.trans ((Rat.cast_le (K:=ℝ)).mpr b.2)
    change _ ≤ raw Y p at lo
    change raw Y p ≤ _ at hi
    norm_num at lo hi
    simp [he];constructor <;> linarith
  · simp [he,index]
    split <;> rename_i H
    · norm_cast; exact (bin _ H).isLt
    · norm_num

theorem propagate (r : Row) (rows : ∀ n < count r, rowOK r n = true) (checks : CutComparisons r) :
    ∀ n ≤ count r, ∀ Y : Config, Eligible r Y → InState r n Y := by
  intro n
  induction n with
  | zero => exact fun _ _ h => start h.2.2.1
  | succ n ih =>
    intro hn Y h
    have hn' : n<count r := Nat.lt_of_succ_le hn
    apply step (rows n hn') (ih hn'.le Y h)
    intro p hc hp
    obtain ⟨Z,hz,eq,co⟩ := transport h (axis r n) p hc.symm
    apply checks n hn' Z hz (ih hn'.le Z hz)
    simpa only [TrialAt,eq,co] using hp

#print axioms propagate
end
end T20.Chamber
