import T20.ReferenceStageData

namespace T20.ReferenceStage
open Finset CaseGeometry TerminalDomain Marked ReferenceHull
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def edge (i j : Fin 20) := decide (i ≠ j ∧ 19 ≤ orbit i j ∧ orbit i j < 26)
def oppId : Nat → Nat
  | 11 => 24 | 13 => 25 | 14 => 23 | 15 => 21 | 16 => 22 | 17 => 20 | 18 => 19 | _ => 26

theorem refGraph : ∀ i j : Fin 20, adjacent mask0 (sourcePerm i) (sourcePerm j) = edge i j := by decide +kernel
theorem refBand : ∀ i j : Fin 20, i ≠ j → baseBand[orbit i j]! = hullBand mask0 (sourcePerm i) (sourcePerm j) := by decide +kernel
theorem oppositeId : ∀ i j : Fin 20, i < j → orbit i j < 19 → ∀ x : Fin 20,
    edge x i = true → edge j x = true → ∀ y : Fin 20, edge y i = true → edge j y = true →
    edge x y = true → orbit x y = oppId (orbit i j) := by decide +kernel
theorem edgeSym : ∀ i j : Fin 20, edge i j = edge j i ∧ orbit i j = orbit j i := by decide +kernel

def req (r : Fin 12) (k : Nat) : Nat :=
  if h : 20 ≤ k ∧ k < 26 then needs r ⟨k-20,by omega⟩ else 0
def floorQ (r : Fin 12) (k : Nat) : ℚ :=
  if req r k = 0 then baseBand[k]!.1 else max baseBand[k]!.1 ((req r k:ℚ)/1000)
def chosen (r : Fin 12) (i j : Fin 20) : Finset (Fin 20) :=
  let m := subsets[190*r.val+pairIndex i j]!
  univ.filter fun x => m.testBit x.val
def sumQ (r : Fin 12) (i j : Fin 20) (S : Finset (Fin 20)) : ℚ :=
  ∑ x ∈ S, (floorQ r (orbit i x)+floorQ r (orbit j x))

private theorem baseCaps : ∀ i j : Fin 20, i ≠ j → baseBand[orbit i j]!.2 ≤ (778/1000:ℚ) := by decide +kernel

def LowerOK (r : Fin 12) (i j : Fin 20) : Prop :=
  let k := orbit i j
  let lo := (boxes r)[k]!.1
  let S := chosen r i j
  lo ≤ floorQ r k ∨ S.Nonempty ∧ i ∉ S ∧ j ∉ S ∧ 0 ≤ sumQ r i j S ∧
      lo ≤ (sumQ r i j S)^2 / (2*(S.card:ℚ)*(1+((S.card:ℚ)-1)*(778/1000))) - 1
def UpperOK (r : Fin 12) (k : Nat) : Prop :=
  let hi := (boxes r)[k]!.2
  baseBand[k]!.2 ≤ hi ∨ (k < 19 ∧ (425/1000:ℚ) ≤ hi ∧ (425/1000:ℚ) ≤ floorQ r (oppId k))

/-- Each witness is checked on each labelled pair, including its chosen common-neighbor subset. -/
theorem lowerChecks : ∀ r : Fin 12, ∀ i j : Fin 20, i < j → LowerOK r i j := by
  unfold LowerOK
  decide +kernel

theorem upperChecks : ∀ r : Fin 12, ∀ k : Fin 26, UpperOK r k := by
  unfold UpperOK
  decide +kernel

def Prior (r : Fin 12) (Z : Config) := ∀ j : Fin 6, 0 < needs r j →
  HasFloor (fun e => product Z e.1 e.2) (20+j.val) (needs r j)

private theorem request_floor {r : Fin 12} {Z : Config} (prior : Prior r Z) (i j : Fin 20)
    (ij : i < j) (h : req r (orbit i j) ≠ 0) :
    ((req r (orbit i j):ℕ):ℝ)/1000 ≤ product Z i j := by
  by_cases hk : 20 ≤ orbit i j ∧ orbit i j < 26
  · let a : Fin 6 := ⟨orbit i j-20,by omega⟩
    have ha : 20+a.val = orbit i j := by dsimp [a]; omega
    have heq : req r (orbit i j) = needs r a := by simp [req,hk,a]
    rw [heq] at h ⊢
    exact (prior a (Nat.pos_of_ne_zero h) (i,j) (by simpa [orbitPairs,ha] using ij)).le
  · simp [req,hk] at h

theorem stage_box {Y : Config} (h : Hull mask0 Y) (hy : admissible Y) (r : Fin 12)
    (prior : Prior r (Y ∘ sourcePerm)) : InBox (boxes r) (Y ∘ sourcePerm) := by
  let Z := Y ∘ sourcePerm
  have hz : admissible Z := ⟨hy.1.comp sourcePerm.injective,fun i => hy.2 (sourcePerm i)⟩
  have base (i j : Fin 20) (ij : i ≠ j) : product Z i j ∈ Set.Icc (baseBand[orbit i j]!.1:ℝ) (baseBand[orbit i j]!.2:ℝ) := by
    rw [refBand i j ij]
    exact hullBand_sound h _ _ (sourcePerm.injective.ne ij)
  have f0 (i j : Fin 20) (ij : i < j) : (floorQ r (orbit i j):ℝ) ≤ product Z i j := by
    unfold floorQ
    split
    · exact (base i j ij.ne).1
    · rename_i ne; simp only [Rat.cast_max,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
      exact max_le (base i j ij.ne).1 (request_floor prior i j ij ne)
  have fl (i j : Fin 20) (ij : i ≠ j) : (floorQ r (orbit i j):ℝ) ≤ product Z i j := by
    rcases lt_or_gt_of_ne ij with h₁|h₂
    · exact f0 i j h₁
    · rw [(edgeSym i j).2,product,real_inner_comm]; exact f0 j i h₂
  intro i j ij
  let k := orbit i j
  have valid : k<26 := (match_terminal.2 i j ij).2.2
  constructor
  · rcases lowerChecks r i j ij with he|⟨hn,hi,hj,hpos,hlo⟩
    · exact ((Rat.cast_le (K:=ℝ)).mpr he).trans (fl i j ij.ne)
    · let S := chosen r i j
      let w := fun x : Fin 20 => floorQ r (orbit i x)+floorQ r (orbit j x)
      have realSum : (sumQ r i j S:ℝ) = ∑ x ∈ S,(w x:ℝ) := by simp [sumQ,w]
      have pos := (Rat.cast_nonneg (K:=ℝ)).mpr hpos
      rw [realSum] at pos
      have ni : i ∉ S := hi
      have nj : j ∉ S := hj
      have c : _ := commonNeighborFloor hz i j S hn (fun x => (w x:ℝ)) pos
        (fun x hx => by simp only [w,Rat.cast_add]; exact add_le_add (fl i x (fun e => ni (by rwa [e]))) (fl j x (fun e => nj (by rwa [e]))))
        (fun x _ y _ hxy => (base x y hxy).2.trans (by convert (Rat.cast_le (K:=ℝ)).mpr (baseCaps x y hxy) using 1 <;> norm_num))
      rw [← realSum] at c
      apply le_trans _ c
      have H := (Rat.cast_le (K:=ℝ)).mpr hlo
      change _ ≤ _ at H
      push_cast at H
      convert H using 1 <;> norm_num [S]
  · rcases upperChecks r ⟨k,valid⟩ with he|⟨hk,hi,hw⟩
    · exact (base i j ij.ne).2.trans ((Rat.cast_le (K:=ℝ)).mpr he)
    · change orbit i j < 19 at hk
      have ne : adjacent mask0 (sourcePerm i) (sourcePerm j) = false := by
        rw [refGraph]; simp [edge,show ¬19 ≤ orbit i j by omega]
      have cap : product Z i j ≤ 0.425 := by
        by_contra! high
        obtain ⟨x,y,hx,hy',weak⟩ := h.nonedgeHigh _ _ (sourcePerm.injective.ne ij.ne) ne high
        let u := sourcePerm.symm x
        let v := sourcePerm.symm y
        have e (a b : Fin 20) : adjacent mask0 a b = edge (sourcePerm.symm a) (sourcePerm.symm b) := by simpa using refGraph (sourcePerm.symm a) (sourcePerm.symm b)
        simp only [triangle,e,Equiv.symm_apply_apply] at hx hy'
        have ident := oppositeId i j ij hk u (by rw [(edgeSym ..).1];exact hx.2.2.2.2.2)
          hy'.2.2.2.2.2 v hx.2.2.2.2.1 (by rw [(edgeSym ..).1];exact hy'.2.2.2.2.1) hx.2.2.2.1
        have uv := fl u v (sourcePerm.symm.injective.ne hx.1)
        rw [ident] at uv
        have weak' : product Z u v < 0.425 := by simpa [Z,u,v,product] using weak
        have high' := (Rat.cast_le (K:=ℝ)).mpr hw
        norm_num at high'
        linarith only [uv,weak',high']
      exact cap.trans (by convert (Rat.cast_le (K:=ℝ)).mpr hi using 1 <;> norm_num [k])

#print axioms stage_box
end
end T20.ReferenceStage
