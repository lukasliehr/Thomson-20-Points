import T20.NumericEntries
namespace T20.Numeric
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
private theorem addBE {a b c d : Value} (h : a.ball = c.ball) (k : b.ball = d.ball) :
    (a.add b).ball = (c.add d).ball := congrArg₂ (CAP.Interval.fadd offset) h k
private theorem subBE {a b c d : Value} (h : a.ball = c.ball) (k : b.ball = d.ball) :
    (a.sub b).ball = (c.sub d).ball := congrArg₂ (CAP.Interval.fsub offset) h k
private theorem mulBE {a b c d : Value} (h : a.ball = c.ball) (k : b.ball = d.ball) :
    (a.mul b).ball = (c.mul d).ball := congrArg₂ (CAP.Interval.fmul precision offset) h k

private theorem coordinateBE {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball) (i c : ℕ) :
    (at3 (rows p i) c).ball = (at3 (rows q i) c).ball := by
  have hr := rowsBall h i
  by_cases hc : c=0
  · simpa only [vb,at3,hc,if_true] using congrArg Prod.fst hr
  by_cases hd : c=1
  · simpa only [vb,at3,hc,hd,if_false,if_true,show (1 : ℕ) ≠ 0 by decide] using congrArg (fun u => u.2.1) hr
  · simpa only [vb,at3,hc,hd,if_false] using congrArg (fun u => u.2.2) hr

private theorem singleBE {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball)
    (a b c d : ℕ) (same : Bool) :
    (singleBlock p a b c d same).ball = (singleBlock q a b c d same).ball := by
  have hf := chargeBall h a b
  have ht := gramBall (rowsBall h a) (rowsBall h b)
  cases same <;> by_cases he : c=d <;> simp [singleBlock,he,Value.add,Value.sub,Value.mul,hf,ht,coordinateBE h]

private theorem updateBE (l : List ℕ) (f g : Value → ℕ → Value)
    (hm : ∀ x y, x.ball=y.ball → ∀ n, (f x n).ball=(g y n).ball)
    (a b : Value) (ha : a.ball=b.ball) : (l.foldl f a).ball = (l.foldl g b).ball := by
  induction l generalizing a b with
  | nil => exact ha
  | cons k t ih => exact ih (f a k) (g b k) (hm a b ha k)

theorem localFormBE {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball) (i j : ℕ) :
    (formEntry p i j).ball = (formEntry q i j).ball := by
  have diag (a c d : ℕ) :
      ((List.range 20).foldl (fun s k => if k=a then s else s.add (singleBlock p a k c d true)) (Value.nat 0)).ball =
      ((List.range 20).foldl (fun s k => if k=a then s else s.add (singleBlock q a k c d true)) (Value.nat 0)).ball := by
    apply updateBE
    · intro x y hxy k
      by_cases hk : k=a
      · simpa only [hk,if_true] using hxy
      · simp only [hk,if_false]; exact addBE hxy (singleBE h a k c d true)
    · rfl
  unfold formEntry
  apply addBE
  · apply addBE
    · by_cases he : i/3=j/3
      · simp only [he,if_true]; exact diag _ _ _
      · simp only [he,if_false]; exact singleBE h _ _ _ _ false
    · by_cases he : i/3=j/3
      · simp only [he,if_true]; exact mulBE (mulBE rfl (coordinateBE h _ _)) (coordinateBE h _ _)
      · simp only [he,if_false]
  · apply subBE
    · by_cases he : i%3=j%3
      · simp only [he,if_true]; exact gramBall (rowsBall h _) (rowsBall h _)
      · simp only [he,if_false]
    · exact mulBE (coordinateBE h _ _) (coordinateBE h _ _)

private theorem exactInt_real (z : ℤ) : (exactInt z).real = (z:ℝ) := by
  have hz : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by simpa only [Int.cast_abs] using (Nat.cast_natAbs (α := ℝ) z)
  unfold exactInt
  by_cases h : z < 0
  · rw [if_pos h]
    change (↑(0:ℕ):ℝ) - ↑z.natAbs = _
    rw [Nat.cast_zero,zero_sub,hz,abs_of_neg (by exact_mod_cast h),neg_neg]
  · rw [if_neg h]
    change ((z.natAbs:ℕ):ℝ) = _
    rw [hz, abs_of_nonneg (by exact_mod_cast le_of_not_gt h)]

private noncomputable def shiftedEntry (p : Fin 3 → Value) (i j : ℕ) :=
  (Value.nat (2^30)).mul (if i=j then (formEntry p i j).sub (Value.rat 105 10000) else formEntry p i j)

private noncomputable def storedEntry (i j : ℕ) :=
  let z := CAP.PSD.dataEntry Local.params Local.rows i j
  exactInt (if i=j then 2*z else z)

private theorem shiftedBE {p q : Fin 3 → Value} (h : ∀ i, (p i).ball = (q i).ball) (i j : ℕ) :
    (shiftedEntry p i j).ball=(shiftedEntry q i j).ball := by
  unfold shiftedEntry
  apply mulBE rfl
  by_cases he : i=j
  · simp only [he,if_true]; exact subBE (localFormBE h _ _) rfl
  · simp only [he,if_false]; exact localFormBE h _ _

private theorem stored_real (i j : Fin 60) (ij : i≤j) : (storedEntry i.val j.val).real = decoded i j := by
  change (exactInt _).real = ((CAP.PSD.gram Local.params Local.rows i j : ℤ) : ℝ)
  rw [exactInt_real]
  apply congrArg (fun z : ℤ => (z : ℝ))
  change (if i.val=j.val then 2*CAP.PSD.dataEntry Local.params Local.rows i j else _) =
    (if i=j then 2*CAP.PSD.dataEntry Local.params Local.rows i i else if i<j then CAP.PSD.dataEntry Local.params Local.rows i j else _)
  by_cases he : i=j
  · subst j
    simp
  · have hne : i.val ≠ j.val := fun z => he (Fin.ext z)
    simp only [if_neg he,if_neg hne,if_pos (lt_of_le_of_ne ij he)]

private theorem check_upper (p : Fin 3 → Value) (hp : ∀ k, (p k).ball=(nominal k).ball)
    (i j : Fin 60) (ij : i≤j) :
    |2^30*(formEntry p i.val j.val).real-(decoded i j + if i=j then 2^30*0.0105 else 0)| ≤ 2 := by
  have hmem : j.val-i.val ∈ List.range (60-i.val) := List.mem_range.mpr (by have := j.isLt; change i.val ≤ j.val at ij; omega)
  have chk := List.all_eq_true.mp (localEntryChecks i) (j.val-i.val) hmem
  have hn : i.val+(j.val-i.val)=j.val := by change i.val ≤ j.val at ij; omega
  try dsimp only at chk
  rw [hn] at chk
  change (((storedEntry i.val j.val).sub (Value.nat 2)).ltTest (shiftedEntry nominal i.val j.val) &&
    (shiftedEntry nominal i.val j.val).ltTest ((storedEntry i.val j.val).add (Value.nat 2))) = true at chk
  obtain ⟨cl,cr⟩ := Bool.and_eq_true_iff.mp chk
  have hy := shiftedBE hp i.val j.val
  have cl' : ((storedEntry i.val j.val).sub (Value.nat 2)).ltTest (shiftedEntry p i.val j.val) = true := by
    simpa only [Value.ltTest,Value.sub,hy] using cl
  have cr' : (shiftedEntry p i.val j.val).ltTest ((storedEntry i.val j.val).add (Value.nat 2)) = true := by
    simpa only [Value.ltTest,Value.sub,hy] using cr
  have hl := Value.lt_of_test _ _ cl'
  have hr := Value.lt_of_test _ _ cr'
  change (storedEntry i.val j.val).real-2 < (shiftedEntry p i.val j.val).real at hl
  change (shiftedEntry p i.val j.val).real < (storedEntry i.val j.val).real+2 at hr
  rw [stored_real i j ij] at hl hr
  have hs : (shiftedEntry p i.val j.val).real = (2:ℝ)^30 *
      (if i=j then (formEntry p i.val j.val).real-0.0105 else (formEntry p i.val j.val).real) := by
    by_cases he : i=j
    · subst j; norm_num [shiftedEntry,Value.mul,Value.nat,Value.sub,Value.rat]
    · have hv : i.val≠j.val := fun z => he (Fin.ext z)
      norm_num [shiftedEntry,he,hv,Value.mul,Value.nat]
  rw [hs] at hl hr
  apply abs_le.mpr
  by_cases he : i=j <;> simp only [he,if_true,if_false] at hl hr ⊢ <;> constructor <;> linarith

noncomputable def symmetricForm (p : Fin 3 → Value) : Matrix (Fin 60) (Fin 60) ℝ :=
  fun i j => (formEntry p (min i.val j.val) (max i.val j.val)).real

theorem entryBounds_of_balls (p : Fin 3 → Value) (hp : ∀ k, (p k).ball=(nominal k).ball) :
    EntryBounds (symmetricForm p) := by
  intro i j
  rcases le_total i j with hij | hji
  · have hv : i.val ≤ j.val := hij
    simpa only [symmetricForm,min_eq_left hv,max_eq_right hv] using check_upper p hp i j hij
  · have hv : j.val ≤ i.val := hji
    have hd : decoded i j = decoded j i := congrArg (fun z : ℤ => (z:ℝ)) (CAP.PSD.gram_symm Local.params Local.rows i j)
    have he : (if i=j then (2:ℝ)^30*0.0105 else 0) = (if j=i then (2:ℝ)^30*0.0105 else 0) := by by_cases e : i=j <;> simp [e,eq_comm]
    simpa only [symmetricForm,min_eq_right hv,max_eq_left hv,hd,he] using check_upper p hp j i hji

theorem nominalEntryBounds : EntryBounds (symmetricForm nominal) := entryBounds_of_balls nominal (fun _ => rfl)

theorem narrowEntryBounds (u : Fin 3 → ℝ) (hu : ∀ i, 0≤u i ∧ u i≤1) :
    EntryBounds (symmetricForm (fun k => narrow k (u k) (hu k))) := entryBounds_of_balls _ (fun _ => rfl)

theorem narrowUnitLower (u : Fin 3 → ℝ) (hu : ∀ i, 0≤u i ∧ u i≤1) (x : Fin 60 → ℝ) (hx : ∑ i, x i^2=1) :
    0.010 < ∑ i, ∑ j, x i * symmetricForm (fun k => narrow k (u k) (hu k)) i j * x j :=
  localUnitLower (narrowEntryBounds u hu) x hx
#print axioms narrowUnitLower
end T20.Numeric
