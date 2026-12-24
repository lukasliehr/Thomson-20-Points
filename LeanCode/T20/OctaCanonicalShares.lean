import T20.OctaCanonicalRoots
namespace T20.Octa.Canonical
open CaseGeometry Shapes FactorPolynomial Separation.Poly Finset
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 20000

private theorem ordering {t : Fin 1140} (ht : labelOK t) :
    ∃ s : Fin 6,(v t 0,v t 1,v t 2)= Order.distinct (coords t).1 (coords t).2.1 (coords t).2.2 s := by
  obtain ⟨_,_,hv,ne01,ne12,ne20,_⟩ := ht
  have m (n : Fin 3) : v t n = (coords t).1 ∨ v t n=(coords t).2.1 ∨ v t n=(coords t).2.2 := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hv n
  have a0 : v t 0 = _ ∨ v t 0 = _ ∨ v t 0 = _ := m 0
  have a1 : v t 1 = _ ∨ v t 1 = _ ∨ v t 1 = _ := m 1
  have a2 : v t 2 = _ ∨ v t 2 = _ ∨ v t 2 = _ := m 2
  rcases a0 with A|A|A <;> rcases a1 with B|B|B <;> rcases a2 with C|C|C <;>
    rw [A,B,C] <;> try solve | exact (ne01 (A.trans B.symm)).elim | exact (ne12 (B.trans C.symm)).elim | exact (ne20 (C.trans A.symm)).elim
  all_goals first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | exact ⟨4,rfl⟩ | exact ⟨5,rfl⟩

private def triSum (f : Fin 20 → Fin 20 → Fin 20 → ℝ) (a b c : Fin 20) :=
  f a b c+f a c b+f b c a

private theorem unordered (t : Fin 1140) (ht : labelOK t) (f : Fin 20 → Fin 20 → Fin 20 → ℝ)
    (sym : ∀ a b c,f a b c=f b a c) :
    triSum f (v t 0) (v t 1) (v t 2) = triSum f (coords t).1 (coords t).2.1 (coords t).2.2 := by
  obtain ⟨s,h⟩ := ordering ht
  have f0 := congrArg Prod.fst h
  have f1 := congrArg (fun q : Order.T => q.2.1) h
  have f2 := congrArg (fun q : Order.T => q.2.2) h
  change v t 0 = _ at f0
  change v t 1 = _ at f1
  change v t 2 = _ at f2
  rw [f0,f1,f2]
  fin_cases s <;> simp [Order.distinct,triSum,sym] <;> ring

private def K (Y : Config) (a b c : Fin 20) := Accounting.share Y (min a b) (max a b) c

theorem share_eval {t : Fin 1140} (ht : labelOK t) (Y : Config) (a : Fin 3) :
    F t Y (Canonical.share (shape t) a) = Accounting.share Y (e t a).1 (e t a).2 (v t (2-a.val)) := by
  have h := ht.2.1 a
  have good : (e t a).1 < (e t a).2 ∧ v t (2-a.val) ≠ (e t a).1 ∧ v t (2-a.val) ≠ (e t a).2 := ⟨h.1,h.2.1.symm,h.2.2.symm⟩
  rw [Accounting.share,if_pos good]
  simp only [share,part_at,makePart,frac_eval _ _ _ (2^46) (by decide),E,Squares.total_value,sum_div,
    Expr.v_mul,Rank.Zonal.const_value,Squares.cheb_value,
    PairExpansion.share,PairExpansion.ev_total,Marked.ev_scale,PairExpansion.ev_cheb]
  apply sum_congr rfl
  intro n _
  change (_:ℝ)*TerminalChebyshev.mode n (E t Y (TripleExpansion.X a))/↑(2^46:Nat) = _
  rw [X_eval,coord_sorted]
  push_cast;ring

theorem shares_eval {t : Fin 1140} (ht : labelOK t) (Y : Config) :
    F t Y (FactorPolynomial.sum (Canonical.share (shape t)) 3) = Accounting.tripleShare Y t := by
  rw [sum_eval,← Fin.sum_univ_eq_sum_range]
  simp_rw [share_eval ht Y]
  let i := (coords t).1
  let j := (coords t).2.1
  let k := (coords t).2.2
  have ij : i<j := (triples_covered.1 t).1
  have jk : j<k := (triples_covered.1 t).2.1
  have ik := ij.trans jk
  have e0 : e t 0 = ordPair (v t 0) (v t 1) := (ht.1 0).1
  have e1 : e t 1 = ordPair (v t 0) (v t 2) := (ht.1 1).1
  have e2 : e t 2 = ordPair (v t 1) (v t 2) := (ht.1 2).1
  simp only [Fin.sum_univ_three,Fin.val_zero,Fin.val_one,Fin.coe_ofNat_eq_mod,Nat.reduceMod,Nat.reduceSub,e0,e1,e2]
  change triSum (K Y) (v t 0) (v t 1) (v t 2) = _
  rw [unordered t ht (K Y) (fun a b c => by simp [K,min_comm,max_comm])]
  change triSum (K Y) i j k = ∑ n : Fin 6, Accounting.share Y (Order.distinct i j k n).1 (Order.distinct i j k n).2.1 (Order.distinct i j k n).2.2
  simp [triSum,K,Fin.sum_univ_six,Order.distinct,Matrix.cons_val,Accounting.share,
    min_eq_left ij.le,max_eq_right ij.le,min_eq_left jk.le,max_eq_right jk.le,min_eq_left ik.le,max_eq_right ik.le,
    ij,jk,ik,not_lt_of_ge ij.le,not_lt_of_ge jk.le,not_lt_of_ge ik.le]

private def KH (Y : Config) (a b c : Fin 20) := Accounting.root Y (c,a,b)
theorem roots_eval {t : Fin 1140} (ht : labelOK t) (Y : Config) :
    2*F t Y (FactorPolynomial.sum (rooted (shape t)) 3) = Accounting.onTriple (Accounting.root Y) t := by
  rw [sum_eval,← Fin.sum_univ_eq_sum_range]
  simp_rw [rooted_eval ht Y]
  rw [Fin.sum_univ_three]
  have h := unordered t ht (KH Y) (fun a b c => Accounting.root_sym Y c a b)
  simp only [triSum,KH] at h
  unfold Accounting.onTriple
  rw [Fin.sum_univ_six]
  simp only [Order.distinct,va,vb,Matrix.cons_val,Fin.val_zero,Fin.val_one,Fin.coe_ofNat_eq_mod,Nat.reduceMod]
  simp only [Accounting.root_sym] at h ⊢
  linarith only [h]

#print axioms shares_eval
#print axioms roots_eval
end
end T20.Octa.Canonical
