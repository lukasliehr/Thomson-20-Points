import CAP.Subdivision.BernSound
open CAP CAP.Bernstein Finset Polynomial
namespace T20.Gap.Unit
noncomputable section

theorem identity_pow (k : ℕ) : pwP 0 1 0 k = ((X:ℕ[X])^k,0) := by
  induction k with
  | zero => simp [pwP]
  | succ k ih => simp [pwP,ih,linP,pow_succ]

theorem pos_tab (n k j : ℕ) : tab (colDP 0 1 0 1 n) k j = if j=k then 1 else 0 := by
  simp [tab,colDP,identity_pow,linP,coeff_X_pow,eq_comm]

theorem neg_tab (n k j : ℕ) : tab (colDN 0 1 0 1 n) k j = 0 := by
  simp [tab,colDN,identity_pow]

theorem act_id (s n : ℕ) (f : ℕ → ℕ) (e : ℕ) :
    CAP.act s (n+1) (tab (colDP 0 1 0 1 n)) f e = f e := by
  have h : e/s%(n+1) < n+1 := Nat.mod_lt _ (Nat.succ_pos _)
  simp only [CAP.act,pos_tab,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_range,h,if_true,
    Nat.mod_add_div]

theorem act_zero (s n : ℕ) (f : ℕ → ℕ) (e : ℕ) :
    CAP.act s (n+1) (tab (colDN 0 1 0 1 n)) f e = 0 := by simp [CAP.act,neg_tab]

theorem desc_identity (V n a : ℕ) (hV : 0 < V) (f g : ℕ → ℕ)
    (hf : ∀ e, e < (n+1)*(n+1)*(n+1) → f e < 2^V)
    (hg : ∀ e, e < (n+1)*(n+1)*(n+1) → g e < 2^V) :
    desc n (V*stride (n+1) a) (mskA V (n+1) a) 0 1 0 1
      (packSum V ((n+1)*(n+1)*(n+1)) f,packSum V ((n+1)*(n+1)*(n+1)) g) =
      (packSum V ((n+1)*(n+1)*(n+1)) f,packSum V ((n+1)*(n+1)*(n+1)) g) := by
  rw [desc_rep V n a hV 0 1 0 1 f g hf hg]
  have p : actP (stride (n+1) a) (n+1) (tab (colDP 0 1 0 1 n)) (tab (colDN 0 1 0 1 n)) f g = f := by
    funext e
    rw [actP,act_id,act_zero,add_zero]
  have q : actP (stride (n+1) a) (n+1) (tab (colDN 0 1 0 1 n)) (tab (colDP 0 1 0 1 n)) f g = g := by
    funext e
    rw [actP,act_id,act_zero,zero_add]
  rw [p,q]

def Standard (P : Params) : Prop :=
  P.c1=0 ∧ P.w1=1 ∧ P.o1=0 ∧ P.q1=1 ∧
  P.c2=0 ∧ P.w2=1 ∧ P.o2=0 ∧ P.q2=1 ∧
  P.c3=0 ∧ P.w3=1 ∧ P.o3=0 ∧ P.q3=1 ∧ P.aH < P.V

def bias (P : Params) := Nat.mul (Nat.shiftLeft 1 (Nat.sub P.aH 1)) (ones P.V (cube P.n))

/-- On the unit cube all three coordinate substitutions are identities. -/
theorem root_unit {P : Params} (std : Standard P) {p : ℕ} (ok : dataOk P p = true) :
    root P p = (p,bias P) := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,w⟩ := std
  have hv : 0<P.V := Nat.zero_lt_of_lt w
  have lt : 2^P.aH < 2^P.V := Nat.pow_lt_pow_right (by decide) w
  obtain ⟨hp,hq⟩ := data_rep P p hv ok
  have id (t : ℕ) : desc P.n (P.V * stride (P.n+1) t) (mskA P.V (P.n+1) t)
      0 1 0 1 (p,bias P) = (p,bias P) := by
    rw [bias,hp.1,hq.1]
    exact desc_identity _ _ _ hv _ _ (fun r hr => (hp.2 r hr).trans_lt lt)
      (fun r hr => (hq.2 r hr).trans_lt lt)
  rw [root,a,b,c,d,e,f,g,h,i,j,k,l,
    (geom0 P).1,(geom0 P).2,(geom1 P).1,(geom1 P).2,(geom2 P).1,(geom2 P).2]
  exact (congrArg _ (congrArg _ (id 0))).trans ((congrArg _ (id 1)).trans (id 2))

theorem rootP_unit {P : Params} (std : Standard P) {p : ℕ} (ok : dataOk P p = true) :
    rootP P p = asc3 P p := by rw [rootP,root_unit std ok]

theorem rootN_unit {P : Params} (std : Standard P) {p : ℕ} (ok : dataOk P p = true) :
    rootN P p = asc3 P (bias P) := by rw [rootN,root_unit std ok]

#print axioms root_unit
end
end T20.Gap.Unit
