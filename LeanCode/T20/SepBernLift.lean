import T20.SepBernNarrow
namespace T20.Bern
open CAP CAP.Bernstein Finset

def smallOk (P : Params) (r : Compression) (x : ℕ) : Bool :=
  dataOk (slim P r) x &&
    UniPos.geTest r.width (cube P.n) (Nat.mul (Nat.mul 2 r.bias) (binomJ (slim P r))) x

noncomputable def dominates (P : Params) (r : Compression) (X x : ℕ) : Bool :=
  smallOk P r x &&
    UniPos.geTest P.V (cube P.n)
      (Nat.add X (Nat.mul (Nat.mul r.scale r.bias) (binomJ P)))
      (Nat.add (Nat.mul r.scale (repack r.width P.V r.levels (cube P.n) x))
        (Nat.mul P.A (binomJ P)))

theorem small_rep {P : Params} {r : Compression} (hr : Capacity P r)
    {x : ℕ} (hx : smallOk P r x = true) :
    x = packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x) ∧
    ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → slot r.width x e ≤ 2*r.bias*cJ P.n e :=
  let ⟨ho, hm⟩ := Bool.and_eq_true_iff.mp hx
  let ⟨he, hb⟩ := (data_rep (slim P r) x hr.pre.1 ho).1
  have left := entries_lt (slim P r) hr.pre
    (fun e => 2*r.bias*cJ P.n e) (fun _ _ => le_rfl)
  have right : ∀ i, i < (P.n+1)*(P.n+1)*(P.n+1) →
      slot r.width x i < 2^(r.width-1) :=
    fun i hi => lt_of_le_of_lt (hb i hi)
      (show 2^(r.width-2) < 2^(r.width-1) from
        Nat.pow_lt_pow_right (by norm_num) (by have := hr.enough; omega))
  have test :
      UniPos.geTest r.width ((P.n+1)*(P.n+1)*(P.n+1))
        (packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (fun e => 2*r.bias*cJ P.n e))
        (packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x)) = true :=
    have he' : packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x) = x := he.symm
    have hj : packSum r.width ((P.n+1)*(P.n+1)*(P.n+1)) (cJ P.n) = binomJ (slim P r) :=
      (binomJ_eq (slim P r)).symm
    by rw [packSum_mul, he', hj]; exact hm
  ⟨he, UniPos.geTest_sound r.width _ _ _ hr.pre.1 left right test⟩

theorem capacity_compare {P : Params} {r : Compression} (hr : Capacity P r)
    {a b e : ℕ} (ha : a ≤ 2*P.A*cJ P.n e) (hb : b ≤ 2*r.bias*cJ P.n e) :
    a + r.scale*r.bias*cJ P.n e < 2^(P.V-1) ∧
    r.scale*b + P.A*cJ P.n e < 2^(P.V-1) :=
  have h := lt_of_le_of_lt (Nat.mul_le_mul_left _ (cJ_le P.n e)) hr.limit
  have hl : a + r.scale*r.bias*cJ P.n e ≤ 2*(P.A+r.scale*r.bias)*cJ P.n e := by
    nlinarith only [ha, Nat.zero_le (r.scale*r.bias*cJ P.n e)]
  have hh : r.scale*b + P.A*cJ P.n e ≤ 2*(P.A+r.scale*r.bias)*cJ P.n e := by
    nlinarith only [Nat.mul_le_mul_left r.scale hb, Nat.zero_le (P.A*cJ P.n e)]
  ⟨hl.trans_lt h, hh.trans_lt h⟩

theorem coordinate_le {P : Params} {r : Compression} (hp : Pre P) (hr : Capacity P r)
    {X x : ℕ} (h : dominates P r X x = true) (f : ℕ → ℕ)
    (he : X = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f)
    (hf : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → f e ≤ 2*P.A*cJ P.n e) :
    ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) →
      r.scale * slot r.width x e + P.A*cJ P.n e ≤ f e + r.scale*r.bias*cJ P.n e :=
  let ⟨hs, htest⟩ := Bool.and_eq_true_iff.mp h
  let ⟨hx, hb⟩ := small_rep hr hs
  have eq : repack r.width P.V r.levels ((P.n+1)*(P.n+1)*(P.n+1)) x =
      packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) (slot r.width x) :=
    (congrArg (repack r.width P.V r.levels _) hx).trans
      (repack_spec _ _ _ _ _ hr.span (fun i _ => slot_lt _ _ i))
  have hc := fun e he' => capacity_compare hr (hf e he') (hb e he')
  UniPos.geTest_sound P.V _ (fun e => f e + r.scale*r.bias*cJ P.n e)
    (fun e => r.scale * slot r.width x e + P.A*cJ P.n e) hp.1
    (fun e he' => (hc e he').1) (fun e he' => (hc e he').2)
    (by rw [packSum_add, packSum_add, packSum_mul, packSum_mul, packSum_mul,
            ← binomJ_eq, ← he, ← eq]
        exact htest)

end T20.Bern

