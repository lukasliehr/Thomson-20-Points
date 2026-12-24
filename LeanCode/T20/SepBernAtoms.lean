import T20.SepBernGram
import CAP.Core.Kronecker

/-! Short exact polynomials verified against a wide packed array.
Positive and negative contributions have independent carry budgets. -/
namespace T20.Bern
open T20.Separation
open CAP CAP.Bernstein Finset
noncomputable section

structure Mono where
  i : ℕ
  j : ℕ
  k : ℕ
  c : ℤ

def Mono.fit (m : ℕ) (a : Mono) : Bool := a.i < m && a.j < m && a.k < m

def Mono.addr (m : ℕ) (a : Mono) := a.i + m * (a.j + m * a.k)

def Mono.value (a : Mono) (x y z : ℝ) : ℝ := (a.c : ℝ) * (x^a.i * y^a.j * z^a.k)

def addrs (m : ℕ) (s : ℤ → ℕ) (l : List Mono) (e : ℕ) : ℕ :=
  (l.map fun a => if e = a.addr m then s a.c else 0).sum

def total (s : ℤ → ℕ) (l : List Mono) := (l.map fun a => s a.c).sum

def packed (P : Params) (s : ℤ → ℕ) (l : List Mono) : ℕ :=
  (l.map fun a => s a.c <<< (P.V * a.addr (P.n+1))).sum

theorem Mono.lt {m : ℕ} {a : Mono} (h : a.fit m = true) : a.addr m < m*m*m :=
  have h' : a.i < m ∧ a.j < m ∧ a.k < m := by simpa [fit, and_assoc] using h
  (digit_lt h'.1 (digit_lt h'.2.1 h'.2.2)).trans_eq (Nat.mul_assoc m m m).symm

theorem addrs_bound (m : ℕ) (s : ℤ → ℕ) (l : List Mono) (e : ℕ) :
    addrs m s l e ≤ total s l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have hc : (if e = a.addr m then s a.c else 0) ≤ s a.c := by split <;> simp
    simpa only [addrs, total, List.map_cons, List.sum_cons] using Nat.add_le_add hc ih

theorem mono_packed (v m : ℕ) (a : Mono) (h : a.fit m = true) (c : ℕ) :
    packSum v (m*m*m) (fun e => if e = a.addr m then c else 0) =
      c <<< (v*a.addr m) := by
  simp [packSum, ite_mul, sum_ite_eq', Mono.lt h, Nat.shiftLeft_eq]

theorem packed_eq (P : Params) (s : ℤ → ℕ) (l : List Mono)
    (h : l.all (Mono.fit (P.n+1)) = true) :
    packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) (addrs (P.n+1) s l) = packed P s l := by
  induction l with
  | nil => simp [packed, addrs, packSum]
  | cons a l ih =>
    have h' := Bool.and_eq_true_iff.mp h
    have e : addrs (P.n+1) s (a::l) =
        fun j => (if j = a.addr (P.n+1) then s a.c else 0) + addrs (P.n+1) s l j :=
      funext fun j => by simp [addrs]
    rw [e, packSum_add, mono_packed _ _ a h'.1, ih h'.2]
    simp only [packed, List.map_cons, List.sum_cons]

def weights (x y z : ℝ) (k i : ℕ) : ℝ :=
  (if k = 0 then x else if k = 1 then y else z)^i

theorem mono_phi (m : ℕ) (x y z : ℝ) (a : Mono) (h : a.fit m = true) (c : ℕ) :
    Phi m (weights x y z) (fun e => if e = a.addr m then c else 0) =
      (c:ℝ) * (x^a.i * y^a.j * z^a.k) :=
  have h' : a.i < m ∧ a.j < m ∧ a.k < m := by simpa [Mono.fit, and_assoc] using h
  by
    simp [Phi, ite_mul, sum_ite_eq', Mono.lt h]
    exact .inl (W3_at (R := ℝ) m (weights x y z) a.i a.j a.k h'.1 h'.2.1)

def posC (c : ℤ) : ℕ := c.toNat
def negC (c : ℤ) : ℕ := (-c).toNat

theorem digits_sub (c : ℤ) : (posC c : ℝ) - negC c = (c : ℝ) := by
  exact_mod_cast (show (posC c : ℤ) - negC c = c by unfold posC negC; omega)

theorem sum_addrs (m : ℕ) (s : ℤ → ℕ) (a : Mono) (l : List Mono) :
    addrs m s (a::l) =
    fun e => (if e = a.addr m then s a.c else 0) + addrs m s l e :=
  funext fun _ => by simp [addrs]

def evalList (l : List Mono) (x y z : ℝ) := (l.map (fun a => a.value x y z)).sum

theorem phi_terms (m : ℕ) (l : List Mono) (h : l.all (Mono.fit m) = true) (x y z : ℝ) :
    Phi m (weights x y z) (addrs m posC l) - Phi m (weights x y z) (addrs m negC l) =
      evalList l x y z := by
  induction l with
  | nil => simp [addrs, evalList, Phi]
  | cons a l ih =>
    have h' := Bool.and_eq_true_iff.mp h
    have he : evalList (a::l) x y z = a.value x y z + evalList l x y z :=
      by simp [evalList]
    rw [sum_addrs m posC, sum_addrs m negC, Phi_add, Phi_add,
      mono_phi m x y z a h'.1, mono_phi m x y z a h'.1, he, ← ih h'.2]
    rw [add_sub_add_comm, ← sub_mul, digits_sub, Mono.value]

theorem phi_code (P : Params) (X : ℕ) (x y z : ℝ) :
    Phi (P.n+1) (weights x y z) (slot P.V X) -
    Phi (P.n+1) (weights x y z) (fun _ => 2^(P.aH-1)) =
    pEval P X x y z := by
  have hwgt : hwω P.n (fun _ => 1) (fun k => if k = 0 then x else if k = 1 then y else z) =
      weights x y z := funext fun _ => funext fun _ => by simp [hwω, hw, weights]
  simpa [hwgt, hw, pEval, mul_assoc] using
    Phi_data P X (fun _ => 1) (fun k => if k = 0 then x else if k = 1 then y else z)

end
end T20.Bern

