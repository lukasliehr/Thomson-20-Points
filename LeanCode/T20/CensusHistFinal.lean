import T20.CensusHistReduction
namespace T20.Hull20.Census
open Finset
noncomputable section
def countDegree (G : AdjTable) (k : Nat) := ((support G).filter fun i => degree G i = k).card

theorem four_degrees {G : AdjTable} (bounds : ∀ i ∈ support G, 4 ≤ degree G i ∧ degree G i ≤ 7)
    (f : Nat → Nat) : (∑ i ∈ support G, f (degree G i)) =
    f 4 * countDegree G 4 + f 5 * countDegree G 5 + f 6 * countDegree G 6 + f 7 * countDegree G 7 := by
  classical
  have e (i) (hi : i ∈ support G) : f (degree G i) =
      (if degree G i = 4 then f 4 else 0)+(if degree G i = 5 then f 5 else 0)+
      (if degree G i = 6 then f 6 else 0)+(if degree G i = 7 then f 7 else 0) := by
    obtain ⟨a,b⟩ := bounds i hi
    interval_cases degree G i <;> simp_all
  rw [Finset.sum_congr rfl e]
  simp only [Finset.sum_add_distrib,countDegree,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,Nat.mul_comm,Nat.cast_id]

theorem final_histogram (a b c d : Nat) (sz : a+b+c+d=20) (edge : 4*a+5*b+6*c+7*d=108)
    (limit : a+d ≤ 5) : histAllowed 20 (a+32*b+1024*c+32768*d) = true := by
  have ha : a ≤ 5 := by omega
  have hd : d ≤ 5 := by omega
  have hc : c = 8+a-2*d := by omega
  have hb : b = 20-a-c-d := by omega
  subst b
  subst c
  interval_cases a <;> interval_cases d <;> first | omega | decide +kernel

theorem final_allowed {G : AdjTable} (bounds : ∀ i ∈ support G, 4 ≤ degree G i ∧ degree G i ≤ 7)
    (sz : (support G).card = 20) (edges : ∑ i ∈ support G, degree G i = 108)
    (limit : countDegree G 4 + countDegree G 7 ≤ 5) : histAllowed 20 (histogram G) = true := by
  have v := four_degrees bounds (fun _ => 1)
  have e := four_degrees bounds id
  simp only [sum_const,nsmul_eq_mul,mul_one,one_mul,sz] at v
  simp only [id_eq,edges] at e
  have h := four_degrees bounds degUnit
  change histAllowed 20 (∑ i ∈ support G, degUnit (degree G i)) = true
  rw [h]
  simpa [degUnit] using final_histogram _ _ _ _ v.symm e.symm limit
end
end T20.Hull20.Census
