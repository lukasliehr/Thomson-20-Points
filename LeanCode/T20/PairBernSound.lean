import T20.PairBernCheck
import CAP.Subdivision.BernWeight
import CAP.UniPos.Packed
namespace T20.Pair.Bern
open Polynomial CAP.Bernstein
set_option exponentiation.threshold 1000
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
noncomputable def asPoly (A B D : Nat) (neg : Bool) : List (Nat × Int) → ℕ[X]
  | [] => 0
  | (k,z)::xs => C (mag neg z)*col2 A B D D 13 k + asPoly A B D neg xs

theorem asPoly_eval (A B D : Nat) (neg : Bool) (xs : List (Nat × Int)) (v : Nat) :
    (asPoly A B D neg xs).eval v = mix neg (A+B*v) (D+D*v) xs := by
  induction xs with
  | nil => simp [asPoly,mix]
  | cons p xs ih => rcases p with ⟨k,z⟩; simp [asPoly,mix,col2_eval,ih,mul_assoc]

private theorem termDegrees : ∀ l : Fin 8, (terms l).all (fun p => decide (p.1 ≤ 13)) = true := by decide +kernel
private theorem asPoly_deg (A B D : Nat) (neg : Bool) (xs : List (Nat × Int))
    (h : xs.all (fun p => decide (p.1 ≤ 13)) = true) : (asPoly A B D neg xs).natDegree ≤ 13 := by
  induction xs with
  | nil => simp [asPoly]
  | cons p xs ih =>
    rcases p with ⟨k,z⟩
    have c := Bool.and_eq_true_iff.mp h
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans
      (col2_spec A B D D 13 k (of_decide_eq_true c.1) 0 0).1) (ih c.2))

theorem extract {A B D l j : Nat} {neg : Bool} (hl : l < 8) (hj : j < 14)
    (safe : rep A B D l neg 1 < 2^576) :
    CAP.slot 576 (rep A B D l neg (2^576)) j = (asPoly A B D neg (terms l)).coeff j := by
  let F := asPoly A B D neg (terms l)
  have deg : F.natDegree < 14 := Nat.lt_succ_of_le (asPoly_deg A B D neg _ (termDegrees ⟨l,hl⟩))
  have bound : F.eval 1 < 2^576 := by simpa only [F,asPoly_eval,rep] using safe
  change CAP.slot 576 (mix neg _ _ _) j = F.coeff j
  rw [← asPoly_eval A B D neg (terms l) (2^576)]
  exact (congrArg (fun q => CAP.slot 576 q j) (CAP.UniPos.eval_two_pow 576 14 F deg)).trans
    (CAP.slot_packSum 576 14 F.coeff (fun i _ => (CAP.UniPos.coeff_le_eval_one F i).trans_lt bound) j hj)
noncomputable def num (A B D l j : Nat) : Int :=
  ((asPoly A B D false (terms l)).coeff j : Int) - ((asPoly A B D true (terms l)).coeff j : Int)
noncomputable def den (A B D j : Nat) : Int := ((asPoly A B D false (terms 7)).coeff j : Int)

def ExactFloor (q n b : Int) : Prop := 0<b ∧ q*b ≤ 2^26*n ∧ 2^26*n < (q+1)*b

private theorem rounded_to_floor {q n b N B : Int} (en : n=N) (eb : b=B)
    (ok : rounded q n b = true) : ExactFloor q N B := by
  subst N; subst B
  simpa only [rounded, ExactFloor, Bool.and_eq_true_iff, decide_eq_true_eq] using ok

structure WordReceipt (A B D l j : Nat) (q : Int) : Prop where
  denSafe : rep A B D 7 false 1 < 2^576
  posSafe : rep A B D l false 1 < 2^576
  negSafe : rep A B D l true 1 < 2^576
  sign : rounded q (ndigit (rep A B D l false (2^576)) (rep A B D l true (2^576)) j)
    ((CAP.slot 576 (rep A B D 7 false (2^576)) j:Nat):Int) = true

private theorem decoded_difference {p p' m m' : Nat} (hp : p=p') (hm : m=m') :
    (p:Int)-(m:Int)=(p':Int)-(m':Int) := by rw [hp,hm]

private theorem wordReceipt_sound {A B D l j : Nat} {q : Int} (hl : l<7) (hj : j<14)
    (h : WordReceipt A B D l j q) : ExactFloor q (num A B D l j) (den A B D j) :=
  rounded_to_floor
    (decoded_difference
      (extract (A:=A) (B:=B) (D:=D) (l:=l) (j:=j) (neg:=false) (Nat.lt_trans hl (by decide)) hj h.posSafe)
      (extract (A:=A) (B:=B) (D:=D) (l:=l) (j:=j) (neg:=true) (Nat.lt_trans hl (by decide)) hj h.negSafe))
    (congrArg (fun x : Nat => (x:Int))
      (extract (A:=A) (B:=B) (D:=D) (l:=7) (j:=j) (neg:=false) (by decide) hj h.denSafe)) h.sign

private theorem force_test (p : Nat) (f : Nat → Bool) (h : CAP.frcN p f = true) : f p = true := h

private theorem segment_fields (bound dn : Nat) (chk : Nat → Nat → Bool)
    (ok : ((bound < 2^576) && CAP.frcN dn (fun v => allFrom (chk v) 7 0)) = true) :
    bound < 2^576 ∧ ∀ l < 7, chk dn l = true := by
  have c := Bool.and_eq_true_iff.mp ok
  have t := force_test dn (fun v => allFrom (chk v) 7 0) c.2
  exact ⟨of_decide_eq_true c.1,fun l hl => @from_all (chk dn) 7 0 t l (Nat.zero_le _) (by simpa using hl)⟩

private theorem column_fields (bp bm P M col k dn : Nat)
    (ok : ((bp < 2^576) && ((bm < 2^576) && CAP.frcN P (fun p => CAP.frcN M (fun m =>
      CAP.frcN col (fun c => allFrom (fun j => rounded (qdigit c k j) (ndigit p m j) (CAP.slot 576 dn j)) 14 0))))) = true) :
    bp < 2^576 ∧ bm < 2^576 ∧ ∀ j < 14, rounded (qdigit col k j) (ndigit P M j) (CAP.slot 576 dn j) = true := by
  let test (p m c : Nat) := fun j => rounded (qdigit c k j) (ndigit p m j) (CAP.slot 576 dn j)
  have c := Bool.and_eq_true_iff.mp ok
  have e := Bool.and_eq_true_iff.mp c.2
  have f := force_test P (fun p => CAP.frcN M (fun m => CAP.frcN col (fun q => allFrom (test p m q) 14 0))) e.2
  have g := force_test M (fun m => CAP.frcN col (fun q => allFrom (test P m q) 14 0)) f
  have t := force_test col (fun q => allFrom (test P M q) 14 0) g
  exact ⟨of_decide_eq_true c.1,of_decide_eq_true e.1,fun j hj => @from_all (test P M col) 14 0 t j (Nat.zero_le _) (by simpa using hj)⟩

private theorem kernel_receipt {d s k l j : Nat} (hl : l<7) (hj : j<14) (ok : segmentCheck d s k = true) :
    WordReceipt (edge d s k) (edge d s (k+1)) (scale d) l j (qdigit ((T20.Pair.tables d)[7*s+l]!) k j) :=
  let A := edge d s k; let B := edge d s (k+1); let D := scale d
  let dn := rep A B D 7 false (2^576)
  let e := segment_fields (rep A B D 7 false 1) dn (fun v z => columnCheck d s k z v) ok
  let c := column_fields (rep A B D l false 1) (rep A B D l true 1)
    (rep A B D l false (2^576)) (rep A B D l true (2^576))
    ((T20.Pair.tables d)[7*s+l]!) k dn (e.2 l hl)
  ⟨e.1,c.1,c.2.1,c.2.2 j hj⟩

theorem from_segment {d s k l j : Nat} (hl : l<7) (hj : j<14) (ok : segmentCheck d s k = true) :
    let A := edge d s k; let B := edge d s (k+1); let D := scale d
    ExactFloor (qdigit ((T20.Pair.tables d)[7*s+l]!) k j) (num A B D l j) (den A B D j) :=
  @wordReceipt_sound (edge d s k) (edge d s (k+1)) (scale d) l j
    (qdigit ((T20.Pair.tables d)[7*s+l]!) k j) hl hj (@kernel_receipt d s k l j hl hj ok)
end T20.Pair.Bern
