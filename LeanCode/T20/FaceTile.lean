import T20.FaceMask
import T20.FaceDual
namespace T20.FaceTile
set_option maxRecDepth 20000
open Finset
noncomputable section
abbrev Axis := Fin 3
abbrev Corner := Fin 8
abbrev Angle := Fin 12
abbrev Lane := Fin 512
abbrev Bin := Fin 8
def unit : Int := (CAP.ones 96 512:ℤ)
def basis (j : Lane) : ℤ := 2^(96*j.val)
def represents (word : Int) (values : Lane → ℤ) := word = ∑ j,values j*basis j

private theorem addR {u v : ℤ} {a b : Lane → ℤ} (p : represents u a) (q : represents v b) : represents (u+v) (fun j => a j+b j) := by simp only [represents,add_mul,sum_add_distrib] at *; rw [p,q]
private theorem subR {u v : ℤ} {a b : Lane → ℤ} (p : represents u a) (q : represents v b) : represents (u-v) (fun j => a j-b j) := by simp only [represents,sub_mul,sum_sub_distrib] at *; rw [p,q]
private theorem smulR (s : ℤ) {u : ℤ} {a : Lane → ℤ} (p : represents u a) : represents (s*u) (fun j => s*a j) := by
  unfold represents at *; rw [p,mul_sum]; exact sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
private theorem sumR {n : Nat} (u : Fin n → ℤ) (a : Fin n → Lane → ℤ) (p : ∀ i,represents (u i) (a i)) :
    represents (∑ i,u i) (fun j => ∑ i,a i j) := by
  unfold represents at *; simp_rw [p,sum_mul]; exact sum_comm
theorem oneR : represents unit (fun _ => 1) := by
  have h := congrArg (fun v : Nat => (v:Int)) (CAP.ones_eq 96 512 (by decide))
  unfold represents basis
  rw [Fin.sum_univ_eq_sum_range (fun j => (1:ℤ)*2^(96*j))]
  simpa only [unit,CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,one_mul] using h

structure Raw where
  anglePos : Corner → Axis → ℤ
  angleNeg : Corner → Axis → ℤ
  chord : Corner → Angle → ℤ
  support : Corner → ℤ
  indicator : Axis → Bin → ℤ
structure Row where
  anglePos : Corner → Axis → Lane → ℤ
  angleNeg : Corner → Axis → Lane → ℤ
  chord : Corner → Angle → Lane → ℤ
  support : Corner → Lane → ℤ
  coord : Lane → Axis → Bin
structure Source (p : Raw) (r : Row) : Prop where
  pos : ∀ c a,represents (p.anglePos c a) (r.anglePos c a)
  neg : ∀ c a,represents (p.angleNeg c a) (r.angleNeg c a)
  chord : ∀ c a,represents (p.chord c a) (r.chord c a)
  support : ∀ c,represents (p.support c) (r.support c)
  indicator : ∀ a q,represents (p.indicator a q) (fun j => if r.coord j a=q then 1 else 0)
structure Face where
  mu : Axis → ℤ
  lam : Angle → ℤ
  line : Axis → Bin → Bool → ℤ
  threshold : ℤ

def base (f : Face) (p : Raw) (c : Corner) :=
  16384*((∑ a,∑ q, f.line a q (c.val.testBit a.val)*p.indicator a q)-f.threshold*unit)+
  (∑ a,f.mu a*(if 0<f.mu a then p.anglePos c a else p.angleNeg c a))+∑ k,f.lam k*p.chord c k

def residual (f : Face) (r : Row) (c : Corner) (j : Lane) :=
  16384*((∑ a,f.line a (r.coord j a) (c.val.testBit a.val))-f.threshold)+
    (∑ a,f.mu a*(if 0<f.mu a then r.anglePos c a j else r.angleNeg c a j))+∑ k,f.lam k*r.chord c k j

theorem base_rep (f : Face) (p : Raw) (r : Row) (src : Source p r) (c : Corner) :
    represents (base f p c) (residual f r c) := by
  have ax a : represents (∑ q,f.line a q (c.val.testBit a.val)*p.indicator a q)
      (fun j => f.line a (r.coord j a) (c.val.testBit a.val)) := by
    simpa only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true] using
      sumR _ _ (fun q => smulR (f.line a q (c.val.testBit a.val)) (src.indicator a q))
  have lines := sumR _ _ ax
  have angles a : represents (f.mu a*(if 0<f.mu a then p.anglePos c a else p.angleNeg c a))
      (fun j => f.mu a*(if 0<f.mu a then r.anglePos c a j else r.angleNeg c a j)) := by
    by_cases h : 0<f.mu a
    · simpa only [if_pos h] using smulR (f.mu a) (src.pos c a)
    · simpa only [if_neg h] using smulR (f.mu a) (src.neg c a)
  have fee := smulR f.threshold oneR
  unfold residual
  simpa only [base,residual,mul_one] using addR (addR (smulR 16384 (subR lines fee)) (sumR _ _ angles)) (sumR _ _ (fun k => smulR (f.lam k) (src.chord c k)))

def selected (s : Nat) (j : Lane) := s.testBit (96*j.val)
def checkWord (u : Int) (s : Nat) : Bool := 0≤u && ((u.toNat >>> 88) &&& s == s)
theorem word_lower {u : Int} {g : Lane → Int} {s : Nat} (p : represents u (fun j => g j + 2^88))
    (bounded : ∀ j, |g j| ≤ 2^87) (ok : checkWord u s = true) {j : Lane} (sel : selected s j = true) : 0 ≤ g j := by
  let digits (i : Nat) := (g (Fin.ofNat 512 i)+2^88).toNat
  have pos (i : Lane) : 0 ≤ g i + 2^88 := by have := (abs_le.mp (bounded i)).1; omega
  have hn (i : Nat) (hi : i<512) : digits i < 2^96 := by have := (abs_le.mp (bounded (Fin.ofNat 512 i))).2; change (g (Fin.ofNat 512 i)+2^88).toNat < _; omega
  have eq : CAP.packSum 96 512 digits = u.toNat := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1),p]
    rw [CAP.packSum,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl; intro i _
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,digits,basis,show Fin.ofNat 512 i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt),Int.toNat_of_nonneg (pos i)]
  have test := congrArg (fun x : Nat => x.testBit (96*j.val)) (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2)
  change s.testBit (96*j.val)=true at sel
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,sel,Bool.and_true] at test
  have high : (CAP.slot 96 u.toNat j.val).testBit 88 = true := by
    rw [CAP.slot_eq,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,show decide (88<96)=true by decide,Bool.true_and]; simpa only [Nat.add_comm] using test
  have lb : 2^88 ≤ CAP.slot 96 u.toNat j.val := le_of_not_gt fun h => by exact Bool.false_ne_true ((Nat.testBit_lt_two_pow h).symm.trans high)
  rw [← eq,CAP.slot_packSum 96 512 digits hn j.val j.isLt] at lb
  simp only [digits,show Fin.ofNat 512 j.val=j from Fin.ext (Nat.mod_eq_of_lt j.isLt)] at lb
  omega
structure DataBounds (r : Row) : Prop where
  pos : ∀ c a j,|r.anglePos c a j| ≤ 2^32
  neg : ∀ c a j,|r.angleNeg c a j| ≤ 2^32
  chord : ∀ c k j,|r.chord c k j| ≤ 2^32
  support : ∀ c j,|r.support c j| ≤ 2^32

def small (f : Face) := decide (|f.threshold| ≤ 2^48 ∧ (∀ a, |f.mu a| ≤ 2^26) ∧
    (∀ k, |f.lam k| ≤ 2^26) ∧ ∀ a x v, |f.line a x v| ≤ 2^45)

private theorem absDiff (x y : ℤ) : |x-y| ≤ |x|+|y| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le x (-y)

private theorem bounded_sum {n : Nat} (F : Fin n → ℤ) (v : ℤ) (h : ∀ i, |F i| ≤ v) : |∑ i,F i| ≤ (n:ℤ)*v := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ => h i)

theorem residual_bound (f : Face) (r : Row) (bs : DataBounds r) (h : small f=true) (c : Corner) (j : Lane) :
    |residual f r c j| ≤ 2^65 := by
  obtain ⟨ht,hm,hl,hz⟩ := of_decide_eq_true h
  have lineB := bounded_sum (fun a => f.line a (r.coord j a) (c.val.testBit a.val)) _ (fun a => hz a _ _)
  have aB := bounded_sum (fun a => f.mu a*(if 0<f.mu a then r.anglePos c a j else r.angleNeg c a j)) (2^26*2^32) (fun a => by
    rw [abs_mul]; apply mul_le_mul (hm a) _ (abs_nonneg _) (by positivity)
    split <;> first | exact bs.pos .. | exact bs.neg ..)
  have cB := bounded_sum (fun k => f.lam k*r.chord c k j) (2^26*2^32) (fun k => by
    rw [abs_mul]; exact mul_le_mul (hl k) (bs.chord ..) (abs_nonneg _) (by positivity))
  unfold residual
  calc
    _ ≤ |16384*((∑ a,f.line a (r.coord j a) (c.val.testBit a.val))-f.threshold)| +
        |∑ a,f.mu a*(if 0<f.mu a then r.anglePos c a j else r.angleNeg c a j)| + |∑ k,f.lam k*r.chord c k j| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ _ := by rw [abs_mul]; norm_num at lineB aB cB ⊢; linarith only [lineB,aB,cB,ht,absDiff (∑ a,f.line a (r.coord j a) (c.val.testBit a.val)) f.threshold]

structure Group where
  num : Nat
  den : Nat
  mask : Nat
def validGroup (g : Group) := 0 < g.den && g.den < 2^20 && g.num < 2^45
def groupWord (g : Group) (z support : Int) := 2^88*unit+(g.den:Int)*z-(g.num:Int)*support
def okGroup (g : Group) (f : Face) (p : Raw) := validGroup g && decide (∀ c : Corner,checkWord (groupWord g (base f p c) (p.support c)) g.mask = true)

theorem group_lower (g : Group) (f : Face) (p : Raw) (r : Row) (src : Source p r) (bs : DataBounds r)
    (valid : small f=true) (ok : okGroup g f p = true) (j : Lane) (sel : selected g.mask j = true) (c : Corner) :
    (g.num:ℤ)*r.support c j ≤ (g.den:ℤ)*residual f r c j := by
  obtain ⟨vg,hw⟩ := Bool.and_eq_true_iff.mp ok
  have st := of_decide_eq_true hw c
  obtain ⟨⟨_,hd⟩,hn⟩ : (0<g.den ∧ g.den<2^20) ∧ g.num<2^45 := by simpa only [validGroup,Bool.and_eq_true_iff,decide_eq_true_eq] using vg
  let D (i : Lane) := (g.den:ℤ)*residual f r c i - (g.num:ℤ)*r.support c i
  have rep : represents (groupWord g (base f p c) (p.support c)) (fun i => D i + 2^88) := by
    have d := subR (smulR (g.den:ℤ) (base_rep f p r src c)) (smulR (g.num:ℤ) (src.support c))
    have full := addR d (smulR (2^88) oneR)
    change represents (2^88*unit + (g.den:ℤ)*base f p c-(g.num:ℤ)*p.support c) _
    rw [show 2^88*unit+(g.den:ℤ)*base f p c-(g.num:ℤ)*p.support c = ((g.den:ℤ)*base f p c-(g.num:ℤ)*p.support c)+2^88*unit by ring]
    simpa only [D,mul_one] using full
  have bound (i : Lane) : |D i|≤2^87 := by
    have d : (g.den:ℤ) ≤ 2^20 := by exact_mod_cast hd.le
    have n : (g.num:ℤ) ≤ 2^45 := by exact_mod_cast hn.le
    unfold D
    calc
      _ ≤ |(g.den:ℤ)*residual f r c i|+|(g.num:ℤ)*r.support c i| := absDiff _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
        have ud := mul_le_mul d (residual_bound f r bs valid c i) (abs_nonneg _) (by positivity)
        have un := mul_le_mul n (bs.support c i) (abs_nonneg _) (by positivity)
        linarith only [ud,un]
  exact sub_nonneg.mp (word_lower rep bound st sel)

def value (f : Face) (r : Row) (c : Corner) (j : Lane) : ℝ :=
  (f.threshold:ℝ)+(residual f r c j:ℝ)/16384

theorem checked_mean (g : Group) (f : Face) (p : Raw) (r : Row) (src : Source p r) (bs : DataBounds r)
    (valid : small f=true) (ok : okGroup g f p = true) (j : Lane) (sel : selected g.mask j = true)
    (w : Corner → ℝ) (h0 : ∀ i, 0≤w i) (h1 : ∑ i,w i=1) (hr : 0 ≤ ∑ i,w i*(r.support i j:ℝ)) :
    (f.threshold:ℝ) ≤ ∑ i,w i*value f r i j := by
  have dual : FaceDual.checkWith 0 (fun i => r.support i j) (fun i => residual f r i j) ((g.num:ℤ),(g.den:ℤ)) = true := by
    apply decide_eq_true
    have v : 0<g.den := of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
    refine ⟨by positivity,?_,?_⟩
    · change 0<(g.den:ℤ); exact_mod_cast v
    · intro i; simpa only [sub_zero] using group_lower g f p r src bs valid ok j sel i
  have z := FaceDual.checkWith_sound dual w h0 h1 hr
  rw [Int.cast_zero] at z
  simp only [value,mul_add,sum_add_distrib,←sum_mul,h1,one_mul,← mul_div_assoc,← sum_div]
  linarith only [z]
#print axioms checked_mean
end
end T20.FaceTile
