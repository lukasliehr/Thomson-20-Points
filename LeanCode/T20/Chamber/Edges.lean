import T20.Chamber.Columns
import T20.SepCap

namespace T20.Chamber.Price
open CaseGeometry Finset
noncomputable section

def threshold (t : Fin 3) : ℚ := ![37/125,21/50,49/100] t
def rate (t : Fin 3) : ℚ := ![17/25,21/25,19/20] t
def lossRate (t : Fin 3) : ℚ := ![7/125,13/250,6/125] t

theorem one_side (t : Fin 3) (p u v : ℝ)
    (hu : (threshold t:ℝ) ≤ u) (hu' : u ≤ 0.778)
    (hv : (threshold t:ℝ) ≤ v) (hv' : v ≤ 0.778) :
    (1-p)*TwoFace.chi p u v ≤ TwoFace.phi (rate t) (lossRate t) p u v := by
  fin_cases t <;> norm_num [threshold,rate,lossRate] at hu hv ⊢
  · exact TwoFace.floor296 p u v hu hu' hv hv'
  · exact TwoFace.floor420 p u v hu hu' hv hv'
  · exact TwoFace.floor490 p u v hu hu' hv hv'

structure Edge where
  i : Label
  j : Label
  k : Label
  l : Label
  a : Fin 3
  b : Fin 3
  table : Nat

def between (i j : Label) := label (min i j) (max i j)
theorem lower {r : Row} {Y : Config} (b : RestrictedBox r Y) {i j : Label} (ne : i≠j) :
    ((gbox r (between i j)).1:ℝ) ≤ product Y i j := by
  have a := (b (between i j)).1
  unfold raw at a
  rcases lt_or_gt_of_ne ne with lt|gt
  · simpa only [between,min_eq_left lt.le,max_eq_right lt.le,consistent i j lt] using a
  · simpa only [between,min_eq_right gt.le,max_eq_left gt.le,consistent j i gt,
      show product Y j i=product Y i j from real_inner_comm ..] using a

namespace Edge

def valid (r : Row) (e : Edge) :=
  e.i < e.j ∧ e.k ≠ e.l ∧ triangle (matrix r) e.i e.j e.k ∧
  triangle (matrix r) e.i e.j e.l ∧
  threshold e.a ≤ (gbox r (between e.i e.k)).1 ∧
  threshold e.a ≤ (gbox r (between e.j e.k)).1 ∧
  threshold e.b ≤ (gbox r (between e.i e.l)).1 ∧
  threshold e.b ≤ (gbox r (between e.j e.l)).1

def weight (e : Edge) (x : ℝ) :=
  ∑ c : Fin 5, (∑ f : Fin 5,(Octa.sdig 64 e.table (5*f.val+c.val):ℝ) / 2^43 *
    TerminalChebyshev.mode f.val x)^2

def price (W : Certificate) (e : Edge) (Y : Config) :=
  e.weight (W.argument Y (label e.i e.j)) *
    (TwoFace.phi (rate e.a) (lossRate e.a) (product Y e.i e.j) (product Y e.i e.k) (product Y e.j e.k) +
     TwoFace.phi (rate e.b) (lossRate e.b) (product Y e.i e.j) (product Y e.i e.l) (product Y e.j e.l))

theorem nonnegative (W : Certificate) {e : Edge} {r : Row} (ok : valid r e)
    {Y : Config} (hy : Eligible r Y) (h : RestrictedBox r Y) : 0 ≤ price W e Y := by
  obtain ⟨ij,kl,x,y,a,b,c,d⟩ := ok
  have top := Separation.cap0778 hy.1 hy.2.1 hy.2.2.2
  have le {i j : Label} (ij : i≠j) {t : Fin 3} (en : threshold t ≤ (gbox r (between i j)).1) :
      (threshold t:ℝ) ≤ product Y i j := (Rat.cast_le.mpr en).trans (lower h ij)
  exact TwoFace.weighted_pair ((top _ _ ij.ne).le.trans (by norm_num))
    (sum_nonneg fun _ _ => sq_nonneg _) (hy.2.2.1.opposite _ _ _ _ kl x y)
    (one_side e.a _ _ _ (le x.2.2.1.symm a) (top _ _ x.2.2.1.symm).le (le x.2.1 b) (top _ _ x.2.1).le)
    (one_side e.b _ _ _ (le y.2.2.1.symm c) (top _ _ y.2.2.1.symm).le (le y.2.1 d) (top _ _ y.2.1).le)

#print axioms nonnegative
end Edge
end
end T20.Chamber.Price
