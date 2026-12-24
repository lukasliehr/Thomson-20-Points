import T20.FaceRateCount
import Mathlib.Tactic.IntervalCases
namespace T20.FaceRate
open Routing Finset
def nr (r : Nat) := bytes r 0 2
def sizeAt (r d : Nat) := if d<4 then bytes r (2+2*d) 2 else 0
def dataPos (r : Nat) : Nat → Nat
  | 0 => 10+16*nr r
  | d+1 => dataPos r d+sizeAt r d
def layerWord (r d : Nat) := bytes r (dataPos r d) (sizeAt r d)
def label (r d j : Nat) := bytes (layerWord r d) j 1
def childIndex (r d j c : Nat) := 8*zeros (layerWord r d) j+c

private theorem frcE {α} (z : Nat) (f : Nat → α) : CAP.frcN z f=f z := rfl
private theorem width (x off len : Nat) : bytes x off len < 2^(8*len) := by
  unfold bytes
  refine Nat.and_le_right.trans_lt ?_
  rw [Nat.shiftLeft_eq,one_mul]
  have := Nat.two_pow_pos (8*len); omega

theorem record_shape {grid len r} (ok : recOK grid len r=true) :
    sizeAt r 0 = 512 ∧ nr r<30 ∧ ∀ d<4,
      sizeAt r (d+1) = 8*zeros (layerWord r d) (sizeAt r d) ∧
      ∀ j<sizeAt r d, label r d j ≤ nr r+2 := by
  simp only [recOK,frcE,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,_⟩,root⟩,_⟩,_⟩,_⟩,l0⟩,l1⟩,l2⟩,l3⟩ := ok
  refine ⟨root,a,?_⟩
  intro d hd
  interval_cases d
  · exact layer_sound a (width _ _ _) l0
  · exact layer_sound a (width _ _ _) l1
  · exact layer_sound a (width _ _ _) l2
  · exact layer_sound a (width _ _ _) l3

private theorem positiveChild {r d j n} (limit : sizeAt r (d+1)=8*zeros (layerWord r d) n)
    (hj : j<n) (split : label r d j=0) (c : Fin 8) : childIndex r d j c < sizeAt r (d+1) := by
  have lo : zeros (layerWord r d) (j+1) ≤ zeros (layerWord r d) n := sum_le_sum_of_subset (range_mono hj)
  have step : zeros (layerWord r d) (j+1) = zeros (layerWord r d) j+1 := by
    unfold zeros; rw [sum_range_succ]; simp only [show bytes (layerWord r d) j 1=0 from split,if_true]
  rw [step] at lo
  rw [limit]; unfold childIndex; omega
inductive Path (r root : Nat) (choice : Nat → Fin 8) : Nat → Nat → Prop where
  | rootAt : Path r root choice 0 root
  | child {d j} : Path r root choice d j → label r d j=0 → Path r root choice (d+1) (childIndex r d j (choice d))

private theorem finish {r root : Nat} {choice : Nat → Fin 8}
    (h : ∀ d<4,sizeAt r (d+1) = 8*zeros (layerWord r d) (sizeAt r d) ∧ ∀ j<sizeAt r d,label r d j ≤ nr r+2)
    (d j : Nat) (hd : d<4) (hj : j<sizeAt r d) (path : Path r root choice d j) :
    ∃ lv k, Path r root choice lv k ∧ lv<4 ∧ k<sizeAt r lv ∧ 0<label r lv k ∧ label r lv k≤nr r+2 := by
  by_cases zero : label r d j=0
  · have ch := positiveChild (h d hd).1 hj zero (choice d)
    have more : d+1<4 := by
      by_contra! notMore
      rw [sizeAt,if_neg (not_lt.mpr notMore)] at ch
      omega
    exact finish h (d+1) _ more ch (path.child zero)
  · exact ⟨d,j,path,hd,hj,Nat.pos_of_ne_zero zero,(h d hd).2 j hj⟩
termination_by 4-d

theorem reaches_terminal {grid len r} (ok : recOK grid len r=true) (root : Fin 512) (choice : Nat → Fin 8) :
    ∃ lv k, Path r root.val choice lv k ∧ lv<4 ∧ k<sizeAt r lv ∧ 0<label r lv k ∧ label r lv k≤nr r+2 := by
  have shape := record_shape ok
  exact finish shape.2.2 0 root (by decide) (by rw [shape.1]; exact root.isLt) .rootAt
#print axioms reaches_terminal
end T20.FaceRate
