import T20.FaceLaneMasks
import CAP.Enum.ListSound
namespace T20.FacePlan
open FaceTile
noncomputable section
structure Cuts where
  low : Axis → Nat
  high : Axis → Nat
def origin (t : Position) (a : Axis) := if a=0 then t.x else if a=1 then t.y else t.z
def axisOK (c : Cuts) (n : Nat) (t : Position) (a : Axis) (q : Bin) :=
  let x := 8*origin t a+q.val
  decide (max 2 (c.low a)<(x+1)*(64/n) ∧ x*(64/n)<c.high a)
def rangeOr (F : Nat → Nat) : Nat → Nat | 0 => 0 | n+1 => rangeOr F n ||| F n
def allowedAxis (c : Cuts) (n : Nat) (t : Position) (a : Axis) :=
  rangeOr (fun i => let q := Fin.ofNat 8 i; if axisOK c n t a q then bits a q else 0) 8
def allowed (valid : Nat) (c : Cuts) (n : Nat) (t : Position) :=
  valid &&& allowedAxis c n t 0 &&& allowedAxis c n t 1 &&& allowedAxis c n t 2

private theorem orBit (F : Nat → Nat) (n j : Nat) : (rangeOr F n).testBit j=true ↔ ∃ i<n,(F i).testBit j=true := by
  induction n with
  | zero => simp [rangeOr]
  | succ n ih =>
    rw [rangeOr,Nat.testBit_or,Bool.or_eq_true_iff,ih]
    constructor
    · rintro (⟨i,hi,p⟩|p)
      · exact ⟨i,by omega,p⟩
      · exact ⟨n,by omega,p⟩
    · rintro ⟨i,hi,p⟩
      by_cases eq : i=n
      · exact Or.inr (eq ▸ p)
      · exact Or.inl ⟨i,by omega,p⟩
theorem allowed_at (v : Nat) (c : Cuts) (n : Nat) (t : Position) (j : Lane) :
    (allowed v c n t).testBit j.val=true ↔ v.testBit j.val=true ∧ ∀ a,axisOK c n t a (index j a)=true := by
  have one (a : Axis) : (allowedAxis c n t a).testBit j.val=true ↔ axisOK c n t a (index j a)=true := by
    rw [allowedAxis,orBit]; constructor
    · rintro ⟨i,hi,h⟩
      dsimp only at h; split at h
      · rename_i yes; have eq := of_decide_eq_true ((bits_at _ _ _).symm.trans h)
        exact eq.symm ▸ yes
      · simp at h
    · intro yes
      let q := index j a
      have e : Fin.ofNat 8 q.val=q := Fin.ext (Nat.mod_eq_of_lt q.isLt)
      exact ⟨q.val,q.isLt,by dsimp only; rw [e,if_pos yes,bits_at,decide_eq_true rfl]⟩
  simp only [allowed,Nat.testBit_and,Bool.and_eq_true_iff,one,and_assoc]
  constructor
  · rintro ⟨v,a,b,d⟩; refine ⟨v,?_⟩; intro z; fin_cases z <;> assumption
  · rintro ⟨v,h⟩;exact ⟨v,h 0,h 1,h 2⟩
def nextPos (p : Position) (o : Fin 8) : Position :=
  ⟨2*p.x+octAxis o 0,2*p.y+octAxis o 1,2*p.z+octAxis o 2⟩
structure Tile where
  splitMask : Nat
  priceMask : Nat
structure Input where
  tile : Nat → Position → Tile
  valid : Nat → Position → Nat

def smartOr (a b : Nat) := a ||| b
def walk (x : Input) (cuts : Cuts) : Nat → Nat → Position → Nat → Bool
  | 0,d,p,need =>
    if need=0 then true else CAP.frcN (allowed (x.valid d p) cuts (8 <<< d) p &&& need) fun actual =>
      let q := x.tile d p
      actual &&& q.priceMask == actual
  | fuel+1,d,p,need =>
    if need=0 then true else CAP.frcN (allowed (x.valid d p) cuts (8 <<< d) p &&& need) fun actual =>
      let q := x.tile d p
      CAP.frcN (q.splitMask &&& actual) fun split =>
        (actual &&& (q.priceMask ||| split) == actual) &&
        (split==0 || CAP.Enum.allBelow (fun o => let c := Fin.ofNat 8 o
          walk x cuts fuel (d+1) (nextPos p c) (childMask split c)) 8)
end
end T20.FacePlan
