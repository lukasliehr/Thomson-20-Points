import T20.FacePlanData
import T20.FaceOctants
namespace T20.FacePlan
open FaceTile Routing
noncomputable section
private theorem frcE {α} (x : Nat) (F : Nat → α) : CAP.frcN x F=F x := rfl
def fixedCuts {α} (c : Cuts) (k : Cuts → α) :=
  CAP.frcN (c.low 0) fun a => CAP.frcN (c.low 1) fun b => CAP.frcN (c.low 2) fun d =>
  CAP.frcN (c.high 0) fun A => CAP.frcN (c.high 1) fun B => CAP.frcN (c.high 2) fun D =>
    k ⟨![a,b,d],![A,B,D]⟩
theorem fixed_eq {α} (c : Cuts) (k : Cuts → α) : fixedCuts c k=k c := by
  simp only [fixedCuts,frcE];congr 1
  cases c with | mk lo hi =>
    congr 1 <;> funext q <;> fin_cases q <;> rfl
def blank (x : Nat) (o : Fin 8) := x &&& octMask o == 0
def fastChild (x : Nat) (o : Fin 8) := if blank x o then 0 else childMask x o
theorem child_bounded (x : Nat) (o : Fin 8) : childMask x o<2^512 := by
  rw [childMask,packed4_eq]
  exact CAP.packSum_lt 128 4 _ (fun k _ => clone_bound 64 _ (by
    unfold plane;rw [packed4_eq];apply CAP.packSum_lt;intro y _
    apply clone_bound
    have b : ∀ c : Fin 16,spreadFour c.val<2^8 := by decide +kernel
    exact b ⟨nibble x o k y,CAP.slot_lt ..⟩))
theorem fastChild_eq (x : Nat) (o : Fin 8) : fastChild x o=childMask x o := by
  unfold fastChild;split
  · rename_i isEmpty;have z := beq_iff_eq.mp isEmpty
    symm;apply Nat.eq_of_testBit_eq; intro j
    by_cases lt : j<512
    · let q : Lane := ⟨j,lt⟩
      have t := congrArg (fun a : Nat => a.testBit (parentLane o q).val) z
      rw [Nat.testBit_and,allIn o q,Bool.and_true] at t
      exact (childMask_bit x o q).trans (by simpa using t)
    · simp only [Nat.zero_testBit]; exact Nat.testBit_lt_two_pow ((child_bounded x o).trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt lt)))
  · rfl

def allBits : Nat := (1 <<< 512)-1
private theorem bBound (a : Axis) (q : Bin) : bits a q < 2^512 := by
  have all : ∀ (a : Axis) (q : Bin),bits a q<2^512 := by decide +kernel
  exact all a q
private theorem filled (c : Cuts) (n : Nat) (t : Position) (a : Axis)
    (l : axisOK c n t a 0=true) (h : axisOK c n t a 7=true) :
    allowedAxis c n t a = allBits := by
  have good (q : Bin) : axisOK c n t a q=true := by
    have lo := (of_decide_eq_true l).1
    have hi := (of_decide_eq_true h).2
    apply decide_eq_true
    refine ⟨lo.trans_le (Nat.mul_le_mul_right _ (by omega)),lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hi⟩
  have full : ∀ (a : Axis),rangeOr (fun i => bits a (Fin.ofNat 8 i)) 8=allBits := by decide +kernel
  simpa only [allowedAxis,good,if_true] using full a
def quickAxis (c : Cuts) (n : Nat) (t : Position) (a : Axis) :=
  if axisOK c n t a 0 && axisOK c n t a 7 then allBits else allowedAxis c n t a
private theorem quick_eq (c n t a) : quickAxis c n t a=allowedAxis c n t a := by
  unfold quickAxis;split
  · rename_i yes;have h:=Bool.and_eq_true_iff.mp yes;exact (filled _ _ _ _ h.1 h.2).symm
  · rfl
def fastAllow (v : Nat) (c : Cuts) (n : Nat) (t : Position) :=
  v &&& quickAxis c n t 0 &&& quickAxis c n t 1 &&& quickAxis c n t 2
theorem allow_eq (v c n t) : fastAllow v c n t=allowed v c n t := by simp only [fastAllow,allowed,quick_eq]

def walkFast (x : Input) (cuts : Cuts) : Nat → Nat → Position → Nat → Bool
  | 0,d,p,need => if need=0 then true else
    CAP.frcN (fastAllow (x.valid d p) cuts (8 <<< d) p &&& need) fun req =>
      req==0 || (req &&& (x.tile d p).priceMask == req)
  | fuel+1,d,p,need => if need=0 then true else
    CAP.frcN (fastAllow (x.valid d p) cuts (8 <<< d) p &&& need) fun actual =>
    actual==0 || CAP.frcN ((x.tile d p).splitMask &&& actual) fun split =>
        (actual &&& ((x.tile d p).priceMask ||| split) == actual) &&
        (split==0 || CAP.Enum.allBelow (fun o => let c := Fin.ofNat 8 o
          CAP.frcN (fastChild split c) (fun n => walkFast x cuts fuel (d+1) (nextPos p c) n)) 8)
theorem walk_eq (x c) (fuel d t need) : walkFast x c fuel d t need = walk x c fuel d t need := by
  induction fuel generalizing d t need with
  | zero =>
    simp only [walkFast,walk,frcE,allow_eq];split <;> try rfl
    generalize allowed (x.valid d t) c (8 <<< d) t &&& need = u
    by_cases e : u=0 <;> simp [e]
  | succ n ih =>
    simp only [walkFast,walk,frcE,allow_eq,fastChild_eq,ih];split <;> try rfl
    generalize allowed (x.valid d t) c (8 <<< d) t &&& need = u
    by_cases e : u=0 <;> simp [e]

def passFast (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) :=
  CAP.frcN (faceRecord p i f) fun raw => CAP.frcN (directory p i f) fun dir =>
    fixedCuts (bounds b p i f) (fun cuts => walkFast (inputs raw dir) cuts (depthFor (bytes p.source.address (126*i+16) 1)) 0 rootPos allCells)
theorem passFast_eq (b p i f) : passFast b p i f=pass b p i f := by simp only [passFast,pass,frcE,fixed_eq,walk_eq]
#print axioms passFast_eq
end
end T20.FacePlan
