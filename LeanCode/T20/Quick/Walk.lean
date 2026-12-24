import T20.Independent12.QuickWalk
import T20.Quick.Expand
/-! Coverage walk with one mask expansion per tile.

`QuickWalk` ran an eleven-step network once for each of the eight children.  Here
one pass yields all eight child masks; empty children stop before their position is
computed, and the recursion is a plain `Nat.rec`. -/
namespace T20.Quick.Walk
open T20 T20.FaceTile T20.Routing T20.FacePlan T20.Quick.Expand
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 100000
set_option Elab.async false
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k=k v := rfl

def last (x : Input) (cuts : Cuts) (d : Nat) (p : Position) (need : Nat) : Bool :=
  CAP.frcN (QuickWalk.permitted (x.valid d p) cuts (8 <<< d) p &&& need) fun req =>
    req==0 || (req &&& (x.tile d p).priceMask == req)

def step (x : Input) (cuts : Cuts) (rest : Nat → Position → Nat → Bool) (d : Nat) (p : Position) (need : Nat) : Bool :=
  CAP.frcN (QuickWalk.permitted (x.valid d p) cuts (8 <<< d) p &&& need) fun actual =>
    actual==0 || CAP.frcN ((x.tile d p).splitMask &&& actual) fun split =>
      (actual &&& ((x.tile d p).priceMask ||| split) == actual) &&
      (split==0 || CAP.frcN (expand split) fun X => CAP.Enum.allBelow (fun o =>
        CAP.frcN (child X o) fun n => if n=0 then true else
          CAP.frcN (2*p.x+o/4) fun a => CAP.frcN (2*p.y+(o/2)%2) fun b => CAP.frcN (2*p.z+o%2) fun c =>
            rest (d+1) ⟨a,b,c⟩ n) 8)

def walk (x : Input) (cuts : Cuts) (fuel : Nat) : Nat → Position → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Position → Nat → Bool) (last x cuts) (fun _ rest => step x cuts rest) fuel

private theorem empty (x c) (fuel d p) : walkFast x c fuel d p 0=true := by
  cases fuel <;> simp only [walkFast,if_true]

theorem same (x c) (fuel d p need) : walk x c fuel d p need=walkFast x c fuel d p need := by
  induction fuel generalizing d p need with
  | zero =>
    change last x c d p need=_
    simp only [last,walkFast,QuickWalk.perm_eq,frcE]
    by_cases h : need=0
    · simp only [h,Nat.and_zero,if_true,beq_self_eq_true,Bool.true_or]
    · simp only [if_neg h]
  | succ k ih =>
    change step x c (walk x c k) d p need=_
    simp only [step,walkFast,QuickWalk.perm_eq,frcE,ih]
    by_cases h : need=0
    · simp only [h,Nat.and_zero,if_true,beq_self_eq_true,Bool.true_or]
    simp only [if_neg h]
    congr 3
    apply Bool.eq_iff_iff.mpr
    rw [CAP.Enum.allBelow_iff,CAP.Enum.allBelow_iff]
    refine forall_congr' fun o => forall_congr' fun ho => ?_
    have v : (Fin.ofNat 8 o).val=o := Nat.mod_eq_of_lt ho
    have e := child_eq ((x.tile d p).splitMask &&& (fastAllow (x.valid d p) c (8 <<< d) p &&& need)) (Fin.ofNat 8 o)
    rw [v] at e
    rw [e,fastChild_eq]
    have t : nextPos p (Fin.ofNat 8 o)=⟨2*p.x+o/4,2*p.y+(o/2)%2,2*p.z+o%2⟩ := by
      simp only [nextPos,octAxis,v]
      rfl
    rw [t]
    split
    · rename_i z;rw [z,empty]
    · rfl

def check (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) :=
  CAP.frcN (faceRecord p i f) fun raw => CAP.frcN (directory p i f) fun dir =>
    fixedCuts (bounds b p i f) (fun cuts => walk (inputs raw dir) cuts (depthFor (bytes p.source.address (126*i+16) 1)) 0 rootPos allCells)
theorem check_eq (b p i f) : check b p i f=passFast b p i f := by simp only [check,passFast,same]
theorem accepted (b p i) (h : FaceEnum.all (check b p i)=true) : FaceEnum.all (pass b p i)=true := by
  apply enum_sound; simpa only [show check b p i=passFast b p i from funext (fun f => check_eq b p i f)] using h
#print axioms accepted
end
end T20.Quick.Walk
