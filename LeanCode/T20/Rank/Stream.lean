import T20.Rank.Data
import T20.FaceCutDomains
import T20.TerminalDomainData
import CAP.Enum.ListSound
namespace T20.Rank
open Routing FaceQueue CAP
noncomputable section
def rawEntry (f : Fin 5) (j : Nat) := bytes (eventBank f) (117*j) 117
def cursor (w : Nat) := bytes w 0 4
def code (w : Nat) := bytes w 4 1
def axis (w : Nat) := bytes w 5 1
def arg (w : Nat) := bytes w 6 1
def extra (w : Nat) := bytes w 7 1
def box (w : Nat) := bytes w 9 108
def next (w : Nat) := cursor w + (if code w=80 then 3811 else if code w=66 then 3 else 3809)
def source (f : Fin 5) (j : Nat) := let w := rawEntry f j; cursor w + (if code w=80 then 3 else 1)
def level (w : Nat) := if code w=72 then 128 else 64
def priced (w : Nat) := code w=80 ∨ code w=76 ∨ code w=72
def domain (w : Nat) := if code w=80 then put (box w) (2*axis w+arg w) (extra w) else box w
def factor (f : Fin 5) (event field : ℕ) : ℤ :=
  let v := bytes (stream f) (source f event+4*field) 4
  if v<2^31 then v else (v:ℤ)-2^32

def sourceOK (f : Fin 5) (j : Nat) : Bool :=
  frcN (rawEntry f j) fun w => frcN (cursor w) fun p => frcN (code w) fun t =>
  let z := stream f
  (if j=0 then p == (if f.val<2 then 34 else 0) else p == next (rawEntry f (j-1))) &&
  next w ≤ lengths f && (if j+1=eventCount f then next w == lengths f else true) &&
  if f.val<2 then t==80 && bytes z p 1 == axis w && bytes z (p+1) 1 == arg w && bytes z (p+2) 1 == extra w &&
    axis w<54 && arg w<2 && bytes (box w) (2*axis w) 1 < extra w && extra w < bytes (box w) (2*axis w+1) 1
  else t == bytes z p 1 &&
    if t=66 then axis w == bytes z (p+1) 1 && arg w == bytes z (p+2) 1 &&
      axis w<54 && bytes (box w) (2*axis w) 1 < arg w && arg w < bytes (box w) (2*axis w+1) 1
    else t==72 || t==76 || t==79

/-- The byte span in the original file supplies all 952 signed words of every priced comparison. -/
def BoundRequest (f : Fin 5) (j : Nat) : Prop :=
  j < eventCount f ∧ sourceOK f j = true ∧ priced (rawEntry f j) ∧ source f j + 3808 ≤ lengths f

private theorem forceN {α} (z) (fn : Nat → α) : frcN z fn = fn z := rfl
theorem request_bound {f : Fin 5} {j : Nat} (hj : j<eventCount f) (ok : sourceOK f j=true)
    (p : priced (rawEntry f j)) : BoundRequest f j := by
  refine ⟨hj,ok,p,?_⟩
  simp only [sourceOK,forceN,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bound := ok.1.1.2
  unfold source next at *
  rcases p with hp|hp|hp <;> simp [hp] at bound ⊢ <;> omega
def group (f : Fin 5) (i n : Nat) := CAP.Enum.allBelow (fun j => sourceOK f (i+j)) n

theorem checkedGroup {f : Fin 5} {i n j : Nat} (h : group f i n=true) (hj : i≤j) (hn : j < i+n) : sourceOK f j=true := by
  have eq : i+(j-i)=j := by omega
  exact eq ▸ (CAP.Enum.allBelow_iff _ _).mp h (j-i) (by omega)
end
end T20.Rank
