import CAP.Enum.ListSound
import CAP.Core.PackedLemmas
namespace T20.Hull20.Census
inductive HistSet where
  | leaf (v : Nat)
  | cut (k : Nat) (lo hi : HistSet)
def HistSet.contains : HistSet → Nat → Bool
  | .leaf v,k => v == k
  | .cut t l r,k => if k<t then l.contains k else r.contains k
def HistSet.every (f : Nat → Bool) : HistSet → Bool
  | .leaf v => f v
  | .cut _ l r => every f l && every f r
theorem HistSet.sound {t : HistSet} {p : Nat → Bool} (hp : t.every p = true) {k} (hk : t.contains k = true) : p k = true := by
  induction t with
  | leaf v => have h : v = k := eq_of_beq hk; subst k; exact hp
  | cut v l r il ir =>
    change (if k<v then l.contains k else r.contains k) = true at hk
    change (l.every p && r.every p) = true at hp
    rcases Bool.and_eq_true_iff.mp hp with ⟨hl,hr⟩
    split at hk
    · exact il hl hk
    · exact ir hr hk

def degUnit (d : Nat) := 2^(5*(d-4))
def multiplicity (h d : Nat) := h / degUnit d % 32
noncomputable def takeDeg (h lo n : Nat) (f : Nat → Nat → Bool) : Bool :=
  CAP.Enum.allBelow (fun d => if lo ≤ d ∧ multiplicity h d ≠ 0 then f d (h-degUnit d) else true) n
theorem takeDeg_at {h lo n d : Nat} {f : Nat → Nat → Bool} (ok : takeDeg h lo n f = true) (hd : d<n)
    (hl : lo ≤ d) (hm : multiplicity h d ≠ 0) : f d (h-degUnit d) = true := by
  simpa [hl,hm] using (CAP.Enum.allBelow_iff _ _).mp ok d hd

noncomputable def backTest (n : Nat) (keep : Nat → Bool) (h : Nat) := takeDeg h 4 n fun x a => takeDeg a x n fun y b =>
  if x+y-4<n-1 then takeDeg b 5 n fun s c => takeDeg c s n fun t e =>
    let parent := e+degUnit (s-1)+degUnit (t-1)+degUnit (x+y-4)
    if multiplicity parent (n-1)=0 then keep parent else true
  else true

theorem backTest_sound {n h x y s t : Nat} {keep : Nat → Bool} (ok : backTest n keep h = true)
    (xx : 4≤x ∧ x<n ∧ multiplicity h x ≠ 0) (yy : x≤y ∧ y<n ∧ multiplicity (h-degUnit x) y ≠ 0)
    (ss : 5≤s ∧ s<n ∧ multiplicity (h-degUnit x-degUnit y) s ≠ 0)
    (tt : s≤t ∧ t<n ∧ multiplicity (h-degUnit x-degUnit y-degUnit s) t ≠ 0)
    (merged : x+y-4<n-1) :
    let parent := h-degUnit x-degUnit y-degUnit s-degUnit t+degUnit (s-1)+degUnit (t-1)+degUnit (x+y-4)
    multiplicity parent (n-1)=0 → keep parent = true := by
  intro parent maxDeg
  have hx := takeDeg_at ok xx.2.1 xx.1 xx.2.2
  have hy := takeDeg_at hx yy.2.1 yy.1 yy.2.2
  simp only [if_pos merged] at hy
  have hs := takeDeg_at hy ss.2.1 ss.1 ss.2.2
  have ht := takeDeg_at hs tt.2.1 tt.1 tt.2.2
  change (if multiplicity parent (n-1)=0 then keep parent else true) = true at ht
  rw [if_pos maxDeg] at ht
  exact ht
end T20.Hull20.Census
