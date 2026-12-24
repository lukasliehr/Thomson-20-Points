import T20.FaceTileRaw
import T20.PairUnit
open Finset
namespace T20.FaceTile
noncomputable section
def run (f : Face) (p : Raw) (groups : List Group) :=
  small f && groups.all validGroup && decide (∀ c : Corner,
    Pair.forceInt (base f p c) (fun z => groups.all fun g => checkWord (groupWord g z (p.support c)) g.mask) = true)
theorem mean_of_run (f : Face) (l : Layer) (t : Position) (u : Payload) (s : Stripes) (groups : List Group)
    (hc : Columns u (original l t)) (hs : StripeValues s) (pass : run f (decode u s) groups = true)
    (g : Group) (hg : g∈groups) (j : Lane) (sel : selected g.mask j = true)
    (w : Corner → ℝ) (h0 : ∀ i,0≤w i) (h1 : ∑ i,w i=1) (support : 0 ≤ ∑ i,w i*((original l t).support i j:ℝ)) :
    (f.threshold:ℝ) ≤ ∑ i,w i*value f (original l t) i j := by
  obtain ⟨⟨valid,vg⟩,pc⟩ := (show (small f=true ∧ groups.all validGroup=true) ∧ _ from by simpa only [run,Bool.and_eq_true_iff] using pass)
  refine checked_mean g f _ _ (decoded l t u s hc hs) (data_bounds l t) valid ?_ j sel w h0 h1 support
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mp vg g hg,decide_eq_true ?_⟩
  intro c
  have each := of_decide_eq_true pc c
  rw [Pair.forceInt_eq] at each
  exact List.all_eq_true.mp each g hg

def unsignedLine (word : Nat) (x : Nat) := FacePilot.signed word 64 x
def faceFromWords (m rawLen lineWord : Nat) (threshold : Int) (level : Nat) (t : Position) : Face where
  mu a := unsignedLine m a.val
  lam k := unsignedLine m (3+k.val)
  line a q hi := let origin := if a=0 then t.x else if a=1 then t.y else t.z
                 unsignedLine lineWord (2*(a.val*rawLen+(level-8)+8*origin+q.val)+hi.toNat)
  threshold := threshold
#print axioms mean_of_run
end
end T20.FaceTile
