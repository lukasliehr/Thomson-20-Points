import T20.FacePlanData
import T20.FaceRootCap
import T20.FaceTilePhysical
namespace T20.FaceSparse
open Routing FaceTile FacePlan
noncomputable section
structure Page where
  plan : FacePlan.Page
  graph : FaceGraph.Bank
  affineOffsets : Nat
  affines : Nat
def leafStart (p : Page) (i : Nat) := bytes p.affineOffsets (4*i) 4
def leafLines (p : Page) (i : Nat) := bytes p.affines (leafStart p i) (leafStart p (i+1)-leafStart p i)
def seed (p : Page) (i : Nat) := FaceRoot.atSeed p.graph ⟨p.plan.source,0,0,0⟩ i
def fee (p : Page) (i : Nat) (f : Fin 36) := FaceQueue.signed64 (bytes p.plan.source.book (1824*i+8*(192+f.val)) 8)
def endpoint (s : Seed) (w : Nat) (f : Fin 36) (a : Axis) (n x : Nat) (b : Bool) :=
  FaceQueue.signed64 (bytes w (8*(2*((2*edgeId s f a+sign s f a)*(2*s.grid-8)+(n-8)+x)+b.toNat)) 8)
def physicalFace (s : Seed) (w : Nat) (bound : Int) (f : Fin 36) (n : Nat) (t : Position) : Face where
  mu a := weight s (500+third s f a)
  lam k := weight s (736+4*edgeId s f (k.val/4)+k.val%4)
  line a q b := endpoint s w f a n (8*origin t a+q.val) b
  threshold := bound

def dictionary (data code bits : Nat) : Compact :=
  if code=2 then ⟨0,1,bits⟩ else ⟨bytes data (3+16*(code-3)) 8,bytes data (11+16*(code-3)) 8,bits⟩
def localRates (data off : Nat) : List Compact :=
  (List.range (nGroups data off)).filterMap fun j =>
    let code := tag data off j
    if code<2 then none else some (dictionary data code (maskAt data off j))
private theorem or_mem {F : Nat → Nat} {n j} (ok : (rangeOr F n).testBit j=true) : ∃ k<n,(F k).testBit j=true := by
  induction n with
  | zero => simp [rangeOr] at ok
  | succ n ih =>
    rw [rangeOr,Nat.testBit_or,Bool.or_eq_true_iff] at ok
    rcases ok with v|v
    · obtain ⟨k,h,q⟩ := ih v;exact ⟨k,by omega,q⟩
    · exact ⟨n,by omega,v⟩
theorem group_at {data dir d t j} (h : (unpack data dir d t).priceMask.testBit j=true) :
    ∃ g ∈ localRates data (tileOffset dir d t),g.bits.testBit j=true := by
  unfold unpack at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨k,lim,q⟩ := or_mem h
    split at q
    · rename_i c
      let off := tileOffset dir d t
      let code := tag data off k
      let bits := maskAt data off k
      refine ⟨dictionary data code bits,List.mem_filterMap.mpr ⟨k,List.mem_range.mpr lim,?_⟩,?_⟩
      · exact if_neg (not_lt.mpr c)
      · unfold dictionary;split <;> exact q
    · simp at q

def selectedRun (f : Face) (u : Payload) (gs : List Compact) := FaceRoot.packGroups gs fun groups =>
  FaceEnum.packedRun f (decode u stripes) groups
theorem real_price {F : Face} {u : Payload} {l : Layer} {t : Position} (cols : Columns u (original l t)) {gs : List Compact}
    (ok : selectedRun F u gs=true) {g : Compact} (member : g∈gs) (j : Lane) (sel : g.bits.testBit j.val=true)
    (w : Corner → ℝ) (h0 : ∀ c,0≤w c) (h1 : ∑ c,w c=1)
    (support : 0≤∑ c,w c*((original l t).support c j:ℝ))
    (θ : Axis → ℝ) (χ : Angle → ℝ)
    (lo : ∀ a, FaceCell.mean w (fun c => (readN l t j c a.val:ℝ))-(readE l t j (1+a.val):ℝ) ≤ θ a)
    (hi : ∀ a, θ a ≤ FaceCell.mean w (fun c => (readN l t j c a.val:ℝ))+(readE l t j (4+a.val):ℝ))
    (upper : ∀ k, χ k ≤ FaceCell.mean w (fun c => (readN l t j c (4+k.val):ℝ))+(readE l t j (7+k.val):ℝ))
    (nonneg : ∀ k,0≤F.lam k) :
    (F.threshold:ℝ) ≤ FaceCell.mean w (fun c => (FaceCell.lineAt (asCell F l t j) c:ℝ)) +
      ((∑ a,(F.mu a:ℝ)*θ a)-∑ k,(F.lam k:ℝ)*χ k)/16384 := by
  rw [selectedRun,FaceRoot.packGroups_eq,FaceEnum.packed_eq] at ok
  exact price_of_run F l t u stripes _ cols stripes_checked ok _ (List.mem_map.mpr ⟨g,member,rfl⟩) _ ((inflate_bit _ _).trans sel) _ h0 h1 support θ χ lo hi upper nonneg

def oneTile (s : Seed) (lines : Nat) (bound : Int) (f : Fin 36) (d : Nat) (data dir : Nat) (t : Position) (u : Payload) :=
  CAP.frcN (tileOffset dir d t) fun off =>
    off==0 || let gs := localRates data off; gs.isEmpty || selectedRun (physicalFace s lines bound f (8 <<< d) t) u gs
private theorem frcE {α} (x : Nat) (g : Nat → α) : CAP.frcN x g=g x := rfl

theorem checked_tile {s lines bound f d data dir t u j} (ok : oneTile s lines bound f d data dir t u=true)
    (selected : (unpack data dir d t).priceMask.testBit j=true) :
    selectedRun (physicalFace s lines bound f (8 <<< d) t) u (localRates data (tileOffset dir d t))=true := by
  obtain ⟨g,mem,_⟩ := group_at selected
  have nz : tileOffset dir d t ≠ 0 := by intro z; simp [unpack,z] at selected
  simp only [oneTile,frcE,Bool.or_eq_true_iff,beq_iff_eq] at ok
  apply (ok.resolve_left nz).resolve_left
  intro v; rw [List.isEmpty_iff] at v; rw [v] at mem; contradiction
#print axioms checked_tile
end
end T20.FaceSparse
