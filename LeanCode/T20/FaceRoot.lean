import T20.FaceTileMask
import T20.FaceTileCached
import T20.FaceTileN8X0Y0Z0
import T20.FaceTileStripes
import T20.FaceQueueFactors
namespace T20.FaceRoot
open FaceTile Routing
noncomputable section
structure Page where
  source : FaceQueue.Page
  profiles : Nat
  offsets : Nat
  masks : Nat
def inputFace (v : Nat) (bound : Int) : Face where
  mu a := FaceQueue.signed64 (bytes v (8*a.val) 8)
  lam a := FaceQueue.signed64 (bytes v (8*(3+a.val)) 8)
  line a q hi := FaceQueue.signed64 (bytes v (8*(15+2*(8*a.val+q.val)+hi.toNat)) 8)
  threshold := bound
def part (v i : Nat) : Compact :=
  ⟨bytes v (1+76*i) 8,bytes v (9+76*i) 4,bytes v (13+76*i) 64⟩
def parts (v : Nat) := (List.range (bytes v 0 1)).map (part v)
def normGroups {α} : List Compact → (List Group → α) → α
  | [],use => use []
  | c::cs,use => CAP.frcN c.num fun p => CAP.frcN c.den fun d => CAP.frcN (inflate c.bits) fun s =>
    normGroups cs (fun tail => use (⟨p,d,s⟩::tail))
private theorem frcEq {α} (n : Nat) (f : Nat → α) : CAP.frcN n f=f n := rfl
theorem normGroups_eq {α} (gs : List Compact) (k : List Group → α) : normGroups gs k = k (gs.map compactGroup) := by
  induction gs generalizing k with
  | nil => rfl
  | cons a b ih => simp only [normGroups,frcEq,ih,List.map_cons,compactGroup]
def faceNo (i f : Nat) := 36*i+f
def profile (p : Page) (i f : Nat) := bytes p.profiles (504*faceNo i f) 504
def fee (p : Page) (i f : Nat) := FaceQueue.signed64 (bytes p.source.book (1824*i+8*(192+f)) 8)
def start (p : Page) (r : Nat) := bytes p.offsets (4*r) 4
def record (p : Page) (i f : Nat) := let k := faceNo i f; bytes p.masks (start p k) (start p (k+1)-start p k)
def check (p : Page) (i f : Nat) : Bool :=
  CAP.frcN (faceNo i f) fun k => CAP.frcN (start p k) fun lo => CAP.frcN (start p (k+1)) fun hi =>
  CAP.frcN (bytes p.masks lo (hi-lo)) fun g => CAP.frcN (profile p i f) fun v =>
  Pair.forceInt (fee p i f) fun bound =>
   0<bytes g 0 1 && bytes g 0 1<31 && hi == lo+1+76*bytes g 0 1 &&
   normGroups (parts g) (fun gs => cachedRun (inputFace v bound) (decode bankN8X0Y0Z0 stripes) gs)

theorem run_of_check {p : Page} {i f : Nat} (h : check p i f = true) :
    run (inputFace (profile p i f) (fee p i f)) (decode bankN8X0Y0Z0 stripes) ((parts (record p i f)).map compactGroup) = true := by
  simp only [check,frcEq,Pair.forceInt_eq,Bool.and_eq_true_iff,normGroups_eq,cachedRun_eq] at h
  exact h.2
#print axioms run_of_check
end
end T20.FaceRoot
