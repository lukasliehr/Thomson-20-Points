import T20.FacePlanOctantWalk
namespace T20.FacePlan.QuickWalk
open FaceTile Routing
noncomputable section
private theorem frcE {α} (v : Nat) (k : Nat → α) : CAP.frcN v k = k v := rfl
def net (v0 : Nat) :=
  CAP.frcN (Nat.lor (Nat.land v0 0xffffffffffffffffffffffffffffffff) (Nat.land (Nat.shiftLeft v0 128) 0xffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000)) fun v1 =>
  CAP.frcN (Nat.lor (Nat.land v1 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff) (Nat.land (Nat.shiftLeft v1 64) 0xffffffffffffffff000000000000000000000000000000000000000000000000ffffffffffffffff00000000000000000000000000000000)) fun v2 =>
  CAP.frcN (Nat.lor (Nat.land v2 0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff) (Nat.land (Nat.shiftLeft v2 32) 0xffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff000000000000000000000000ffffffff0000000000000000)) fun v3 =>
  CAP.frcN (Nat.lor (Nat.land v3 0xffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff) (Nat.land (Nat.shiftLeft v3 16) 0xffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff000000000000ffff00000000)) fun v4 =>
  CAP.frcN (Nat.lor (Nat.land v4 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff) (Nat.land (Nat.shiftLeft v4 8) 0xff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff0000)) fun v5 =>
  CAP.frcN (Nat.lor (Nat.land v5 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f) (Nat.land (Nat.shiftLeft v5 4) 0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f00)) fun v6 =>
  CAP.frcN (Nat.lor (Nat.land v6 0x3030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303) (Nat.land (Nat.shiftLeft v6 2) 0x30303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030303030)) fun v7 =>
  CAP.frcN (Nat.lor (Nat.land v7 0x11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111) (Nat.land (Nat.shiftLeft v7 1) 0x44444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444444)) fun v8 =>
  CAP.frcN (Nat.lor (Nat.land v8 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555) (Nat.land (Nat.shiftLeft v8 1) 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)) fun v9 =>
  CAP.frcN (Nat.lor (Nat.land v9 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff) (Nat.land (Nat.shiftLeft v9 8) 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00)) fun v10 =>
  Nat.lor (Nat.land v10 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff) (Nat.land (Nat.shiftLeft v10 64) 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000)

theorem net_eq (x : Nat) : net x = Octants.run x 11 := by rfl
def next (x : Nat) (o : Fin 8) :=
  if blank x o then 0 else CAP.frcN (Nat.shiftRight x (Octants.offset o)) fun t =>
    Nat.land (net t) ((1 <<< 512)-1)
theorem next_eq (x o) : next x o = fastChild x o := by
  simp only [next,frcE,net_eq]
  exact OctantWalk.net_eq x o

def test (lo hi start w : Nat) (j : Nat) :=
  let q := Nat.add start j
  decide (lo < (q+1)*w ∧ q*w < hi)
def side (c : Cuts) (n : Nat) (p : Position) (a : Axis) :=
  CAP.frcN (max 2 (c.low a)) fun lo =>
  CAP.frcN (c.high a) fun hi =>
  CAP.frcN (8 * origin p a) fun start =>
  CAP.frcN (64/n) fun w =>
  let ok := test lo hi start w
  if ok 0 && ok 7 then allBits else
  rangeOr (fun i => let q := Fin.ofNat 8 i; if ok q.val then bits a q else 0) 8

theorem side_eq (c n p a) : side c n p a = quickAxis c n p a := by
  simp only [side,frcE]
  rfl

def permitted (v : Nat) (c : Cuts) (n : Nat) (p : Position) :=
  v &&& side c n p 0 &&& side c n p 1 &&& side c n p 2
theorem perm_eq (v c n p) : permitted v c n p = fastAllow v c n p := by
  simp only [permitted,side_eq,fastAllow]

def fixed {α} (p : Position) (f : Position → α) :=
  CAP.frcN p.x fun x => CAP.frcN p.y fun y => CAP.frcN p.z fun z => f ⟨x,y,z⟩
theorem fixed_eq {α} (p : Position) (f : Position → α) : fixed p f = f p := rfl
def walkTiles (x : Input) (cuts : Cuts) : Nat → Nat → Position → Nat → Bool
  | 0,d,p,need => if need=0 then true else
    CAP.frcN (permitted (x.valid d p) cuts (8 <<< d) p &&& need) fun req =>
      req==0 || (req &&& (x.tile d p).priceMask == req)
  | fuel+1,d,p,need => if need=0 then true else
    CAP.frcN (permitted (x.valid d p) cuts (8 <<< d) p &&& need) fun actual =>
    actual==0 || CAP.frcN ((x.tile d p).splitMask &&& actual) fun split =>
        (actual &&& ((x.tile d p).priceMask ||| split) == actual) &&
        (split==0 || CAP.Enum.allBelow (fun o => let c := Fin.ofNat 8 o
          CAP.frcN (next split c) (fun n => fixed (nextPos p c) fun t => walkTiles x cuts fuel (d+1) t n)) 8)
theorem same (x c) (fuel d p need) : walkTiles x c fuel d p need=walkFast x c fuel d p need := by
  induction fuel generalizing d p need with
  | zero => simp only [walkTiles,walkFast,perm_eq]
  | succ k ih => simp only [walkTiles,walkFast,next_eq,perm_eq,fixed_eq,ih]
def check (b : FaceGraph.Bank) (p : Page) (i : Nat) (f : Fin 36) :=
  CAP.frcN (faceRecord p i f) fun raw => CAP.frcN (directory p i f) fun dir =>
    fixedCuts (bounds b p i f) (fun cuts => walkTiles (inputs raw dir) cuts (depthFor (bytes p.source.address (126*i+16) 1)) 0 rootPos allCells)
theorem check_eq (b p i f) : check b p i f=passFast b p i f := by simp only [check,passFast,same]
theorem accepted (b p i) (h : FaceEnum.all (check b p i)=true) : FaceEnum.all (pass b p i)=true := by
  apply enum_sound; simpa only [show check b p i=passFast b p i from funext (fun f => check_eq b p i f)] using h
#print axioms accepted
end
end T20.FacePlan.QuickWalk
