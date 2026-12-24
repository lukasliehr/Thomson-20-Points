import T20.Chamber.Data0
import T20.Chamber.Data1
import T20.OctaOrder
namespace T20.Chamber
open Routing CaseGeometry TerminalDomain
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
def archive (r : Row) := if r=0 then input0 else input1
def endpoints (p : PairId) := Octa.Order.pair p
def contact (r : Row) (p : PairId) := adjacent (matrix r) (endpoints p).1 (endpoints p).2
def cls (r : Row) (p : PairId) := bytes (archive r).classes p.val 1
def rep (r : Row) (k : Nat) : PairId := Fin.ofNat 190 (bytes (archive r).representatives k 1)
def vmap (r : Row) (g : Fin (groupSize r)) (i : Label) : Label := Fin.ofNat 20 (bytes (archive r).vertices[g.val]! i.val 1)
def imap (r : Row) (g : Fin (groupSize r)) (i : Label) : Label := Fin.ofNat 20 (bytes (archive r).inverses[g.val]! i.val 1)
def image (r : Row) (g : Fin (groupSize r)) (p : PairId) : PairId := Fin.ofNat 190 (bytes (archive r).images[g.val]! p.val 1)
instance group_nonzero (r : Row) : NeZero (groupSize r) := ⟨by fin_cases r <;> decide⟩
def moveId (r : Row) (p : PairId) : Fin (groupSize r) := Fin.ofNat (groupSize r) (bytes (archive r).fromRep p.val 1)
def ordered (x y : Label) := (min x y,max x y)

theorem schema : ∀ r : Row, let d := archive r
  d.preHeader = d.iterHeader ∧ graph6 d.preHeader = some (graphKey (matrix r)) ∧
  d.preSize = 34+preCount r*3811 ∧ d.iterSize=34+iterCount r*3812 ∧
  d.records.size=count r ∧ d.states.size=count r+1 ∧
  d.vertices.size=groupSize r ∧ d.inverses.size=groupSize r ∧ d.images.size=groupSize r ∧
  Pair.FitsRows (matrix r) := by unfold Pair.FitsRows;decide +kernel

theorem labels_sorted : ∀ p : PairId, (endpoints p).1 < (endpoints p).2 := by decide +kernel
theorem automorphisms : ∀ (r : Row) (g : Fin (groupSize r)), (∀ i : Label, imap r g (vmap r g i)=i ∧ vmap r g (imap r g i)=i) ∧
    (∀ i j : Label, adjacent (matrix r) i j = adjacent (matrix r) (vmap r g i) (vmap r g j)) ∧
    ∀ p : PairId, let u:=endpoints p; let q:=image r g p
      endpoints q = ordered (vmap r g u.1) (vmap r g u.2) ∧ contact r p=contact r q ∧ cls r p=cls r q := by decide +kernel

theorem classes : ∀ (r : Row) (p : PairId), cls r p < (archive r).classCount ∧
    image r (moveId r p) (rep r (cls r p)) = p := by decide +kernel

def edgeId (r : Row) (e : Nat) : PairId := Fin.ofNat 190 (bytes (archive r).edgeIndices e 1)
theorem edge_book : ∀ r : Row, (∀ e : Fin 54, contact r (edgeId r e) = true) ∧
  (∀ e f : Fin 54, e < f → edgeId r e < edgeId r f) ∧
  ∀ p : PairId, contact r p=true → ∃ e : Fin 54, edgeId r e=p := by decide +kernel

def state (r : Row) (n k : Nat) (upper : Bool) : Int :=
  (bytes (archive r).states[n]! (4*k+(if upper then 2 else 0)) 2:Int)-4096

def record (r : Row) (n : Nat) := (archive r).records[n]!
def address (r : Row) (n : Nat) := bytes (record r n).header 0 1
def axis (r : Row) (n : Nat) : PairId := if n<preCount r then edgeId r (address r n) else Fin.ofNat 190 (address r n)
def side (r : Row) (n : Nat) := bytes (record r n).header 1 1 == 1
def cut (r : Row) (n : Nat) : Int :=
  if n<preCount r then (bytes (record r n).header 2 1:Int) else
    let w:=bytes (record r n).header 2 2
    if w<32768 then w else (w:Int)-65536

def newEnd (r : Row) (n k : Nat) (upper : Bool) : Int :=
  if k=cls r (axis r n) ∧ upper=(!side r n) then cut r n else state r n k upper

def rowOK (r : Row) (n : Nat) :=
  let d := archive r
  let p := axis r n
  let k := cls r p
  decide (address r n < (if n<preCount r then 54 else 190) ∧ bytes (record r n).header 1 1 < 2 ∧
    state r n k false < cut r n ∧ cut r n < state r n k true ∧
    bytes d.stable n 1 = 2^(groupSize r)-1) &&
  (List.range d.classCount).all fun k =>
    state r (n+1) k false == newEnd r n k false && state r (n+1) k true == newEnd r n k true

def initialOK (r : Row) (p : PairId) : Prop :=
    state r 0 (cls r p) false = (if contact r p then 0 else -4096) ∧
    state r 0 (cls r p) true = (if contact r p then 64 else 1823)
instance (r p) : Decidable (initialOK r p) := inferInstanceAs (Decidable (_ ∧ _))
theorem initial : ∀ r : Row, ∀ p : PairId, initialOK r p := by decide +kernel

theorem update_sound (r : Row) (n : Nat) (k : Nat) (hk : k < (archive r).classCount) (ok : rowOK r n = true) (s : Bool) :
    state r (n+1) k s = newEnd r n k s := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k (List.mem_range.mpr hk)
  cases s
  · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  · exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
end
end T20.Chamber
