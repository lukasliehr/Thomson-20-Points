import T20.CensusCutHist
import T20.CensusCompact
namespace T20.PackedCensus.Restriction
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section

def allDegrees (n old : Nat) := allBelow (fun j => frcN (CAP.slot 5 old j) fun d =>
  Nat.beq d 0 || (Nat.ble 4 d && Nat.blt d n)) 20

theorem allDegrees_sound {n g} (ok : allDegrees n (degrees g 20)=true) (i : Vertex) (hi : i∈support (laneGraph 24 g)) :
    4≤Census.degree (laneGraph 24 g) i ∧ Census.degree (laneGraph 24 g) i < n := by
  have h := (allBelow_iff _ _).mp ok i.val i.isLt
  simp only [force_apply,Bool.or_eq_true,Nat.beq_eq,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,degreeAt] at h
  refine h.resolve_left ?_
  intro zero
  obtain ⟨j,e⟩ := mem_support.mp hi
  exact (Finset.card_ne_zero.mpr ⟨j,hood_mem.mpr e⟩) zero

def NoCases (n h mask : Nat) := ∀ d < 20, mask.testBit d=true → ¬Abstract.Possible n h d

def tableSkip (n i old mask unused : Nat) (good : Bool) := good && Nat.beq unused 0 && mask.testBit (CAP.slot 5 old i)

theorem table_no_cut {n g mask q : Nat} {i a b : Vertex} {C : Vertex → Bool} {H : AdjTable}
    (hn : n<20) (hi : i.val<n) (eq : laneGraph 24 g=Census.edge q) (none : NoCases n (graphHist g) mask)
    (skip : tableSkip n i.val (degrees g 20) mask (col24 g n) (allDegrees n (degrees g 20))=true)
    (cut : ActiveCut (laneGraph 24 g) i a b C)
    (rel : Same (detached (laneGraph 24 g) n i a b C true) H) (keep : Census.histAllowed (n+1) (Census.histogram H)=true) : False := by
  simp only [tableSkip,Bool.and_eq_true,Nat.beq_eq,degreeAt] at skip
  obtain ⟨⟨safe,unused⟩,ex⟩ := skip
  let f := vertex n
  have val : f.val=n := Nat.mod_eq_of_lt hn
  have dead (k : Vertex) : laneGraph 24 g k f=false := by
    have z := congrArg (fun w : Nat => w.testBit (24*k.val)) unused
    simpa only [col24_bit,Nat.zero_testBit,laneGraph,val] using z
  have sym (x y : Vertex) : laneGraph 24 g x y=laneGraph 24 g y x := by rw [eq,Census.edge_sym]
  have loop (x : Vertex) : laneGraph 24 g x x=false := by
    have bad : Nat.blt x.val x.val=false := Bool.eq_false_iff.mpr (fun e => (Nat.lt_irrefl _) (Nat.blt_eq.mp e))
    simp [eq,Census.edge,bad]
  have fit := Abstract.possible_of_cut (f:=f) val hn (show i≠f from fun e => by have h := congrArg Fin.val e; omega)
    sym loop dead (allDegrees_sound safe) cut (show Same (Abstract.N _ _ _ _ _ _) H by simpa only [Abstract.N,val] using rel) keep
  have iSup := mem_support.mpr ⟨a,cut.1⟩
  have impossible := none _ ((allDegrees_sound safe i iSup).2.trans hn) ex
  rw [graphHist_eq] at impossible
  exact impossible fit
end
end T20.PackedCensus.Restriction
