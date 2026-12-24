import T20.FaceSecondLines
import T20.FaceGridModel8
import T20.FaceGridModel16
namespace T20.FaceSecond
open FaceGraph FaceBinning FaceRoute FaceTile.Leaf00001
noncomputable section
private theorem limits : ∀ (f : Facet) (a : Axis), let e := FaceTile.edgeId seed f a
    Routing.bytes cuts (2*e) 1=0 ∧ Routing.bytes cuts (2*e+1) 1=64 := by decide +kernel

theorem possible (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) (f : Facet) (v : Level) (hv : v.val<2) :
    let c := item Y hy h
    let n := 4*sub v
    let b := localBin c f v
    FaceTile.possible (table n) seed f cuts n (b 0) (b 1) (b 2)=true := by
  let c := item Y hy h
  let n := 4*sub v
  let B := localBin c f v
  have model : FaceSparse.CellEstimate (table n) v := by
    fin_cases v
    · exact FaceSparse.model8
    · exact FaceSparse.model16
    · contradiction
    · contradiction
  have ac := (from_grid c f v (table n) model).active
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true ?_,decide_eq_true ac⟩
  intro a
  have tags := limits f a
  dsimp only;rw [tags.1,tags.2]
  have rule : ∀ d : Level,d.val<2 → ∀ x : Fin (FaceSparse.size d),
      max 2 0<(x.val+1)*(64/(4*sub d)) ∧ x.val*(64/(4*sub d))<64 := by decide +kernel
  fin_cases a
  · exact rule v hv (B 0)
  · exact rule v hv (B 1)
  · exact rule v hv (B 2)

def childCode (x y z : Fin 16) : Fin 8 := Fin.ofNat 8 (x.val%2+2*(y.val%2)+4*(z.val%2))
private theorem childBits : ∀ (x y z : Fin 16), let i := childCode x y z
    (i.val.testBit 0).toNat=x.val%2 ∧ (i.val.testBit 1).toNat=y.val%2 ∧ (i.val.testBit 2).toNat=z.val%2 := by decide +kernel

theorem marked (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) (f : Facet) :
    let c := item Y hy h
    ∃ v : Level, v.val<2 ∧ let n := 4*sub v; let b := localBin c f v
                             mark f n (b 0) (b 1) (b 2)=true := by
  let c := item Y hy h
  let x (a : Axis) : Fin 8 := localBin c f 0 a
  let y (a : Axis) : Fin 16 := localBin c f 1 a
  have pp : FaceTile.possible (table 8) seed f cuts 8 (x 0) (x 1) (x 2)=true := possible Y hy h f 0 (by decide)
  have ok := covered f (x 0) (x 1) (x 2)
  simp only [cover,pp,Bool.not_true,Bool.false_or,Bool.or_eq_true_iff,decide_eq_true_eq] at ok
  rcases ok with marked | kids
  · exact ⟨0,by decide,marked⟩
  · let b := childCode (y 0) (y 1) (y 2)
    have sub (a : Axis) : (y a).val/2=(x a).val := refinements 0 _
    have child := kids b
    have bits := childBits (y 0) (y 1) (y 2)
    change (b.val.testBit 0).toNat=(y 0).val%2 ∧ (b.val.testBit 1).toNat=(y 1).val%2 ∧ (b.val.testBit 2).toNat=(y 2).val%2 at bits
    rw [bits.1,bits.2.1,bits.2.2] at child
    have eq (a : Axis) : 2*(x a).val+(y a).val%2=(y a).val := by have := sub a;omega
    rw [eq 0,eq 1,eq 2] at child
    have hp : FaceTile.possible (table 16) seed f cuts 16 (y 0) (y 1) (y 2)=true := possible Y hy h f 1 (by decide)
    change (!FaceTile.possible (table 16) seed f cuts 16 (y 0) (y 1) (y 2))=true ∨ mark f 16 (y 0) (y 1) (y 2)=true at child
    exact ⟨1,by decide,child.resolve_left (by rw [hp];decide)⟩
#print axioms marked
end
end T20.FaceSecond
