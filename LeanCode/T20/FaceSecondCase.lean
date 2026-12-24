import T20.FaceLocalPrice
import T20.Leaf00001Accepted
import T20.FaceMesh000
import T20.FaceRate000P00
namespace T20.FaceSecond
open FaceGraph FaceQueue Routing
noncomputable section
def mask := (FaceGraph.row FaceGraph.bank000 1).mask
private theorem meshMem : FaceGraph.bank000∈FaceGraph.banks := List.mem_append_left _ List.mem_cons_self
private theorem famMem : FaceRate.family000∈FaceRate.families := List.mem_append_left _ List.mem_cons_self
private theorem pageMem : FaceRate.tile000_0 ∈ FaceRate.family000.pages := List.mem_cons_self
set_option maxRecDepth 50000
set_option maxHeartbeats 0
private theorem tag : bytes FaceGraph.bank000.block.routes 1 1=1 := by decide +kernel
private theorem graphId : bytes FaceRate.tile000_0.original.address 126 4 = FaceGraph.bank000.block.first+1 := by decide +kernel
private theorem distinct : mask≠FaceLeaf0.mask := by decide +kernel
private theorem top : bytes FaceRate.tile000_0.original.address (126*1+18) 108=topCuts := by decide +kernel
def item (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) : FaceRoute.LocalCase :=
  ⟨FaceGraph.bank000,meshMem,⟨1,by decide⟩,tag,FaceRate.family000,famMem,FaceRate.tile000_0,pageMem,
   ⟨1,by decide⟩,rfl,graphId,distinct,Y,hy,h,by rw [top]; exact fits_top _⟩
private abbrev p0 := FaceRoot.atSeed FaceGraph.bank000 ⟨FaceRate.tile000_0.original,0,0,0⟩ 1
private theorem bound :
    FaceTile.Leaf00001.seed.root=p0.root ∧ FaceTile.Leaf00001.seed.topology=p0.topology ∧
    FaceTile.Leaf00001.book = recordBook FaceRate.tile000_0.original 1 ∧ FaceTile.Leaf00001.cuts=topCuts := by decide +kernel

theorem root_eq (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) :
    FaceTile.Leaf00001.seed.root=(FaceRoute.rawSeed (item Y hy h)).root := bound.1
theorem mesh_eq (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) :
    FaceTile.Leaf00001.seed.topology=(FaceRoute.rawSeed (item Y hy h)).topology := bound.2.1
theorem book_eq (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) :
    let c := item Y hy h
    FaceTile.Leaf00001.book=recordBook c.page.original c.i := bound.2.2.1
theorem cuts_eq : FaceTile.Leaf00001.cuts=topCuts := bound.2.2.2

theorem factor_equal {s t : FaceTile.Seed} (u : s.root=t.root) (v : s.topology=t.topology) (f : Fin 36) (a : Fin 3) (k : Nat) :
    FaceTile.originals s f a k=FaceTile.originals t f a k := by
  simp only [FaceTile.originals,FaceTile.pairId,FaceTile.weight,FaceTile.seedCode,FaceTile.seedDegree,FaceTile.edgeId,FaceTile.sign,FaceTile.third,u,v]
  rfl
theorem weight_equal {s t : FaceTile.Seed} (u : s.root=t.root) (i : Nat) : FaceTile.weight s i=FaceTile.weight t i := by
  simp only [FaceTile.weight,FaceTile.seedCode,FaceTile.seedDegree,u]
  rfl
theorem z_eq (Y : Config) (hy : admissible Y) (h : CaseGeometry.Hull mask Y) (f : Fin 36) (a : Fin 3) (k : Fin 11) :
    FaceTile.coefficients FaceTile.Leaf00001.seed f a k=FaceRoute.zVal (item Y hy h) f a k :=
  (((FaceTile.Leaf00001.actual_factors f).1 a).2.1 k).trans (factor_equal (root_eq ..) (mesh_eq ..) f a k)
#print axioms z_eq
end
end T20.FaceSecond
