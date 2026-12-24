import T20.GlobalCases
import T20.FaceGlobalBudget
import T20.FaceMeshLocation
import T20.FaceMeshComplete
import T20.FaceQueuePricesComplete
import T20.FaceRateArchive
import T20.FaceRootFields
import T20.FaceEdgePhysical

namespace T20.FaceRoute
open Routing FaceGraph FaceQueue Finset
noncomputable section

/-- A source-bound signed leaf. The cut and record hypotheses are provided by the
certified physical bin assignment and the exhaustive original tree walk. -/
structure LocalCase where
  graph : FaceGraph.Bank
  graphMem : graph ∈ FaceGraph.banks
  row : Fin graph.block.size
  route : bytes graph.block.routes row.val 1=1
  book : FaceRate.Family
  bookMem : book ∈ FaceRate.families
  page : FaceRate.Page
  pageMem : page ∈ book.pages
  i : Fin page.original.size
  sameBlock : graph.block=book.book.block
  graphIndex : bytes page.original.address (126*i.val) 4=graph.block.first+row.val
  other : (FaceGraph.row graph row).mask≠FaceLeaf0.mask
  Y : Config
  admiss : admissible Y
  hull : CaseGeometry.Hull (FaceGraph.row graph row).mask Y
  cuts : Fits (addresses (all_incidence_data graph graphMem row route) hull) (bytes page.original.address (126*i.val+18) 108)

def mesh (c : LocalCase) := FaceGraph.row c.graph c.row
theorem certified (c : LocalCase) : FaceGraph.check (mesh c)=true :=
  FaceGraph.all_incidence_data _ c.graphMem _ c.route
def rawSeed (c : LocalCase) : FaceTile.Seed := FaceRoot.atSeed c.graph ⟨c.page.original,0,0,0⟩ c.i
def gramBits (c : LocalCase) := FaceWordBinding.priceFactors c.book.book.block c.page.original c.i
def degree (c : LocalCase) := originalDegree c.book.book.block c.page.original c.i
def mu (c : LocalCase) := vertexPayment c.book.book.block c.page.original c.i

/-- Signed Chebyshev transfer across the two occurrences of each actual edge. -/
def transfer (c : LocalCase) (e : E) : ℝ :=
  let t := edgeProduct (mesh c) c.Y e
  let u := (2*t-(0.273608:ℝ)-0.778)/(0.778-0.273608)
  ∑ k : Fin 4, (FaceTile.weight (rawSeed c) (520+4*e.val+k.val):ℝ)*FaceEdge.cheb (k.val+1) u / 2^28

/-- Nonnegative dihedral multiplier assembled from the four odd powers at the shared edge. -/
def dihedral (c : LocalCase) (e : E) : ℝ :=
  let t := edgeProduct (mesh c) c.Y e
  ∑ k : Fin 4, ((max 0 (FaceTile.weight (rawSeed c) (736+4*e.val+k.val)):ℤ):ℝ)*
    ((0.778-t)/(0.778-0.273608))^(2*k.val+1)/2^26
private theorem dihedral_pos (c : LocalCase) (e : E) : 0 ≤ dihedral c e := by
  have hi := (FaceBinning.edgeBand c.hull (edge_list (mesh c) (certified c)) e).2
  change edgeProduct (mesh c) c.Y e ≤ 389/500 at hi
  apply sum_nonneg
  intro k _
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by exact_mod_cast (le_max_left (0:ℤ) _))
  apply pow_nonneg
  exact div_nonneg (by linarith only [hi]) (by norm_num)

def price (c : LocalCase) (f : Fin 36) :=
  facePrice (certified c) c.Y (gramBits c) (degree c) (mu c) (transfer c) (dihedral c) f
def minimum (c : LocalCase) (f : Fin 36) := bookFace (recordBook c.page.original c.i) f

/-- The root and the three child-coordinate bits follow the actual physical products
in opposite-vertex order. Equality at a knot uses the validated right-owned bin. -/
def fineBin (c : LocalCase) (f : Fin 36) (a : Fin 3) :=
  addresses (certified c) c.hull (edgeAt (mesh c) f a)
def coarseIndex (c : LocalCase) (f : Fin 36) : Fin 512 :=
  let x := FaceBinning.lower 0 (fineBin c f 0)
  let y := FaceBinning.lower 0 (fineBin c f 1)
  let z := FaceBinning.lower 0 (fineBin c f 2)
  Fin.ofNat 512 (64*x+8*y+z)
def choice (c : LocalCase) (f : Fin 36) (d : Nat) : Fin 8 :=
  let get (a : Fin 3) := ((fineBin c f a).val >>> (2-d))%2
  Fin.ofNat 8 (get 0+2*get 1+4*get 2)
def record (c : LocalCase) (f : Fin 36) := FaceRate.record c.page (36*c.i.val+f.val)
def Reached (c : LocalCase) (f : Fin 36) (l j : Nat) :=
  let r := record c f
  FaceRate.Path r (coarseIndex c f) (choice c f) l j ∧ l<4 ∧ j<FaceRate.sizeAt r l ∧
    0<FaceRate.label r l j ∧ FaceRate.label r l j≤FaceRate.nr r+2

/-- Remaining local comparisons, one terminal face cell at a time. The conclusion is
the one booked face minimum versus its three physical edge/angle/dihedral terms. -/
def LocalFaceBounds : Prop := ∀ (c : LocalCase) (f : Fin 36) (l j : Nat), Reached c f l j →
    (minimum c f:ℝ)/2^36 ≤ price c f

/-- Only the physical terminal-face comparisons for masks outside a solved predicate. -/
def LocalFaceBoundsExcept (solved : Nat → Prop) : Prop := ∀ (c : LocalCase), ¬solved (mesh c).mask →
    ∀ (f : Fin 36) (l j : Nat),Reached c f l j → (minimum c f:ℝ)/2^36 ≤ price c f

private theorem address_bound {addr k n : Nat} {ps : List FaceQueue.Page} (ok : consecutive addr k ps n)
    (p : FaceQueue.Page) (hp : p∈ps) : p.address=bytes addr (126*p.first) (126*p.size) := by
  induction ps generalizing k with
  | nil => simp at hp
  | cons q qs ih =>
    obtain ⟨qk,qw,_,rest⟩ := ok
    rcases List.mem_cons.mp hp with rfl|m
    · simpa only [qk] using qw
    · exact ih rest m
private theorem nestedB (v off len start count : Nat) (h : start+count≤len) :
    bytes (bytes v off len) start count = bytes v (off+start) count := by
  change FaceWordBinding.readBits (FaceWordBinding.readBits v (8*off) (8*len)) (8*start) (8*count)=_
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega),← Nat.mul_add]
  rfl
private theorem addr_field {b : Batch} (ok : Verified b) {p : FaceQueue.Page} (hp : p∈b.pages)
    (j : Fin p.size) (start count : Nat) (h : start+count≤126) :
    bytes (bytes b.addresses (stride*(p.first+j.val)) stride) start count = bytes p.address (126*j.val+start) count := by
  unfold stride
  rw [address_bound ok.2 _ hp,nestedB _ _ _ _ _ h,nestedB _ _ _ _ _ (by omega)]
  rw [Nat.mul_add,Nat.add_assoc]

theorem selected_price_at (c : LocalCase) (f : Fin 36)
    (localCuts : ∀ l j,Reached c f l j → (minimum c f:ℝ)/2^36 ≤ price c f) :
    (minimum c f:ℝ)/2^36 ≤ price c f := by
  have h := FaceRate.atRecord c.page ((FaceRate.all_shapes _ c.bookMem).2 _ c.pageMem) c.i f
  obtain ⟨l,j,found⟩ := FaceRate.reaches_terminal h (coarseIndex c f) (choice c f)
  exact localCuts l j found

theorem selected_price (localCuts : LocalFaceBounds) (c : LocalCase) (f : Fin 36) :
    (minimum c f:ℝ)/2^36 ≤ price c f := selected_price_at c f (localCuts c f)

theorem excluded_at (c : LocalCase) (bounds : ∀ f,(minimum c f:ℝ)/2^36 ≤ price c f) : (150881568334:ℝ)/10^9 < energy c.Y := by
  have bookIn : c.book.book∈batches := by rw [←FaceRate.same_ledgers];exact List.mem_map.mpr ⟨_,c.bookMem,rfl⟩
  have pageIn : c.page.original∈c.book.book.pages := by
    rw [← (FaceRate.all_shapes _ c.bookMem).1];exact List.mem_map.mpr ⟨_,c.pageMem,rfl⟩
  have word : (mesh c).mask = recordMask c.book.book.block c.page.original c.i := by
    unfold recordMask;rw [c.graphIndex,←c.sameBlock,Nat.add_sub_cancel_left];rfl
  exact exclude_from_faces bookIn c.page.original pageIn c.i (certified c) word c.Y c.admiss c.hull
    (Prices.all_nonedge_checks c.book.book bookIn _ pageIn c.i) (transfer c) (dihedral c) (dihedral_pos c) bounds

theorem excluded (localCuts : LocalFaceBounds) (c : LocalCase) :
    (150881568334:ℝ)/10^9 < energy c.Y := excluded_at c (selected_price localCuts c)

theorem face_except {solved : Nat → Prop} (h : LocalFaceBoundsExcept solved) : ∀ r : CensusPosition,
    r.route=1 → r.mask≠FaceLeaf0.mask → ¬solved r.mask →
    ∀ Y : Config,admissible Y → stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False := by
  intro r faceTag other remaining Y hy _ hull low
  have rel : r.b∈locations.map AddressedBatch.release := same_release ▸ r.member
  obtain ⟨a,ha,ar⟩ := List.mem_map.mp rel
  have blocks : a.batch.block=r.b.block := by rw [← (reached_archives _ ha).1,ar]
  have inArchive : r.b.block∈Routing.archive := by rw [← Routing.same_archive];exact List.mem_map.mpr ⟨r.b,r.member,rfl⟩
  have banks0 : r.b.block∈FaceGraph.banks.map FaceGraph.Bank.block := FaceGraph.release ▸ inArchive
  obtain ⟨gb,gbMem,block⟩ := List.mem_map.mp banks0
  let g : Fin gb.block.size := ⟨r.i,by rw [block];exact r.inside⟩
  let i : Fin a.batch.block.size := ⟨r.i,by rw [blocks];exact r.inside⟩
  have tag : bytes gb.block.routes g.val 1=1 := by change bytes gb.block.routes r.i 1=1; rw [block];exact faceTag
  have route : bytes a.batch.block.routes i.val 1=1 := by change bytes a.batch.block.routes r.i 1=1;rw [blocks];exact faceTag
  have original : (FaceGraph.row gb g).mask=r.mask := by change bytes gb.block.masks (80*r.i) 80=_;rw [block];rfl
  have geom : CaseGeometry.Hull (FaceGraph.row gb g).mask Y := original.symm ▸ hull
  have ok := all_incidence_data _ gbMem g tag
  let A := addresses ok geom
  obtain ⟨family,fam,eq,p,mp,j,matchLeaf,_⟩ := FaceRate.every_archive_path a ha i route A 0 0 (fun _ => 0)
  have bMem : family.book∈batches := by rw [←FaceRate.same_ledgers];exact List.mem_map.mpr ⟨_,fam,rfl⟩
  have pMem : p.original∈family.book.pages := by rw [←(FaceRate.all_shapes _ fam).1];exact List.mem_map.mpr ⟨_,mp,rfl⟩
  have bk := all_books _ bMem
  change matched A (a.batch.block.first+r.i) a.batch.addresses (p.original.first+j.val) at matchLeaf
  rw [←eq] at matchLeaf
  unfold matched at matchLeaf
  dsimp only at matchLeaf
  rw [addr_field bk pMem j 0 4 (by decide),addr_field bk pMem j 18 108 (by decide),Nat.add_zero] at matchLeaf
  have bg : gb.block=family.book.block := block.trans (eq ▸ blocks.symm)
  let c : LocalCase := ⟨gb,gbMem,g,tag,family,fam,p,mp,j,bg,by change bytes p.original.address (126*j.val) 4=gb.block.first+r.i; rw [bg];exact matchLeaf.1,
    fun e => other (original.symm.trans e),Y,hy,geom,matchLeaf.2⟩
  have still : ¬solved (mesh c).mask := by change ¬solved (FaceGraph.row gb g).mask; rw [original];exact remaining
  have result := excluded_at c (fun f => selected_price_at c f (h c still f))
  exact (not_lt_of_ge low) (by have fin := result; change (150881568334:ℝ)/10^9 < energy Y at fin; norm_num at fin ⊢; exact fin)
theorem face (h : LocalFaceBounds) : ∀ r : CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask →
    ∀ Y : Config,admissible Y → stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False :=
  fun r route first => face_except (solved:=fun _ => False) (fun c _ => h c) r route first id
#print axioms face_except
#print axioms face
end
end T20.FaceRoute
