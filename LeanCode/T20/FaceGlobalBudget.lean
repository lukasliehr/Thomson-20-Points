import T20.FaceMeshRadial
import T20.FaceWordBinding
namespace T20.FaceQueue
open Routing Finset FaceGraph Prices
noncomputable section
def recordBook (p : Page) (i : Nat) := bytes p.book (1824*i) 1824
def recordMask (b : Block) (p : Page) (i : Nat) := bytes b.masks (80*(bytes p.address (126*i) 4-b.first)) 80
def bookFace (w : Nat) (f : Fin 36) := signed64 (bytes w (8*(192+f.val)) 8)
def vertexPayment (b : Block) (p : Page) (i : Nat) (v : Fin 20) : ℝ :=
  (trueMu (originalFactors b p i) (originalDegree b p i) v:ℝ)/2^26

private theorem ledger_of_mem {addr k stop : Nat} {ps : List Page} (h : consecutive addr k ps stop) (p : Page) (hp : p∈ps) :
    ∀ i : Fin p.size,ledger p.address p.book i=true := by
  induction ps generalizing k with
  | nil => simp at hp
  | cons q ps ih =>
    obtain ⟨_,_,qc,rest⟩ := h
    rcases List.mem_cons.mp hp with rfl|e
    · exact qc
    · exact ih rest e

private theorem sum_words (n w : Nat) : sumWords n w = ∑ k ∈ range n,signed64 (bytes w (8*k) 8) := by
  induction n generalizing w with
  | zero => simp [sumWords]
  | succ n ih =>
    rw [sumWords,ih,sum_range_succ',add_comm]
    have sh (k : Nat) : bytes (w >>> 64) (8*k) 8=bytes w (8*(k+1)) 8 := by
      unfold bytes; rw [←Nat.shiftRight_add]; congr 2; omega
    simp_rw [sh]
    congr 1
theorem strict_parts {b : Batch} (ok : Verified b) (p : Page) (hp : p∈b.pages) (i : Fin p.size) :
    let w := recordBook p i
    (150881568334:ℝ)/10^9 <
      ((signed64 (bytes w 0 8):ℝ)+(signed64 (bytes w 8 8):ℝ)+(∑ k : Fin 190,(payment w k:ℝ))+(∑ f : Fin 36,(bookFace w f:ℝ)))/2^36 := by
  let w := recordBook p i
  obtain ⟨z,above⟩ := ledger_sound (ledger_of_mem ok.2 p hp i)
  change sumWords 228 w = _ at z
  let f (k : Nat) := signed64 (bytes w (8*k) 8)
  rw [sum_words] at z
  change (∑ k ∈ range 228,f k) = _ at z
  have split : (∑ k ∈ range 228,f k) = f 0+f 1+(∑ k : Fin 190,payment w k)+(∑ h : Fin 36,bookFace w h) := by
    rw [show 228=192+36 by decide,sum_range_add,show 192=2+190 by decide,sum_range_add]
    rw [show (∑ k ∈ range 2,f k)=f 0+f 1 by simp [sum_range_succ],Fin.sum_univ_eq_sum_range (fun k => payment w k) 190]
    change _=f 0+f 1+_+∑ h : Fin 36,f (192+h.val)
    rw [Fin.sum_univ_eq_sum_range (fun k => f (192+k)) 36]
    rfl
  rw [split] at z
  have actual : (f 0:ℝ)+(f 1:ℝ)+(∑ k : Fin 190,(payment w k:ℝ))+(∑ k : Fin 36,(bookFace w k:ℝ)) =
      (bytes p.address (stride*i+8) 8:ℝ) := by exact_mod_cast z
  change _ < ((f 0:ℝ)+(f 1:ℝ)+(∑ k : Fin 190,(payment w k:ℝ))+(∑ k : Fin 36,(bookFace w k:ℝ)))/2^36
  rw [actual]
  have rr : (bytes p.address (stride*i+8) 8:ℝ)*10^9 > 150881568334*(2:ℝ)^36 := by exact_mod_cast above
  linarith only [rr]

def facePrice {m : Mesh} (ok : FaceGraph.check m=true) (Y : Config) (u d : Nat) (M : Fin 20 → ℝ) (H D : E → ℝ) (f : Fin 36) : ℝ :=
  ∑ a : Fin 3,let o := oAt f a; let e := eId m o
             price Y u d (edgeRank ok e)/2 + ((if signId m o=0 then -1 else 1)*H e + M (tip m o)*polar m Y o-D e*chordCos m Y o)

theorem faces_sum {m : Mesh} (ok : FaceGraph.check m=true) {Y : Config} (h : CaseGeometry.Hull m.mask Y)
    (u d : Nat) (M : Fin 20 → ℝ) (H D : E → ℝ) (pos : ∀ e,0≤D e) :
    (∑ f : Fin 36,facePrice ok Y u d M H D f) ≤
      (∑ k : Fin 190,if classNo m.mask k=0 then price Y u d k else 0)+∑ i,M i*(2*Real.pi) := by
  unfold facePrice
  rw [by_face (fun o => price Y u d (edgeRank ok (eId m o))/2+((if signId m o=0 then -1 else 1)*H (eId m o)+M (tip m o)*polar m Y o-D (eId m o)*chordCos m Y o)),
    sum_add_distrib,radial_sum ok]
  exact add_le_add le_rfl (signed_budget ok h M H D pos)
private theorem field_at (p : Page) (i j : Nat) (hj : 8*j+8≤1824) :
    bytes (recordBook p i) (8*j) 8 = bytes p.book (1824*i+8*j) 8 := by
  change FaceWordBinding.readBits (FaceWordBinding.readBits p.book (8*(1824*i)) (8*1824)) (8*(8*j)) (8*8) = _
  rw [FaceWordBinding.nested _ _ _ _ _ (by omega),← Nat.mul_add]
  rfl

/-- Global summation for any checked original leaf. Only the local lower bounds for its 36
physical face terms are additional mathematical inputs. -/
theorem exclude_from_faces {b : Batch} (hb : b∈batches) (p : Page) (hp : p∈b.pages) (i : Fin p.size)
    {m : Mesh} (ok : FaceGraph.check m=true) (same : m.mask=recordMask b.block p i)
    (Y : Config) (hy : admissible Y) (hull : CaseGeometry.Hull m.mask Y)
    (nonedges : checkNonedges b.block p i=true) (H D : E → ℝ) (pos : ∀ e,0≤D e)
    (faces : ∀ f : Fin 36, (bookFace (recordBook p i) f:ℝ)/2^36 ≤
      facePrice ok Y (FaceWordBinding.priceFactors b.block p i) (originalDegree b.block p i) (vertexPayment b.block p i) H D f) :
    (150881568334:ℝ)/10^9 < energy Y := by
  let d := originalDegree b.block p i
  let u := FaceWordBinding.priceFactors b.block p i
  let w := recordBook p i
  let M := vertexPayment b.block p i
  have dom : Pair.Accounting.InMaskDomains m.mask Y := by
    intro j k ord
    simpa only [Harmonic.dot3_inner,CaseGeometry.product] using hull.pairs j k ord
  have ck (k : Fin 190) : checkPair m.mask u d w k=true := by
    rw [same]; exact checked_pair _ _ _ nonedges k
  have budget := pair_budget Y hy m.mask u d w dom ck
  have fs := (sum_le_sum (s:=univ) fun f _ => faces f).trans (faces_sum ok hull u d M H D pos)
  rw [← sum_div] at fs
  have num := strict_parts (all_books _ hb) p hp i
  change _ < ((signed64 (bytes w 0 8):ℝ)+(signed64 (bytes w 8 8):ℝ)+(∑ k : Fin 190,(payment w k:ℝ))+(∑ f : Fin 36,(bookFace w f:ℝ)))/2^36 at num
  obtain ⟨tr,angle⟩ := every_correction b hb p hp i
  have same0 : bytes w 0 8 = bytes p.book (1824*i.val) 8 := by simpa using field_at p i 0 (by decide)
  have same1 : bytes w 8 8 = bytes p.book (1824*i.val+8) 8 := by simpa using field_at p i 1 (by decide)
  rw [←same0] at tr; rw [←same1] at angle
  have tx : (∑ k ∈ range 500,(trueX (originalFactors b.block p i) d k:ℝ)^2) = ∑ k ∈ range 500,(trueX u d k:ℝ)^2 := by
    apply sum_congr rfl; intro k mem; rw [show trueX u d k=trueX (originalFactors b.block p i) d k from FaceWordBinding.scaled_agree (mem_range.mp mem)]
  change (signed64 (bytes w 0 8):ℝ) ≤ -(∑ k ∈ range 500,(trueX (originalFactors b.block p i) d k:ℝ)^2)/64 at tr
  rw [tx] at tr
  have muEq : (∑ v : Fin 20,M v*(2*Real.pi))*2^36 =
      ∑ j ∈ range 20,(trueMu (originalFactors b.block p i) d j:ℝ)*Real.pi*2048 := by
    rw [sum_mul,← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by dsimp [M,vertexPayment,d]; ring
  change (signed64 (bytes w 8 8):ℝ) ≤ -(∑ j ∈ range 20,(trueMu (originalFactors b.block p i) d j:ℝ)*Real.pi*2048) at angle
  rw [←muEq] at angle
  change (∑ f : Fin 36,(bookFace w f:ℝ))/2^36 ≤ (∑ k : Fin 190, if classNo m.mask k=0 then price Y u d k else 0) + ∑ v : Fin 20,M v*(2*Real.pi) at fs
  linarith only [num,tr,angle,budget,fs]
#print axioms exclude_from_faces
end
end T20.FaceQueue
