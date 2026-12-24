import T20.FaceRouteLocal
import T20.FaceMeshTriangle
namespace T20.FaceRoute
open FaceQueue FaceWordBinding FaceGraph Routing
noncomputable section
def start (c : LocalCase) := originalOffset c.book.book.block c.page.original c.i
def code (c : LocalCase) := bytes c.book.book.block.faceData (start c+1) 1
def nCoeff (c : LocalCase) := if code c<4 then 736 else 952
def nPayload (c : LocalCase) := (nCoeff c*(degree c+2)+7)/8

theorem raw (c : LocalCase) : (rawSeed c).root=bytes c.book.book.block.faceData (start c+1) (2+nPayload c) := by
  simp only [rawSeed,FaceRoot.atSeed,nPayload,nCoeff,code,start,degree,originalDegree,originalOffset,c.sameBlock]
  rfl
private theorem nestB (v off len j n : Nat) (h : j+n≤len) :
    bytes (bytes v off len) j n=bytes v (off+j) n := by
  change readBits (readBits v (8*off) (8*len)) (8*j) (8*n)=_
  rw [nested _ _ _ _ _ (by omega),← Nat.mul_add];rfl

theorem seed_degree (c : LocalCase) : FaceTile.seedDegree (rawSeed c)=degree c := by
  rw [FaceTile.seedDegree,raw,nestB _ _ _ _ _ (by omega)];rfl
theorem seed_code (c : LocalCase) : FaceTile.seedCode (rawSeed c)=code c := by
  rw [FaceTile.seedCode,raw,nestB _ _ _ _ _ (by omega),Nat.add_zero];rfl
theorem topology (c : LocalCase) : (rawSeed c).topology=(mesh c).faces := by
  change (FaceGraph.row c.graph (bytes c.page.original.address (126*c.i.val) 4-c.graph.block.first)).faces=_
  rw [c.graphIndex,Nat.add_sub_cancel_left];rfl
theorem face_vertices (c : LocalCase) (f : Facet) (a : FaceGraph.Axis) :
    FaceTile.third (rawSeed c) f a=(cornerV (mesh c) f a).val := by
  rw [FaceTile.third,topology, vindex (certified c)];rfl
theorem face_edge (c : LocalCase) (f : Facet) (a : FaceGraph.Axis) :
    FaceTile.edgeId (rawSeed c) f a=(edgeAt (mesh c) f a).val := by
  rw [FaceTile.edgeId,topology,edgeAt,(geomValues (certified c) 0 _).1,edge]
  congr 1
  dsimp [oAt];omega
theorem face_sign (c : LocalCase) (f : Facet) (a : FaceGraph.Axis) :
    FaceTile.sign (rawSeed c) f a=(signId (mesh c) (oAt f a)).val := by
  rw [FaceTile.sign,topology,(geomValues (certified c) 0 _).2.1,side];congr 1;dsimp [oAt];omega

private theorem rawField_is (u d j : Nat) : Pair.rawField u (d+1) j=(readBits u ((d+2)*j) (d+2):ℤ)-2^(d+1) := rfl
private theorem payload_bits (c : LocalCase) {j : Nat} (hj : j<nCoeff c) :
    readBits ((rawSeed c).root >>> 16) ((degree c+2)*j) (degree c+2) =
      readBits c.book.book.block.faceData (8*(start c+3)+(degree c+2)*j) (degree c+2) := by
  let d := degree c
  have bound := limit j (nCoeff c) d hj
  change _ ≤ 8*nPayload c at bound
  rw [raw]
  have sh (v : Nat) : readBits (v >>> 16) ((d+2)*j) (d+2)=readBits v (16+(d+2)*j) (d+2) := by unfold readBits;rw [Nat.shiftRight_add]
  rw [sh]
  change readBits (readBits _ (8*(start c+1)) (8*(2+nPayload c))) (16+(d+2)*j) (d+2) = _
  have room : 16+(d+2)*j+(d+2) ≤ 8*(2+nPayload c) := by rw [Nat.mul_succ] at bound; omega
  rw [nested _ _ _ _ _ room,show 8*(start c+1)+(16+(d+2)*j)=8*(start c+3)+(d+2)*j by omega]
theorem raw_gram (c : LocalCase) {j : Nat} (hj : j<500) :
    Pair.rawField ((rawSeed c).root >>>16) (degree c+1) j = Pair.rawField (gramBits c) (degree c+1) j := by
  have enough : j<nCoeff c := by unfold nCoeff;split <;> omega
  rw [rawField_is,payload_bits c enough]
  exact (pair_raw c.book.book.block.faceData (start c+3) _ (degree c) j (limit j 500 (degree c) hj)).symm
private theorem digit_eq (u w j : Nat) : FacePilot.slot u w j=readBits u (w*j) w := by
  unfold FacePilot.slot readBits
  rw [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.mul_comm j w]
theorem raw_weight (c : LocalCase) (i : Fin 20) : (FaceTile.weight (rawSeed c) (500+i.val):ℝ)/2^26 = mu c i := by
  have n : 500+i.val<nCoeff c := by unfold nCoeff; split <;> omega
  have sh (v : Nat) (d : Nat) : limb (v >>> (500*(d+2))) (d+2) ((1 <<< (d+2))-1) i.val =
      readBits v ((d+2)*(500+i.val)) (d+2) := by unfold limb readBits;rw [← Nat.shiftRight_add,show 500*(d+2)+(d+2)*i.val = (d+2)*(500+i.val) by ring]
  have u : 500+i.val<520 := by omega
  have get := limit (500+i.val) 520 (degree c) u
  have val : FaceTile.weight (rawSeed c) (500+i.val) = trueMu (originalFactors c.book.book.block c.page.original c.i) (degree c) i := by
    simp only [FaceTile.weight,seed_degree,seed_code]
    change (if nCoeff c ≤ 500+i.val then 0 else _)=_
    rw [if_neg (not_le.mpr n)]
    simp only [if_neg (by omega : ¬500+i.val<500),if_pos u,digit_eq,payload_bits c n,trueMu]
    rw [sh]
    simp only [sig,Nat.one_shiftLeft,Nat.cast_pow,Nat.cast_ofNat]
    have x : originalFactors c.book.book.block c.page.original c.i = readBits c.book.book.block.faceData (8*(start c+3)) (8*((520*(degree c+2)+7)/8)) := rfl
    rw [x,nested _ _ _ _ _ (by simpa only [Nat.mul_succ] using get)]
  rw [val];rfl
#print axioms raw_weight
end
end T20.FaceRoute
