import T20.FaceLeaf0Cells
import T20.FaceProjection
namespace T20.FaceLeaf0
open Finset
open ProjectionData (cols output support)
noncomputable section
def rows (s : Slab) : Nat := if s.val<9 then 81 else if s.val<26 then 289 else if s.val<34 then 64 else 256
def raw (s : Slab) :=
  if h : s.val<9 then FacePilot.Data.node ⟨s.val,h⟩
  else if h : s.val<26 then FacePilot16.Data.node ⟨s.val-9,by omega⟩
  else if h : s.val<34 then FacePilot.Data.err ⟨s.val-26,by omega⟩
  else FacePilot16.Data.err ⟨s.val-34,by omega⟩
def field (s : Slab) (j : Nat) (k : Fin 18) : Int :=
  if s.val < 26 then
    if k.val < 15 then FacePilot.signed (raw s) 32 (16*j+(if k.val < 3 then k.val else k.val+1)) else 0
  else FacePilot.signed (raw s) 32 (19*j+1+k.val)
def rawSupport (s : Slab) (j : Nat) :=
  FacePilot.signed (raw s) 32 (if s.val<26 then 16*j+3 else 19*j)
def weights (f : Facet) (s : Slab) (k : Fin 18) : Int :=
  if s.val<26 then
    if k.val<3 then mu f (Fin.ofNat 3 k.val)
    else if k.val<15 then -(lam f (Fin.ofNat 12 (k.val-3))) else 0
  else if k.val<3 then max 0 (mu f (Fin.ofNat 3 k.val))
    else if k.val<6 then max 0 (-mu f (Fin.ofNat 3 (k.val-3)))
    else lam f (Fin.ofNat 12 (k.val-6))
def binds (s : Slab) := (∀ k, cols s k < 2^(80*rows s)) ∧
  ∀ j : Fin (rows s), lane (support s) 32 j (2^31) = rawSupport s j ∧
    ∀ k, (CAP.slot 80 (cols s k) j:ℤ)-2^31 = field s j k ∧ |field s j k| ≤ 2^31
def projects (f : Facet) := ∀ s : Slab, (∑ k, |weights f s k|) ≤ 2^38 ∧
    FaceProjection.packed (rows s) (cols s) (weights f s) = (output f s:ℤ)

theorem cap_lane (bits width i : Nat) (b : ℤ) : lane bits width i b = (CAP.slot width bits i : ℤ)-b := by
  change ((bits >>> (i*width)) % 2^width:Nat) - (b:ℤ) = ((bits >>> (width*i)) &&& ((1 <<< width)-1):Nat) - (b:ℤ)
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,mul_comm i width]

theorem projection_correct (s : Slab) (f : Facet) (j : Fin (rows s))
    (hs : binds s) (hp : projects f) :
    lane (output f s) 80 j (2^70) = ∑ k, weights f s k*field s j k := by
  rw [cap_lane]
  have h := FaceProjection.proj (cols s) (weights f s) (output f s) hs.1
    (fun i hi => FaceProjection.magnitude _ _ i (fun k => by rw [(hs.2 ⟨i,hi⟩).2 k |>.1]; exact ((hs.2 ⟨i,hi⟩).2 k).2) (hp s).1)
    (hp s).2 j j.isLt
  exact h.trans (sum_congr rfl fun k _ => congrArg (weights f s k * ·) ((hs.2 j).2 k).1)
end
end T20.FaceLeaf0
