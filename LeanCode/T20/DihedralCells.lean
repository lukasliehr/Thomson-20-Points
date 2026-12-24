import T20.DihedralRanges
import T20.DihedralRoots
import T20.FaceBinning
import T20.AngleCuts8
namespace T20.Dihedral
open CertRange
def bin (m j : Nat) : Band :=
  let a := FaceBinning.qk m j
  let b := FaceBinning.qk m (j+1)
  let l := rootWords (Fin.ofNat 65 (j*(16/m)))
  let r := rootWords (Fin.ofNat 65 ((j+1)*(16/m)))
  ⟨⟨a,b⟩,⟨(l:ℚ)/2^80,((r:ℚ)+1)/2^80⟩⟩

def budget (n : Nat) (u v w : Band) : ℚ :=
  ((u.x.hi-u.x.lo)^2*AngleCells.cost true (xr n u v w) +
   (v.x.hi-v.x.lo)^2*AngleCells.cost true (yr n u v w) +
   (w.x.hi-w.x.lo)^2*AngleCells.cost true (yr n u w v))*2^24/8

def rotated {α : Type} (u v w : α) (a : Fin 3) : α × α × α :=
  if a=0 then (u,v,w) else if a=1 then (v,w,u) else (w,u,v)

def costAt (m i j k : Nat) (a : Fin 3) (e : Fin 4) :=
  let xyz := rotated (bin m i) (bin m j) (bin m k) a
  budget (2*e.val+1) xyz.1 xyz.2.1 xyz.2.2
noncomputable def loss8 (i j k : Fin 8) (a : Fin 3) (e : Fin 4) :=
  Support8.readI32 (FacePilot.Data.err i) ((j.val*8+k.val)*19+7+4*a.val+e.val)
def check8 (i j k : Fin 8) : Prop := (0 ≤ Support8.err i j k) → ∀ a e,
   costAt 2 i j k a e ≤ (loss8 i j k a e:ℚ)
noncomputable instance (i j k : Fin 8) : Decidable (check8 i j k) := by unfold check8; infer_instance
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem bands : ∀ l : FaceBinning.Level, ∀ i : Fin (4*FaceBinning.sub l), (bin (FaceBinning.sub l) i).Good := by decide +kernel
end T20.Dihedral
