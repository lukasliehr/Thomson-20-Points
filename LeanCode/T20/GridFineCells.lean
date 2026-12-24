import T20.AngleCuts8
import T20.FaceBinning
namespace T20.FineCells
noncomputable section
open AngleCells CertRange

def box (m i : ℕ) : R := ⟨FaceBinning.qk m i,FaceBinning.qk m (i+1)⟩
def scale : ℕ := 2^24
def unsigned (data index : ℕ) := (data >>> (32*index)) &&& (2^32-1)
def signed (data index : ℕ) := Support8.readI32 data index
def field (m j k w data : ℕ) := signed data ((j*(4*m)+k)*19+w)
def recip (m j k d : ℕ) : ℚ := ((((d >>> (64*(j*(4*m)+k))) &&& (2^64-1)):ℕ):ℚ)/(2^40)
def angular (m i j k data invData : ℕ) : Prop :=
  0 ≤ field m j k 0 data →
    let u := box m i; let v := box m j; let w := box m k
    let r := recip m j k invData
    detPass u v w r ∧ ∀ a : Fin 3, ∀ neg : Bool,
      let xyz := rot u v w a
      budget neg xyz.1 xyz.2.1 xyz.2.2 r ≤ (field m j k ((if neg then 4 else 1)+a.val) data:ℚ)
instance (m i j k d e) : Decidable (angular m i j k d e) := by unfold angular; infer_instance

def support (x y z : ℚ) := Support8.supportQ x y z
def errQ (u v w : R) : ℚ := ((u.hi-u.lo)^2+(v.hi-v.lo)^2+(w.hi-w.lo)^2)/4
def cornerR (u v w : R) (c : Fin 8) := support (endpoint u (c.val.testBit 0)) (endpoint v (c.val.testBit 1)) (endpoint w (c.val.testBit 2))
def weak (m i j k : ℕ) := (i < m ∧ j < m) ∨ (j < m ∧ k < m) ∨ (k < m ∧ i < m)
instance (m i j k) : Decidable (weak m i j k) := by unfold weak; infer_instance
def supportCell (m i j k data : ℕ) : Prop :=
  let u := box m i; let v := box m j; let w := box m k
  if field m j k 0 data < 0 then
    weak m i j k ∨ ∀ c : Fin 8, cornerR u v w c + errQ u v w < 0
  else errQ u v w ≤ (field m j k 0 data:ℚ)/scale
instance (m i j k d) : Decidable (supportCell m i j k d) := by unfold supportCell; dsimp; infer_instance
def supportNode (m i j k row : ℕ) : Prop :=
  support (FaceBinning.qk m i) (FaceBinning.qk m j) (FaceBinning.qk m k) ≤ (signed row (k*16+3):ℚ)/scale
instance (m i j k d) : Decidable (supportNode m i j k d) := by unfold supportNode; infer_instance
end
end T20.FineCells
