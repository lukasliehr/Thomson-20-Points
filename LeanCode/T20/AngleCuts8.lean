import T20.AngleCurvature
import T20.SupportGrid
import T20.RoutingInput
namespace T20.AngleCells
open CertRange AngleCurvature
noncomputable section
abbrev C := Support8.C
def cell8 (i : C) : R := ⟨Support8.low i,Support8.high i⟩
def invData : ℕ := fileSlice% "work/face-queue/anginv8.bin" 0 4096
def recip8 (i j k : C) : ℚ := ((((invData >>> (64*((i.val*8+j.val)*8+k.val))) &&& (2^64-1)):ℕ):ℚ)/(2^40)
def endpoint (v : R) (b : Bool) := if b then v.hi else v.lo
def dpoly (x y z : ℚ) := 1-x^2-y^2-z^2+2*x*y*z
def cornerD (u v w : R) (c : Fin 8) :=
  dpoly (endpoint u (c.val.testBit 0)) (endpoint v (c.val.testBit 1)) (endpoint w (c.val.testBit 2))
def detPass (u v w : R) (r : ℚ) : Prop :=
  0<r ∧ ∀ c : Fin 8, 1 ≤ cornerD u v w c*r^2
instance (u v w r) : Decidable (detPass u v w r) := by unfold detPass; infer_instance

def cost (neg : Bool) (r : R) : ℚ := max 0 (if neg then -r.lo else r.hi)
def budget (neg : Bool) (u v w : R) (r : ℚ) : ℚ :=
  let rr : R := ⟨0,r⟩
  let x := primaryBound u v w rr
  let y := secondBound u v w rr
  let z := secondBound u w v rr
  ((u.hi-u.lo)^2*cost neg x+(v.hi-v.lo)^2*cost neg y+(w.hi-w.lo)^2*cost neg z)*(2^24)/8+1
def rot (u v w : R) (a : Fin 3) : R × R × R := if a=0 then (u,v,w) else if a=1 then (v,w,u) else (w,u,v)
def loss8 (i j k : C) (neg : Bool) (a : Fin 3) : ℤ :=
  Support8.readI32 (FacePilot.Data.err i) ((j.val*8+k.val)*19+(if neg then 4 else 1)+a.val)
def angularCuts (i j k : C) : Prop :=
  0 ≤ Support8.err i j k → detPass (cell8 i) (cell8 j) (cell8 k) (recip8 i j k) ∧
    ∀ a : Fin 3, ∀ neg : Bool,
      let xyz := rot (cell8 i) (cell8 j) (cell8 k) a
      budget neg xyz.1 xyz.2.1 xyz.2.2 (recip8 i j k) ≤ (loss8 i j k neg a : ℚ)
instance (i j k) : Decidable (angularCuts i j k) := by unfold angularCuts; infer_instance
end
end T20.AngleCells
