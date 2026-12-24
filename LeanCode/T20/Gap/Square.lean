import T20.Gap.Frame
import T20.HullTangentFrame

/-! Integrate the two linear terms at a root against the full bordered
matrix, with independent real and imaginary offsets. -/
noncomputable section
namespace T20.Gap
open Matrix Finset Rank T20.Inner T20.Separation CAP.ThreePoint

variable {w : Witness} {Y : Config} {i : I}

theorem block_pos (hw : w ∈ witnesses) (m : Mode) : (block w m).matrix.PosDef := by
  have he := congrArg List.length (specification hw).2.2.1
  rw [List.length_map] at he
  have hm : m.val < w.blocks.length := by rw [he];unfold dimensions;split <;> exact m.isLt
  apply positive hw
  simp only [block,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hm,Option.getD_some]
  exact List.getElem_mem hm

theorem pairing_smul (b : Block) (r s : ℝ) (x y : Vec b) :
    pairing b (r • x) (s • y) = (r*s) * pairing b x y := by
  simp only [pairing,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

def J (b : Block) (x e : Vec b) := pairing b x e + pairing b e x

theorem expansion {b : Block} (h : b.matrix.PosDef) (x : I → Vec b) (e : Vec b) :
    (∑ k, J b (x k) e) - pairing b e e ≤ ∑ j, ∑ k, pairing b (x j) (x k) :=
  have affine (u : Vec b) : J b u e - pairing b e e ≤ pairing b u u :=
    have hn := h.posSemidef.dotProduct_mulVec_nonneg (u - e)
    by
      simp only [star_trivial,mulVec_sub,sub_dotProduct,dotProduct_sub] at hn
      unfold J
      linarith only [show 0 ≤ pairing b u u - pairing b e u - (pairing b u e - pairing b e e) from hn]
  by
    rw [sum_comm (f := fun i j => pairing b (x i) (x j))]
    simpa only [J,pairing,sum_add_distrib,mulVec_sum,sum_dotProduct,dotProduct_sum]
      using affine (∑ k, x k)

def radial (Y : Config) (i j : I) (b : Block) (m : Mode) : Vec b :=
  if i = j then 0 else basis b m (gram Y i j)

def modeRoot (Y : Config) (i : I) (b : Block) (m : Mode) (j k : I) :=
  Inner.Q m (gram Y i j) (gram Y i k) (gram Y j k) *
    pairing b (radial Y i j b m) (radial Y i k b m)

def signal (b : Block) (m : Mode) (e g u : Vec b) (v : ℂ) :=
  J b ((v^m.val).re • u) e + J b ((v^m.val).im • u) g

theorem mode_le {b : Block} (h : b.matrix.PosDef) (m : Mode)
    (e g : Vec b) {p : I → ℂ}
    (hp : ∀ j k, Inner.Q m (gram Y i j) (gram Y i k) (gram Y j k) =
      (p j ^ m.val).re * (p k ^ m.val).re + (p j ^ m.val).im * (p k ^ m.val).im) :
    (∑ k, signal b m e g (radial Y i k b m) (p k)) - (pairing b e e + pairing b g g) ≤
      ∑ j, ∑ k, modeRoot Y i b m j k := by
  have a := expansion h (fun k => (p k ^ m.val).re • radial Y i k b m) e
  have d := expansion h (fun k => (p k ^ m.val).im • radial Y i k b m) g
  simp only [signal, sum_add_distrib,modeRoot,hp,add_mul]
  simp only [pairing_smul] at a d
  linarith only [a,d]

def slice (w : Witness) (Y : Config) (i : I) := ∑ j, ∑ k, roots w Y i j k

theorem slice_eq (w : Witness) (Y : Config) (i : I) :
    slice w Y i = ∑ m, ∑ j, ∑ k, modeRoot Y i (block w m) m j k := by
  rw [slice,sum_comm (f := fun m j => ∑ k, modeRoot Y i (block w m) m j k)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (f := fun m k => modeRoot Y i (block w m) m j k)]
  refine sum_congr rfl fun k _ => ?_
  by_cases a : i = j
  · simp [roots,a,modeRoot,radial,pairing]
  by_cases d : i = k
  · simp [roots,d,modeRoot,radial,pairing]
  simp only [roots,root,modeRoot,radial,if_neg a,if_neg d,if_neg (not_or.mpr ⟨a,d⟩)]

theorem slice_pos (ha : admissible Y) (hw : w ∈ witnesses) (i : I) :
    0 ≤ slice w Y i := by
  obtain ⟨q⟩ := CaseGeometry.tangent_frame (Y i) (ha.2 i)
  let p := fun j => q.project (Y j)
  have frame : Frame Y i p := fun j k => by
    simpa only [Complex.mul_re,Complex.conj_re,Complex.conj_im,mul_neg,sub_neg_eq_add] using! q.dot (Y j) (Y k)
  have hp (m : Mode) := fun j k => frame.harmonic ha j k m.val
  rw [slice_eq]
  refine sum_nonneg fun m _ => ?_
  simpa only [signal,J,pairing,mulVec_zero,dotProduct_zero,zero_dotProduct,add_zero,
    sum_const_zero,sub_zero] using mode_le (block_pos hw m) m 0 0 (hp m)

end T20.Gap
