import T20.Gap.Ranges
namespace T20.Gap.Marked
open Finset
noncomputable section

theorem border_sum (b : Block) (v e : Vec b) :
    (∑ i, e i * ∑ j, (b.matrix i j + b.matrix j i) * v j) = J b v e := by
  have H : (∑ i, ∑ j, e i * (b.matrix j i * v j)) = ∑ i, ∑ j, v i * (b.matrix i j * e j) := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [J,pairing,dotProduct,Matrix.mulVec,add_mul,sum_add_distrib,mul_add,mul_sum]
  rw [H,add_comm]

def noSine (w : Witness) (m : Mode) : Bool :=
  let b := block w m
  if hi : w.force.length+2-m.val < b.par.n then
    if m.val < w.force.length+1 then
      let i : Fin b.par.n := ⟨w.force.length+2-m.val,hi⟩
      let g := CAP.PSD.gram b.par b.rows
      (List.finRange b.par.n).all fun j =>
        if j.val < b.par.n-(if m.val=0 then 1 else 2) then
          (g i j == 0) && (g j i == 0) else true
    else true
  else true

def test : Bool := witnesses.all fun w => (List.finRange 16).all (noSine w)
set_option maxRecDepth 26000 in
set_option maxHeartbeats 0 in
theorem checked : test = true := by decide +kernel

theorem silent {w : Witness} (hw : w ∈ witnesses) (m : Mode) : noSine w m = true :=
  List.all_eq_true.mp (List.all_eq_true.mp checked w hw) m (List.mem_finRange _)

#print axioms checked
#print axioms silent
end
end T20.Gap.Marked
