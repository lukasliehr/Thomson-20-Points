import T20.Chamber.MoveMargins
namespace T20.Chamber.Move
open Finset CaseGeometry FaceBinning
noncomputable section

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

def batch (g : Fin 33) (p : Fin 8) := Fin.ofNat 263 (g.val*8+p.val)
theorem fees0 : ∀ i,marginsPass (batch 0 i) = true := by decide +kernel
theorem fees1 : ∀ i,marginsPass (batch 1 i) = true := by decide +kernel
theorem fees2 : ∀ i,marginsPass (batch 2 i) = true := by decide +kernel
theorem fees3 : ∀ i,marginsPass (batch 3 i) = true := by decide +kernel
theorem fees4 : ∀ i,marginsPass (batch 4 i) = true := by decide +kernel
theorem fees5 : ∀ i,marginsPass (batch 5 i) = true := by decide +kernel
theorem fees6 : ∀ i,marginsPass (batch 6 i) = true := by decide +kernel
theorem fees7 : ∀ i,marginsPass (batch 7 i) = true := by decide +kernel
theorem fees8 : ∀ i,marginsPass (batch 8 i) = true := by decide +kernel
theorem fees9 : ∀ i,marginsPass (batch 9 i) = true := by decide +kernel
theorem fees10 : ∀ i,marginsPass (batch 10 i) = true := by decide +kernel
theorem fees11 : ∀ i,marginsPass (batch 11 i) = true := by decide +kernel
theorem fees12 : ∀ i,marginsPass (batch 12 i) = true := by decide +kernel
theorem fees13 : ∀ i,marginsPass (batch 13 i) = true := by decide +kernel
theorem fees14 : ∀ i,marginsPass (batch 14 i) = true := by decide +kernel
theorem fees15 : ∀ i,marginsPass (batch 15 i) = true := by decide +kernel
theorem fees16 : ∀ i,marginsPass (batch 16 i) = true := by decide +kernel
theorem fees17 : ∀ i,marginsPass (batch 17 i) = true := by decide +kernel
theorem fees18 : ∀ i,marginsPass (batch 18 i) = true := by decide +kernel
theorem fees19 : ∀ i,marginsPass (batch 19 i) = true := by decide +kernel
theorem fees20 : ∀ i,marginsPass (batch 20 i) = true := by decide +kernel
theorem fees21 : ∀ i,marginsPass (batch 21 i) = true := by decide +kernel
theorem fees22 : ∀ i,marginsPass (batch 22 i) = true := by decide +kernel
theorem fees23 : ∀ i,marginsPass (batch 23 i) = true := by decide +kernel
theorem fees24 : ∀ i,marginsPass (batch 24 i) = true := by decide +kernel
theorem fees25 : ∀ i,marginsPass (batch 25 i) = true := by decide +kernel
theorem fees26 : ∀ i,marginsPass (batch 26 i) = true := by decide +kernel
theorem fees27 : ∀ i,marginsPass (batch 27 i) = true := by decide +kernel
theorem fees28 : ∀ i,marginsPass (batch 28 i) = true := by decide +kernel
theorem fees29 : ∀ i,marginsPass (batch 29 i) = true := by decide +kernel
theorem fees30 : ∀ i,marginsPass (batch 30 i) = true := by decide +kernel
theorem fees31 : ∀ i,marginsPass (batch 31 i) = true := by decide +kernel
theorem fees32 : ∀ i,marginsPass (batch 32 i) = true := by decide +kernel

theorem verified : ∀ r : Id, marginsPass r = true := by
  have all (g : Fin 33) : ∀ i,marginsPass (batch g i) = true := by
    fin_cases g
    · exact fees0
    · exact fees1
    · exact fees2
    · exact fees3
    · exact fees4
    · exact fees5
    · exact fees6
    · exact fees7
    · exact fees8
    · exact fees9
    · exact fees10
    · exact fees11
    · exact fees12
    · exact fees13
    · exact fees14
    · exact fees15
    · exact fees16
    · exact fees17
    · exact fees18
    · exact fees19
    · exact fees20
    · exact fees21
    · exact fees22
    · exact fees23
    · exact fees24
    · exact fees25
    · exact fees26
    · exact fees27
    · exact fees28
    · exact fees29
    · exact fees30
    · exact fees31
    · exact fees32
  intro r
  let g : Fin 33 := ⟨r.val/8,by omega⟩
  let p : Fin 8 := ⟨r.val%8,by omega⟩
  have eq : batch g p = r := by
    ext
    change ((r.val/8)*8+r.val%8)%263=r.val
    omega
  rw [←eq]
  exact all _ _

#print axioms verified
end
end T20.Chamber.Move
