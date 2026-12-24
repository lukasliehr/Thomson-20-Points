import T20.Quick.Level0
import T20.Quick.Level1
import T20.Quick.Level2
import T20.Quick.Level3
namespace T20.Quick
open T20 T20.FaceTile T20.FacePlan T20.FaceWide T20.FaceBinning T20.Rank.Traverse
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
def withTable {α : Type} (d x y z : Nat) (k : Kernel.Table → α) : α :=
  bif Nat.ble 2 d then
    (bif Nat.ble 3 d then CAP.frcN (y*8+z) fun i => level3 x i k
     else CAP.frcN (y*4+z) fun i => level2 x i k)
  else
    (bif Nat.ble 1 d then CAP.frcN (y*2+z) fun i => level1 x i k
     else CAP.frcN (y*1+z) fun i => level0 x i k)
theorem table_val {l : Level} {p : Position} (h : LowPos l.val p) :
    table l p = (bands l ⟨p.x,h.1⟩).data (p.y*2^l.val+p.z) := by
  have eq : (⟨p.x % 2^l.val,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2^l.val)) = ⟨p.x,h.1⟩ :=
    Fin.ext (Nat.mod_eq_of_lt h.1)
  exact congrArg (fun z => (bands l z).data (p.y * 2^l.val+p.z)) eq
theorem withTable_eq {α : Type} (l : Level) (p : Position) (h : LowPos l.val p) (k : Kernel.Table → α) :
    withTable l.val p.x p.y p.z k = k (table l p) := by
  rw [table_val h]
  obtain ⟨x,y,z⟩ := p
  obtain ⟨l,hl⟩ := l
  obtain ⟨hx,hy,hz⟩ := h
  dsimp only at hx hy hz ⊢
  interval_cases l
  · exact level0_eq k x (y*1+z) hx (by omega)
  · exact level1_eq k x (y*2+z) hx (by omega)
  · exact level2_eq k x (y*4+z) hx (by omega)
  · exact level3_eq k x (y*8+z) hx (by omega)
#print axioms withTable_eq
end
end T20.Quick
