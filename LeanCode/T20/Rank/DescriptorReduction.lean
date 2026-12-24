import T20.Rank.PriceRegistry
import T20.Rank.Physical
import CAP.Core.PackedLemmas
namespace T20.Rank
open Routing FaceQueue FaceBinning CaseGeometry
noncomputable section
private theorem signed_word (w p i : Nat) (h : i<952) :
    FacePilot.signed (bytes w p 3808) 32 i =
      let q := bytes w (p+4*i) 4
      if q<2^31 then (q:ℤ) else (q:ℤ)-2^32 := by
  have raw : FacePilot.slot (bytes w p 3808) 32 i = bytes w (p+4*i) 4 := by
    unfold FacePilot.slot bytes
    simp only [Nat.one_shiftLeft,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
    rw [show i*32=32*i by omega]
    have mod := CAP.slot_mod 32 (w/2^(8*p)) 952 i h
    simp only [CAP.slot_eq] at mod
    rw [show 8*3808=32*952 by decide,mod,Nat.div_div_eq_div_mul,← pow_add,show 8*p+32*i=8*(p+4*i) by omega]
  simp only [FacePilot.signed,raw]

theorem actual_matrix {f : Fin 5} {j : Nat} (u : BoundRequest f j) :
    ∃ r : Fin 1169, fileFor r=f ∧ entryPos r=source f j ∧ entryLevel r=level (rawEntry f j) ∧
      entryDomain r=domain (rawEntry f j) ∧ ∀ l : Fin 952,
      FacePilot.signed (matrixFor r) 32 l= factor f j l := by
  obtain ⟨r,_,hf,off,lev,box,_⟩ := bound_address u
  have file : fileFor r=f := Fin.ext (by change entryFile r%5=f.val; rw [hf,Nat.mod_eq_of_lt f.isLt])
  refine ⟨r,file,off,lev,box,?_⟩
  intro l; rw [matrixFor,file,off,signed_word _ _ _ l.isLt]; rfl

def RecordGoal (r : Fin 1169) : Prop := ∀ Y : Config, admissible Y → stationary Y →
  ∀ h : Hull (maskFor r) Y, Fits (assignment h (edges (graphId (fileFor r)))) (entryDomain r) →
      150881568334/(10:ℝ)^9 < energy Y

theorem original_tree_exclusions (prices : ∀ r : Fin 1169, RecordGoal r) :
    (∀ Y : Config, admissible Y → stationary Y → Hull TerminalDomain.mask3 Y → lowEnergy Y → False) ∧
    (∀ Y : Config, admissible Y → stationary Y → Hull TerminalDomain.mask4 Y → lowEnergy Y → False) := by
  apply both_rows
  intro f j h
  obtain ⟨r,hf,_,_,hb,_⟩ := actual_matrix h
  have cert := prices r
  unfold RecordGoal maskFor at cert
  rw [hf,hb] at cert
  exact cert
#print axioms original_tree_exclusions
end
end T20.Rank
