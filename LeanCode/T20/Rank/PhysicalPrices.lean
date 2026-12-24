import T20.Rank.PriceRegistry
import T20.Rank.RadialColumns
import T20.FaceLeaf0PhysicalGram
namespace T20.Rank
open Finset Pair.Accounting
noncomputable section
def realFactor (u : Nat) (l : Fin 6) (a : Fin (rowRank l)) (i : Fin 20) : ℝ :=
  (FacePilot.signed u 32 ((rowOff l+a.val)*20+i.val):ℝ)/2^21

theorem matrix_floor (u : Nat) (i j : Fin 20) (l : Fin 6) :
    (matrixG u i j l:ℝ) ≤ Harmonic.gram (realFactor u l) i j * 2^28 ∧
    Harmonic.gram (realFactor u l) i j * 2^28 < (matrixG u i j l:ℝ)+1 := by
  let f := fun a => FacePilot.signed u 32 ((rowOff l+a)*20+i.val)*FacePilot.signed u 32 ((rowOff l+a)*20+j.val)
  let z := FacePilot.total f (rowRank l)
  have scale : Harmonic.gram (realFactor u l) i j * 2^28=(z:ℝ)/16384 := by
    dsimp only [z]; rw [FaceLeaf0.total_real,Harmonic.gram,sum_mul,sum_div]
    apply sum_congr rfl; intro a _
    dsimp only [realFactor,f]; push_cast; ring
  change ((z/16384:ℤ):ℝ) ≤ _ ∧ _ < ((z/16384:ℤ):ℝ)+1
  rw [scale]
  have lo : z/16384*16384 ≤ z := Int.ediv_mul_le _ (by decide)
  have hi : z<(z/16384+1)*16384 := by omega
  exact ⟨(le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast lo),(div_lt_iff₀ (by norm_num)).mpr (by exact_mod_cast hi)⟩

theorem unround (Y : Config) (hy : admissible Y) (u : Nat) (i j : Fin 20) :
    let t := Harmonic.dot3 (Y i) (Y j)
    (2:ℝ)^26*Radial.price (g u i j) t-12*2^26 ≤ 2^54*(‖Y i-Y j‖⁻¹-2*Harmonic.bandKernel Y rowRank (realFactor u) i j) := by
  let t := Harmonic.dot3 (Y i) (Y j)
  have ch : ‖Y i-Y j‖^2 = 2-2*t := by dsimp [t]; rw [norm_sub_sq_real,hy.2,hy.2,Harmonic.dot3_inner]; ring
  have chord : Dihedral.rad t = ‖Y i-Y j‖⁻¹ := by unfold Dihedral.rad; rw [← ch,Real.sqrt_sq (norm_nonneg _)]
  let L := fun l : Fin 6 => Harmonic.leg (l.val+1) t
  let Z := fun l : Fin 6 => Harmonic.gram (realFactor u l) i j
  have each (l : Fin 6) : (-2*(matrixG u i j l:ℝ))*L l-2 ≤ (-2*2^28)*(Z l*L l) := by
    have q := matrix_floor u i j l
    have b := (abs_le.mp (Harmonic.leg_abs hy i j (l.val+1) (by have := l.isLt; omega))).2
    change L l ≤ 1 at b
    change _ ≤ Z l*2^28 ∧ Z l*2^28 < _ at q
    have m := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr q.1)
    linarith only [m,q.2]
  have k := sum_le_sum (s:=univ) (fun l _ => each l)
  rw [sum_sub_distrib,← mul_sum] at k
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at k
  dsimp only
  change (2:ℝ)^26*Radial.price (g u i j) t-12*2^26 ≤ 2^54*(‖Y i-Y j‖⁻¹-2*∑ l,Z l*L l)
  simp only [Radial.price,g,Fin.cases_zero,Fin.cases_succ,Radial.p_eval,chord,Int.cast_pow,Int.cast_ofNat]
  change 2^26*(2^28*‖Y i-Y j‖⁻¹ + ∑ l : Fin 6,(-2*(matrixG u i j l:ℝ))*L l)-12*2^26 ≤ _
  linarith only [k]

def inProposedBand (r : Fin 1169) (h : Fin 190) (t : ℝ) :=
  (((lowIdx (pricesFor r) h:ℝ)-4096)/4096 ≤ t ∧ t ≤ ((highIdx (pricesFor r) h:ℝ)-4096)/4096)

theorem nonedge_price (r : Fin 1169) (ok : recordOK r=true) (h : Fin 190) (Y : Config) (hy : admissible Y)
    (ne : (Pair.adj (maskFor r) (Pair.firstLabel h)).testBit (Pair.secondLabel h)=false)
    (inside : inProposedBand r h (Harmonic.dot3 (Y (FaceLeaf0.firstV h)) (Y (FaceLeaf0.secondV h)))) :
    let i := FaceLeaf0.firstV h; let j := FaceLeaf0.secondV h
    (fee (pricesFor r) h:ℝ)/2^36 ≤ ‖Y i-Y j‖⁻¹-2*Harmonic.bandKernel Y rowRank (realFactor (matrixFor r)) i j := by
  intro i j
  let t := Harmonic.dot3 (Y i) (Y j)
  obtain ⟨a,b,ha,hb,all⟩ := price_physical (test_at ok h) ne Radial.column_entry
  have lo : Radial.point a≤t := by unfold Radial.point; rw [ha]; exact inside.1
  have hi : t≤Radial.point b := by unfold Radial.point; rw [hb]; exact inside.2
  have l := all t lo hi
  push_cast at l
  have c := unround Y hy (matrixFor r) i j
  change 2^26*Radial.price (g (matrixFor r) (Pair.firstLabel h) (Pair.secondLabel h)) t-12*2^26 ≤ _ at c
  linarith only [l,c]
#print axioms nonedge_price
end
end T20.Rank
