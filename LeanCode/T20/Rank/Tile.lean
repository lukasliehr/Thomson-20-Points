import T20.Rank.LocalPrices
import T20.Rank.EdgeComplete
import T20.Rank.EdgeSound
import T20.FaceCell
namespace T20.Rank.Tile
open Finset CaseGeometry Faces
noncomputable section

abbrev A := Fin 3
abbrev J := Fin 4
abbrev K := Fin 12
abbrev R := Fin 1169

def graph (r : R) := graphId (fileFor r)
def pick (r : R) (f : Fin 36) (a : A) := eid (graph r) (corner36 f a)
def tip (r : R) (f : Fin 36) (a : A) := third (graph r) (corner36 f a)
def axis (k : K) : A := Fin.ofNat 3 (k.val/4)
def exponent (k : K) : J := Fin.ofNat 4 (k.val%4)
def prod (r : R) (Y : Config) (e : Edge) :=
  product Y (left (graph r) e) (right (graph r) e)

def transfer (r : R) (Y : Config) (e : Edge) :=
  ∑ j : J, ((matrixWord r (520+4*e.val+j.val):ℝ)/2^28) *
    FaceEdge.feature (Fin.ofNat 11 (7+j.val)) (prod r Y e) 1

def lam (r : R) (e : Edge) (j : J) : ℤ :=
  max 0 (matrixWord r (736+4*e.val+j.val))

def power (r : R) (Y : Config) (e : Edge) (j : J) :=
  ((0.778-prod r Y e)/(0.778-0.273608))^(2*j.val+1)

def dihedral (r : R) (Y : Config) (e : Edge) :=
  ∑ j : J, ((lam r e j:ℝ)/2^26)*power r Y e j

def theta (r : R) (Y : Config) (f : Fin 36) (a : A) :=
  2^24 * angleAt (graph r) Y (corner36 f a)
def chi (r : R) (Y : Config) (f : Fin 36) (k : K) :=
  2^24 * power r Y (pick r f (axis k)) (exponent k) * chiAt (graph r) Y (corner36 f (axis k))
def radial (r : R) (Y : Config) (f : Fin 36) (a : A) :=
  charge r Y (edgeRecord (graph r) (pick r f a))/2 +
  (if sign (graph r) (corner36 f a)=0 then -1 else 1)*transfer r Y (pick r f a)

theorem dihedral_nonnegative (r : R) {Y : Config} (hy : admissible Y)
    (hs : stationary Y) (hu : lowEnergy Y) (e : Edge) : 0 ≤ dihedral r Y e := by
  have lo := ((mask_ready (graph r)).2.2.2.1 e).1
  have high : prod r Y e < 0.778 := Separation.cap0778 hy hs hu _ _ lo.ne
  apply sum_nonneg
  intro j _
  have hn : 0 ≤ (lam r e j:ℝ) := by exact_mod_cast (show 0≤lam r e j from le_max_left ..)
  exact mul_nonneg (div_nonneg hn (by norm_num))
    (pow_nonneg (div_nonneg (sub_nonneg.mpr high.le) (by norm_num)) _)

theorem indexing (a : A) (j : J) :
    axis (finProdFinEquiv (a,j))=a ∧ exponent (finProdFinEquiv (a,j))=j := by
  revert a j
  decide +kernel

#print axioms dihedral_nonnegative
end
end T20.Rank.Tile
