import T20.Rank.PaidAll
import T20.Rank.AllMargins
import T20.Rank.EnergyLedger
namespace T20.Rank
open Faces CaseGeometry Finset FaceBinning FaceQueue
open T20.FaceLeaf0 (firstV secondV)
noncomputable section

def corner36 (f : Fin 36) (a : Fin 3) : Occ := finProdFinEquiv (f,a)
def anglePrice (r : Fin 1169) (i : Label) : ℝ := (matrixWord r (500+i.val):ℝ)*1024 / 2^36
def localPrice (r : Fin 1169) (Y : Config) (T D : Faces.Edge → ℝ) (f : Fin 36) :=
  let g := graphId (fileFor r)
  ∑ a : Fin 3,let o := corner36 f a
    charge r Y (edgeRecord g (eid g o))/2 +
      ((if sign g o=0 then -1 else 1)*T (eid g o)+anglePrice r (third g o)*angleAt g Y o-D (eid g o)*chiAt g Y o)

def coversBands (r : Fin 1169) (Y : Config) := ∀ h : Fin 190, isEdge (graphId (fileFor r)) h=false →
  inProposedBand r h (Harmonic.dot3 (Y (firstV h)) (Y (secondV h)))
def facePrices (r : Fin 1169) (Y : Config) := ∃ T D : Faces.Edge → ℝ,
  (∀ e,0≤D e) ∧ ∀ f : Fin 36, (marginWord r f:ℝ)/2^36 ≤ localPrice r Y T D f

theorem faceSum (r : Fin 1169) (Y : Config) (T D : Faces.Edge → ℝ) :
    let g := graphId (fileFor r)
    (∑ f : Fin 36,localPrice r Y T D f) =
      (∑ o : Occ,charge r Y (edgeRecord g (eid g o))/2)+
      ∑ o : Occ,((if sign g o=0 then -1 else 1)*T (eid g o)+anglePrice r (third g o)*angleAt g Y o-D (eid g o)*chiAt g Y o) := by
  dsimp only
  rw [← Finset.sum_add_distrib]
  let g := graphId (fileFor r)
  let v := fun o : Occ => charge r Y (edgeRecord g (eid g o))/2 +
    ((if sign g o=0 then -1 else 1)*T (eid g o)+anglePrice r (third g o)*angleAt g Y o-D (eid g o)*chiAt g Y o)
  have e := (finProdFinEquiv : Fin 36 × Fin 3 ≃ Occ).sum_comp v
  rw [Fintype.sum_prod_type] at e
  exact e

theorem rank_price (r : Fin 1169) (Y : Config) (hy : admissible Y) (h : Hull (maskFor r) Y)
    (bands : coversBands r Y) (pay : facePrices r Y) : 150881568334/(10:ℝ)^9 < energy Y := by
  obtain ⟨T,D,pos,terms⟩ := pay
  have b := inside_charge r (all_nonedge_checks r) Y hy bands
  have q := strict_margin r (all_margins r)
  have w := Finset.sum_le_sum (s:=univ) (fun f _ => terms f)
  rw [faceSum,←Finset.sum_div] at w
  have cor := correction (graphId (fileFor r)) Y h (anglePrice r) T D pos
  have eq : (∑ i : Label,anglePrice r i*(2*Real.pi)) =
      (∑ i∈range 20,(matrixWord r (500+i):ℝ)*Real.pi*2048)/2^36 := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    exact sum_congr rfl fun i _ => by unfold anglePrice;ring
  rw [eq] at cor
  rw [← Fin.sum_univ_eq_sum_range (fun k => (fee (pricesFor r) k:ℝ)),
    ← Fin.sum_univ_eq_sum_range (fun k => (marginWord r k:ℝ))] at q
  linarith only [cor,b,q,w]

def PriceInputs := ∀ r : Fin 1169, ∀ Y : Config, admissible Y → stationary Y →
  ∀ h : Hull (maskFor r) Y, Fits (assignment h (edges (graphId (fileFor r)))) (entryDomain r) →
    coversBands r Y ∧ facePrices r Y

theorem from_inputs (p : PriceInputs) (r : Fin 1169) : RecordGoal r := by
  intro Y hy hs h inside
  obtain ⟨b,f⟩ := p r Y hy hs h inside
  exact rank_price r Y hy h b f
#print axioms rank_price
#print axioms from_inputs
end
end T20.Rank
