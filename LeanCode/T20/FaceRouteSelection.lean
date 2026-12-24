import T20.FaceRouteNumerical
import T20.FaceSparseFields
namespace T20.FaceRoute
open Finset FaceGraph FaceBinning FacePlan
noncomputable section
structure Sources extends Layers where
  panel : (v : Level) → Fin (1 <<< v.val) → FaceSparse.Panel
  stage : ∀ v x,(panel v x).d=v.val
  startX : ∀ v x,(panel v x).x=x.val
  columns : ∀ v x (k : Fin ((1 <<< v.val)*(1 <<< v.val))),FaceTile.Columns ((panel v x).payload k.val) (FaceTile.original (data v) (FaceSparse.pos (panel v x) k.val))
  live : ∀ (v : Level) (x y z : Fin (1 <<< v.val)),liveTest (data v) v.val ⟨x.val,y.val,z.val⟩=true

theorem posBounds (c : LocalCase) (f : Facet) (v : Level) :
    let t := tilePos c f v
    t.x<1 <<< v.val ∧ t.y<1 <<< v.val ∧ t.z<1 <<< v.val := by
  have size : ∀ v : Level,FaceSparse.size v=8*(1 <<< v.val) := by decide +kernel
  have all (a : Axis) : (localBin c f v a).val/8 < 1 <<< v.val := by
    have h := (localBin c f v a).isLt.trans_eq (size v);omega
  exact ⟨all 0,all 1,all 2⟩
def planeAt (S : Sources) (c : LocalCase) (f : Facet) (v : Level) :=
  S.panel v ⟨(tilePos c f v).x,(posBounds c f v).1⟩
def yz (c : LocalCase) (f : Facet) (v : Level) : Nat := (tilePos c f v).y*(1 <<< v.val)+(tilePos c f v).z
theorem insideYZ (c : LocalCase) (f : Facet) (v : Level) : yz c f v < (1 <<< v.val)*(1 <<< v.val) := by
  have hp := posBounds c f v
  let t := tilePos c f v
  let n := 1 <<< v.val
  change t.y*n+t.z<n*n
  have hz : t.z<n := hp.2.2
  have hy : t.y+1≤n := hp.2.1
  calc
    _ < t.y*n+n := Nat.add_lt_add_left hz _
    _ = (t.y+1)*n := by ring
    _ ≤ _ := Nat.mul_le_mul_right n hy
theorem actual_pos (S : Sources) (c : LocalCase) (f : Facet) (v : Level) :
    FaceSparse.pos (planeAt S c f v) (yz c f v)=tilePos c f v := by
  let t := tilePos c f v
  have width : FaceSparse.width (planeAt S c f v)=1 <<< v.val := by rw [FaceSparse.width,planeAt,S.stage]
  have xx : (planeAt S c f v).x=t.x := S.startX v _
  have hz := (posBounds c f v).2.2
  have pos : 0 < (1 <<< v.val : Nat) := by rw [Nat.one_shiftLeft];positivity
  rw [FaceSparse.pos,width,xx,yz,Nat.mul_comm (tilePos c f v).y (1 <<< v.val),Nat.mul_add_div pos,Nat.div_eq_of_lt hz,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hz]
def payload (S : Sources) (c : LocalCase) (f : Facet) (v : Level) := (planeAt S c f v).payload (yz c f v)
theorem real_columns (S : Sources) (c : LocalCase) (f : Facet) (v : Level) :
    FaceTile.Columns (payload S c f v) (FaceTile.original (S.data v) (tilePos c f v)) := by
  have h := S.columns v ⟨_,(posBounds c f v).1⟩ ⟨_,insideYZ c f v⟩
  change FaceTile.Columns (payload S c f v) (FaceTile.original _ (FaceSparse.pos (planeAt S c f v) (yz c f v))) at h
  rwa [actual_pos] at h
theorem actual_live (S : Sources) (c : LocalCase) (f : Facet) (v : Level) :
    liveTest (S.data v) v.val (tilePos c f v)=true := by
  have h := posBounds c f v;exact S.live v ⟨_,h.1⟩ ⟨_,h.2.1⟩ ⟨_,h.2.2⟩
#print axioms real_columns
end
end T20.FaceRoute
