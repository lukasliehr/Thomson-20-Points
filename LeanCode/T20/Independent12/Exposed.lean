import T20.Independent12.ExposedHead
namespace T20.Rank.Traverse.Exposed
open FaceTile FacePlan Tile Bulk FaceBinning Routing FaceWide PriceCache
noncomputable section
set_option maxHeartbeats 30000
set_option maxRecDepth 80000
set_option Elab.async false
def cost (check : (Axis → Nat) → Kernel.Table → List FaceTile.Group → Bool) (W : A → Nat) (t : Tape) (w : Pointer) :=
  if h : w.stage.val < 4 then
    let d : Level := ⟨w.stage.val,h⟩
    decide (LowPos d.val w.pos) &&
      (t.inactive w.start == 0 || blank t w.start d.val w.pos) &&
      (t.length w.start == 0 ||
        Unrolled.packGroups (t.groups w.start) fun gs =>
        FaceSparse.Sliced.cache3 (cut W w.stage w.pos) fun lines =>
          check lines (table d w.pos) gs)
  else true


theorem price_copy (F : Face) (W : A → ℕ) (t : Tape) :
    cost (Fast.calculate F) W t = PriceCache.price F W t := by
  funext w
  unfold cost PriceCache.price
  rfl

def combined (F : Face) (W : A → Nat) (v : Tape) :=
  forced F fun m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b =>
    guard m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b &&
      FaceSparse.Sliced.cache3 W fun z =>
        CAP.Enum.allBelow (fun j => atPointer (v.pointer j) (cost (scalar m0 m1 m2 l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 b) z v)) v.size

theorem combined_ok {F : Face} {W : A → Nat} {v : Tape} (ok : combined F W v = true) :
    (FaceSparse.Sliced.cache3 W fun z =>
      CAP.Enum.allBelow (fun j => atPointer (v.pointer j) (PriceCache.price F z v)) v.size) = true := by
  unfold combined at ok
  rw [forced_eq] at ok
  obtain ⟨m,u⟩ := Bool.and_eq_true_iff.mp ok
  simp only [scalar_eq F m,price_copy] at u
  exact u

def inspect (r : R) (f : Fin 36) (t : Tape) :=
  lockTape t (combined (template r f) (Bulk.lineWord r f))

theorem inspect_ok {r f t} (h : inspect r f t = true) : smallRow r f t = true := by
  rw [inspect,lockTape_eq] at h
  rw [← PriceCache.row_eq, PriceCache.row, lockTape_eq, lockFace_eq]
  exact combined_ok h

def batch (r : R) (s : Fin 36 → Tape) := FaceEnum.all fun f => inspect r f (s f)
theorem verified {r s} (ok : batch r s = true) : smallSheet r s :=
  fun f => inspect_ok ((FaceEnum.all_spec _).mp ok f)
#print axioms verified
end
end T20.Rank.Traverse.Exposed
