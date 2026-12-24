import T20.FaceTileWindow
import CAP.Core.Force
namespace T20.FaceTile
noncomputable section
def combine (n : Fin 16 → ℤ) (e : Fin 19 → ℤ) (k : Fin 19) : ℤ :=
  if h : k.val<3 then n ⟨k.val,by omega⟩-e ⟨1+k.val,by omega⟩
  else if h : k.val<6 then n ⟨k.val-3,by omega⟩+e ⟨4+(k.val-3),by omega⟩
  else if h : k.val<18 then -(n ⟨4+(k.val-6),by omega⟩+e ⟨7+(k.val-6),by omega⟩)
  else n 3+e 0
def fieldRow (v e : Nat) (z : Bin) (k : Fin 19) :=
  combine (fun a => FacePilot.signed v 32 (16*z.val+a.val)) (fun a => FacePilot.signed e 32 (19*z.val+a.val)) k

theorem field_row (l : Layer) (t : Position) (c : Corner) (r : Fin 64) (z : Bin) (k : Fin 19) :
    fieldRow (nodeRow l t c r) (errRow l t r) z k = featureAt (original l t) c k (lane r z) := by
  have ne : (fun a : Fin 16 => FacePilot.signed (nodeRow l t c r) 32 (16*z.val+a.val)) =
      fun a => readN l t (lane r z) c a.val := funext (node_row_eq l t c r z)
  have ee : (fun a : Fin 19 => FacePilot.signed (errRow l t r) 32 (19*z.val+a.val)) =
      fun a => readE l t (lane r z) a.val := funext (err_row_eq l t r z)
  rw [fieldRow,ne,ee]
  unfold combine featureAt
  split_ifs with a b d
  · simp only [original,Fin.val_ofNat,Nat.mod_eq_of_lt a]
  · simp only [original,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : k.val-3<3)]
  · simp only [original,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega : k.val-6<12)]
  · rfl
def rowPass (l : Layer) (t : Position) (u : Payload) (c : Corner) (r : Fin 64) :=
  CAP.frcN (nodeRow l t c r) fun node =>
  CAP.frcN (errRow l t r) fun err =>
  decide (∀ k : Fin 19, CAP.frcN (window (u c k) 96 (8*r.val) 8) (fun v =>
    decide (∀ z : Bin, (CAP.slot 96 v z.val:ℤ)-2^33 = fieldRow node err z k)) = true)

def colWidth (u : Payload) (c : Corner) := ∀ k, u c k < 2^(96*512)
def cornerPass (l : Layer) (t : Position) (u : Payload) (c : Corner) :=
  colWidth u c ∧ ∀ r : Fin 64,rowPass l t u c r = true
private theorem frcEq {α} (x : Nat) (f : Nat → α) : CAP.frcN x f=f x := rfl

theorem columns_of_rows (l : Layer) (t : Position) (u : Payload) (h : ∀ c,cornerPass l t u c) :
    Columns u (original l t) := by
  intro c k
  refine ⟨(h c).1 k,?_⟩
  intro j
  let r : Fin 64 := ⟨j.val/8,by omega⟩
  let z : Bin := ⟨j.val%8,by omega⟩
  have atJ : lane r z=j := Fin.ext (by dsimp [r,z,lane]; omega)
  have p := (h c).2 r
  simp only [rowPass,frcEq,decide_eq_true_eq] at p
  have q := p k z
  rw [window_slot _ _ _ _ _ z.isLt,field_row,atJ] at q
  have ix : 8*r.val+z.val=j.val := congrArg Fin.val atJ
  rwa [ix] at q
#print axioms columns_of_rows
end
end T20.FaceTile
