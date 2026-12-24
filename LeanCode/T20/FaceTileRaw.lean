import T20.FaceTile
import T20.FacePilot
namespace T20.FaceTile
set_option maxRecDepth 20000
open Finset
noncomputable section

structure Layer where
  bins : Nat
  node : Nat → Nat
  error : Nat → Nat
structure Position where
  x : Nat
  y : Nat
  z : Nat

def index (j : Lane) (a : Axis) : Bin := Fin.ofNat 8 (if a=0 then j.val/64 else if a=1 then j.val/8 else j.val)
def cubeIndex (p : Position) (j : Lane) (a : Axis) := (if a=0 then p.x else if a=1 then p.y else p.z)*8+(index j a).val
def nodeIndex (p : Position) (j : Lane) (c : Corner) (a : Axis) := cubeIndex p j a+(c.val.testBit a.val).toNat
def readN (l : Layer) (p : Position) (j : Lane) (c : Corner) (w : Nat) :=
  FacePilot.signed (l.node (nodeIndex p j c 0)) 32 (((nodeIndex p j c 1)*(l.bins+1)+nodeIndex p j c 2)*16+w)
def readE (l : Layer) (p : Position) (j : Lane) (w : Nat) :=
  FacePilot.signed (l.error (cubeIndex p j 0)) 32 (((cubeIndex p j 1)*l.bins+cubeIndex p j 2)*19+w)
def original (l : Layer) (p : Position) : Row where
  anglePos c a j := readN l p j c a.val - readE l p j (1+a.val)
  angleNeg c a j := readN l p j c a.val + readE l p j (4+a.val)
  chord c k j := -(readN l p j c (4+k.val)+readE l p j (7+k.val))
  support c j := readN l p j c 3 + readE l p j 0
  coord := index

private theorem i32 (v k : Nat) : |FacePilot.signed v 32 k| ≤ 2^31 := by
  unfold FacePilot.signed
  have h : FacePilot.slot v 32 k < 2^32 := Nat.mod_lt _ (by decide)
  dsimp only
  split <;> exact abs_le.mpr ⟨by omega,by omega⟩

theorem data_bounds (l : Layer) (p : Position) : DataBounds (original l p) := by
  have nv (j c k) : |readN l p j c k| ≤ 2^31 := i32 .. 
  have ev (j k) : |readE l p j k| ≤ 2^31 := i32 ..
  refine ⟨fun c a j => ?_,fun c a j => ?_,fun c k j => ?_,fun c j => ?_⟩
  · have h := abs_le.mp (nv j c a.val); have e := abs_le.mp (ev j (1+a.val))
    exact abs_le.mpr ⟨by change _ ≤ readN _ _ _ _ _-readE _ _ _ _; omega,by change readN _ _ _ _ _-readE _ _ _ _ ≤ _; omega⟩
  · have h := abs_le.mp (nv j c a.val); have e := abs_le.mp (ev j (4+a.val))
    exact abs_le.mpr ⟨by change _ ≤ readN _ _ _ _ _+readE _ _ _ _; omega,by change readN _ _ _ _ _+readE _ _ _ _ ≤ _; omega⟩
  · have h := abs_le.mp (nv j c (4+k.val)); have e := abs_le.mp (ev j (7+k.val))
    exact abs_le.mpr ⟨by change _ ≤ -(readN _ _ _ _ _+readE _ _ _ _); omega,by change -(readN _ _ _ _ _+readE _ _ _ _) ≤ _; omega⟩
  · have h := abs_le.mp (nv j c 3); have e := abs_le.mp (ev j 0)
    exact abs_le.mpr ⟨by change _ ≤ readN _ _ _ _ _+readE _ _ _ _; omega,by change readN _ _ _ _ _+readE _ _ _ _ ≤ _; omega⟩

abbrev Payload := Corner → Fin 19 → Nat
def centered (w : Nat) := (w:ℤ)-2^33*unit
def featureAt (r : Row) (c : Corner) (k : Fin 19) :=
  if k.val<3 then r.anglePos c (Fin.ofNat 3 k.val)
  else if k.val<6 then r.angleNeg c (Fin.ofNat 3 (k.val-3))
  else if k.val<18 then r.chord c (Fin.ofNat 12 (k.val-6)) else r.support c

def Packed (u : Nat) (v : Lane → ℤ) := u<2^(96*512) ∧ ∀ j,(CAP.slot 96 u j.val:ℤ)-2^33=v j
theorem rep_of_packed {u : Nat} {v : Lane → ℤ} (h : Packed u v) : represents (centered u) v := by
  have e := congrArg (fun k : Nat => (k:ℤ)) (CAP.packSum_slot 96 512 u h.1)
  have col : (u:ℤ) = ∑ j : Lane,(CAP.slot 96 u j.val:ℤ)*basis j := by
    unfold basis
    rw [Fin.sum_univ_eq_sum_range (fun x : Nat => (CAP.slot 96 u x:ℤ)*(2:ℤ)^(96*x)) 512]
    simpa only [CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using e.symm
  have h1 := oneR
  unfold represents at *
  unfold centered
  rw [col,h1,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by rw [← h.2 j]; ring
abbrev Stripes := Axis → Bin → Nat
def decode (u : Payload) (s : Stripes) : Raw where
  anglePos c a := centered (u c ⟨a.val,by omega⟩)
  angleNeg c a := centered (u c ⟨3+a.val,by omega⟩)
  chord c k := centered (u c ⟨6+k.val,by omega⟩)
  support c := centered (u c 18)
  indicator a q := centered (s a q)

def Columns (u : Payload) (r : Row) := ∀ c k,Packed (u c k) (featureAt r c k)
def StripeValues (s : Stripes) := ∀ a q,Packed (s a q) (fun j => if index j a=q then 1 else 0)
theorem decoded (p : Layer) (t : Position) (u : Payload) (s : Stripes) (hc : Columns u (original p t)) (hs : StripeValues s) :
    Source (decode u s) (original p t) := by
  have k0 (c : Corner) (a : Axis) := rep_of_packed (hc c ⟨a.val,by omega⟩)
  have k3 (c : Corner) (a : Axis) := rep_of_packed (hc c ⟨3+a.val,by omega⟩)
  have k6 (c : Corner) (k : Angle) := rep_of_packed (hc c ⟨6+k.val,by omega⟩)
  refine ⟨fun c a => ?_,fun c a => ?_,fun c k => ?_,fun c => ?_,fun a q => rep_of_packed (hs a q)⟩
  · simpa only [decode,featureAt,if_pos a.isLt,show Fin.ofNat 3 a.val=a from Fin.ext (Nat.mod_eq_of_lt a.isLt)] using k0 c a
  · simpa only [decode,featureAt,if_neg (by omega : ¬3+a.val<3),if_pos (by omega : 3+a.val<6),Nat.add_sub_cancel_left,
      show Fin.ofNat 3 a.val=a from Fin.ext (Nat.mod_eq_of_lt a.isLt)] using k3 c a
  · simpa only [decode,featureAt,if_neg (by omega : ¬6+k.val<3),if_neg (by omega : ¬6+k.val<6),if_pos (by omega : 6+k.val<18),
      Nat.add_sub_cancel_left,show Fin.ofNat 12 k.val=k from Fin.ext (Nat.mod_eq_of_lt k.isLt)] using k6 c k
  · exact rep_of_packed (hc c 18)
#print axioms decoded
end
end T20.FaceTile
