import T20.OctaShape
namespace T20.Octa.Shapes
open TerminalDomain CaseGeometry
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 30000

def ordPair (i j : Fin 20) := (min i j,max i j)
def left (n : Nat) := if n=2 then 1 else 0
def right (n : Nat) := if n=0 then 1 else 2

def labelOK (t : Fin 1140) : Prop :=
  (∀ a : Fin 3, e t a = ordPair (v t (left a)) (v t (right a)) ∧ invAxis t (axis t a) = a.val ∧ axis t (invAxis t a) = a.val) ∧
  (∀ a : Fin 3, let p := e t a; p.1 < p.2 ∧ p.1 ≠ v t (2-a.val) ∧ p.2 ≠ v t (2-a.val)) ∧
  (∀ a : Fin 3, v t a ∈ [(coords t).1,(coords t).2.1,(coords t).2.2]) ∧
  v t 0 ≠ v t 1 ∧ v t 1 ≠ v t 2 ∧ v t 2 ≠ v t 0 ∧ classId t < 175

instance (t : Fin 1140) : Decidable (labelOK t) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def sourceCoordinate (t : Fin 1140) (Y : Config) (n : Nat) :=
  coordinate t (axis t n) Y

theorem coord_sorted (t : Fin 1140) (n : Nat) (Y : Config) :
    sourceCoordinate t Y n = normCoord (e t n).1 (e t n).2 (product Y (e t n).1 (e t n).2) := by
  unfold sourceCoordinate coordinate e
  generalize axisPair t (axis t n) = p
  cases p
  rfl

theorem point_eq {t : Fin 1140} (ht : labelOK t) (Y : Config) (a : Fin 3) :
    sourceCoordinate t Y a = normProduct Y (v t (left a)) (v t (right a)) := by
  rw [coord_sorted,(ht.1 a).1]
  unfold normProduct ordPair
  by_cases h : v t (left a) ≤ v t (right a)
  · simp [min_eq_left h,max_eq_right h]
  · have hh := (le_of_lt (lt_of_not_ge h))
    simp [min_eq_right hh,max_eq_left hh,product,real_inner_comm (Y (v t (left a))) (Y (v t (right a)))]

end
end T20.Octa.Shapes
