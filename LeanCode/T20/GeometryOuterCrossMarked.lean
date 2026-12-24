import T20.GeometryCrossingBounds
import T20.Stationary

/-! The four marked contact geometry at the C04 interface. -/
noncomputable section
namespace T20.Crossing
open T20.Separation T20.GeometryDiagonal
abbrev Label := Fin 20

def Marked (Y : Config) (i j k l : Label) : Prop :=
  Constraints (gram Y i j) (gram Y k l)
    (gram Y i k) (gram Y i l) (gram Y j k) (gram Y j l)

def Separated (Y : Config) : Prop :=
  ∀ i j, i ≠ j → gram Y i j ≤ 0.778

def ExcludeMarked : Prop := ∀ (Y : Config), admissible Y → stationary Y → Separated Y →
  ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Marked Y i j k l → 150.881568334 < energy Y

def arc (x y z : V) : Prop :=
  ∃ a : ℝ, |a| ≤ 1 ∧ blend x y a = ‖blend x y a‖ • z

theorem meet {x y p q z : V} (h : arc x y z) (h' : arc p q z) :
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ crossAt x y p q a b := by
  obtain ⟨a, ha, he⟩ := h
  exact
    let ⟨b,hb,he'⟩ := h'
    ⟨a,b,ha,hb,(congrArg (‖blend p q b‖ • ·) he).trans
      ((smul_comm _ _ z).trans (congrArg (‖blend x y a‖ • ·) he').symm)⟩

theorem no_meet (bound : ExcludeMarked) {Y : Config} (hy : admissible Y) (hs : stationary Y)
    (hc : Separated Y) (hu : energy Y ≤ 150.881568334)
    {i j k l : Label} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (h₁ : 0.425 ≤ gram Y i j) (h₂ : 0.425 ≤ gram Y k l)
    {z : V} (h : arc (Y i) (Y j) z) (h' : arc (Y k) (Y l) z) : False := by
  obtain ⟨a,b,ha,hb,he⟩ := meet h h'
  exact (not_lt.mpr hu) (bound Y hy hs hc i j k l hij hkl hik hil hjk hjl
    (geometry he (hy.2 i) (hy.2 j) (hy.2 k) (hy.2 l) ha hb
      ⟨h₁,(hc i j hij).trans (by norm_num)⟩ ⟨h₂,(hc k l hkl).trans (by norm_num)⟩
      (hc i k hik) (hc i l hil) (hc j k hjk) (hc j l hjl)))

end T20.Crossing

