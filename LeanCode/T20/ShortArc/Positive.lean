import T20.ShortArc.Bounds
namespace T20.ShortArc
noncomputable section

variable {a b h t w q u v x : ℝ}
def Clear (t w q u v x : ℝ) :=
  ∀ a b h : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ h → 0 < b+h → 0 < residual a b h t w q u v x

theorem rectangle {T W Q l m r U V X : ℝ}
    (hl : corner T W Q l m X) (hr : corner T W Q U V r)
    (ht : T ≤ t) (hw : w ≤ W) (hq : q ≤ Q)
    (hu : u ∈ Set.Icc l U) (hv : v ∈ Set.Icc m V) (hx : x ∈ Set.Icc r X) :
    Clear t w q u v x := by
  intro a b h na nb nh nz
  exact lt_of_lt_of_le (between na nb nh hu hv hx (hl.pos a b h nz) (hr.pos a b h nz))
    (lower na nb nh ht hw hq)

theorem inside (ht : 0.296 ≤ t) (hw : w ≤ 0.445) (hq : q ≤ 0.445)
    (hu : u ∈ Set.Icc (0.296:ℝ) 0.778) (hv : v ∈ Set.Icc (0.296:ℝ) 0.778)
    (hx : x ∈ Set.Icc (0.425:ℝ) 0.778) : Clear t w q u v x :=
  rectangle (by norm_num [corner,minors]) (by norm_num [corner,minors]) ht hw hq hu hv hx

theorem light (ht : 0.025 ≤ t) (hw : w ≤ 0.778) (hq : q ≤ 0.445)
    (hu : u ∈ Set.Icc (0.425:ℝ) 0.445) (hv : v ∈ Set.Icc (0.425:ℝ) 0.778)
    (hx : x ∈ Set.Icc (0.4901:ℝ) 0.778) : Clear t w q u v x :=
  rectangle (by norm_num [corner,minors]) (by norm_num [corner,minors]) ht hw hq hu hv hx

theorem heavySmall (ht : -0.040 ≤ t) (hw : w ≤ 0.778) (hq : q ≤ 0.445)
    (hu : u ∈ Set.Icc (0.435:ℝ) 0.445) (hv : v ∈ Set.Icc (0.435:ℝ) 0.445)
    (hx : x ∈ Set.Icc (0.533:ℝ) 0.778) : Clear t w q u v x :=
  rectangle (by norm_num [corner,minors]) (by norm_num [corner,minors]) ht hw hq hu hv hx

theorem heavyLarge {p : ℝ} (hp : p ∈ Set.Icc (0.435:ℝ) 0.445)
    (ht : -0.040 ≤ t) (hw : w ≤ 0.778) (hq : q ≤ p)
    (hu : u ∈ Set.Icc (0.435:ℝ) p) (hv : v ∈ Set.Icc (0.435:ℝ) 0.778)
    (hx : x ∈ Set.Icc (floorSide p) 0.778) : Clear t w q u v x := by
  intro a b h na nb nh nz
  apply lt_of_lt_of_le _ (lower na nb nh ht hw hq)
  apply between na nb nh hu hv hx
  · apply lt_of_lt_of_le _ (lower na nb nh le_rfl le_rfl hp.2)
    exact corner.pos (by norm_num [corner,minors]) a b h nz
  · exact vary hp (corner.pos (by norm_num [corner,minors,floorSide]) a b h nz)
      (corner.pos (by norm_num [corner,minors,floorSide]) a b h nz)

#print axioms inside
#print axioms light
#print axioms heavySmall
#print axioms heavyLarge
end
end T20.ShortArc
