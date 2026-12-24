import T20.Chamber.Propagation
namespace T20.Chamber
open CaseGeometry TerminalDomain FaceBinning
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def gbox (r : Row) (p : PairId) : ℚ × ℚ :=
  let d := archive r
  d.bounds[Routing.bytes d.boundIds p.val 1]!

def cbox (r : Row) (p : PairId) : ℚ × ℚ :=
  let k := cls r p
  let l := state r (count r) k false
  let h := state r (count r) k true
  if contact r p then (qk 16 l.toNat,qk 16 h.toNat) else ((l:ℚ)/4096,(h:ℚ)/4096)

private theorem coverage : ∀ (r : Row) (p : PairId),
    let g := gbox r p
    let b := hullBand (matrix r) (endpoints p).1 (endpoints p).2
    let s := cbox r p
    g.1 ≤ max b.1 s.1 ∧ min b.2 s.2 ≤ g.2 ∧
    (contact r p=true → 0 ≤ state r (count r) (cls r p) false ∧ state r (count r) (cls r p) true ≤ 64) := by decide +kernel

private theorem knots : ∀ a b : Fin 65, a≤b → qk 16 a ≤ qk 16 b := by decide +kernel

private theorem monoQ {a b : Nat} (h1 : a≤b) (h2 : b≤64) : (qk 16 a:ℝ) ≤ qk 16 b :=
  (Rat.cast_le (K:=ℝ)).mpr (knots (⟨a,by omega⟩ : Fin 65) ⟨b,by omega⟩ h1)

theorem final_bounds (r : Row) (Y : Config) (h : Hull (matrix r) Y) (st : InState r (count r) Y)
    (p : PairId) : raw Y p ∈ Set.Icc ((gbox r p).1:ℝ) ((gbox r p).2:ℝ) := by
  have hb := hullBand_sound h _ _ (labels_sorted p).ne
  have hs := st p
  have ⟨elo,ehi,eg⟩ := coverage r p
  have base := bases r p
  have on : raw Y p ∈ Set.Icc ((cbox r p).1:ℝ) ((cbox r p).2:ℝ) := by
    cases e : contact r p
    · simp only [Elt,position,e,Bool.false_eq_true,if_false] at hs
      simp [cbox,e]
      constructor <;> linarith only [hs.1,hs.2]
    · simp only [BaseOK,e,if_true] at base
      obtain ⟨ll,hh⟩ := eg e
      let x := raw Y p
      let lo := state r (count r) (cls r p) false
      let hi := state r (count r) (cls r p) true
      have lower : (5921/20000:ℝ) ≤ x := by
        have l := ((Rat.cast_le (K:=ℝ)).mpr base.1).trans hb.1
        norm_num at l ⊢;exact l
      have upper : x ≤ (389/500:ℝ) := by
        have u := hb.2.trans ((Rat.cast_le (K:=ℝ)).mpr base.2)
        norm_num at u ⊢;exact u
      have o := owned x lower upper
      simp only [Elt,position,e,if_true] at hs
      have bin_id : index x = (bin x lower).val := dif_pos lower
      change (lo:ℝ) ≤ (index x:ℝ) ∧ (index x:ℝ) < (hi:ℝ) at hs
      rw [bin_id] at hs
      have nat_lo : lo ≤ ((bin x lower).val:Int) := by exact_mod_cast hs.1
      have nat_hi : ((bin x lower).val:Int) < hi := by exact_mod_cast hs.2
      have le0 : lo.toNat ≤ (bin x lower).val := by omega
      have le1 : (bin x lower).val+1 ≤ hi.toNat := by omega
      have bound : hi.toNat ≤ 64 := by change hi≤64 at hh;omega
      simp only [cbox,e,if_true]
      exact ⟨(monoQ le0 (by omega)).trans o.1,o.2.1.trans (monoQ le1 bound)⟩
  have l := (Rat.cast_le (K:=ℝ)).mpr elo
  have u := (Rat.cast_le (K:=ℝ)).mpr ehi
  rw [Rat.cast_max] at l
  rw [Rat.cast_min] at u
  exact ⟨l.trans (max_le hb.1 on.1),(le_min hb.2 on.2).trans u⟩

#print axioms final_bounds
end
end T20.Chamber
