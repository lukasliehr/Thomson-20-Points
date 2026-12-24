import T20.RankCubeKernel
import T20.RankPackedLink
namespace T20.RankAngles
open CAP FineCells
noncomputable section
private theorem check_fields {x y : ℕ} {p : Fin 3 → Fin 3}
    (h : Kernel.fields x y (p 0).val (p 1).val (p 2).val=true) : pieces x y p=true := by
  simp only [Kernel.fields,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨z,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  refine Bool.and_eq_true_iff.mpr ⟨z,(Enum.allBelow_iff _ _).mpr ?_⟩
  intro l hl
  interval_cases l
  · exact Bool.and_eq_true_iff.mpr ⟨a,b⟩
  · exact Bool.and_eq_true_iff.mpr ⟨c,d⟩
  · exact Bool.and_eq_true_iff.mpr ⟨e,f⟩

theorem kernel_row {i j} (h : Kernel.row i j=true) (k : Fin 128) : CubeLink i j k.val := by
  apply row_valid
  simp only [Kernel.row,checkRow,frcN] at h ⊢
  apply (Enum.allBelow_iff _ _).mpr
  intro x hx
  have p := (Enum.allBelow_iff _ _).mp h x hx
  unfold Kernel.link at p
  unfold checkPoint
  obtain ⟨m,s⟩ := Bool.and_eq_true_iff.mp p
  refine Bool.and_eq_true_iff.mpr ⟨m,?_⟩
  by_cases use : maskO i j x=true
  · simp only [use,if_true,frcN,Bool.and_eq_true_iff] at s ⊢
    exact ⟨⟨s.1.1,check_fields (p:=nextAxis) s.1.2⟩,check_fields (p:=flipAxis) s.2⟩
  · simp only [if_neg use,Bool.or_eq_true,Nat.ble_eq] at s ⊢
    rcases s with left|right
    · exact .inl left
    right
    apply decide_eq_true
    change 2^31 ≤ part (shortWord (rawCubeBanks[i]!) j x) 0 at right
    rw [part_eq (by decide)] at right
    generalize rawCubeBanks[i]! = a at right ⊢
    simp only [field,signed,Support8.readI32,if_neg (not_lt_of_ge right)]
    have lim : ((a >>> (32*((j*(4*32)+x)*19+0))) &&& (2^32-1)) ≤ (2^32-1:ℕ) := Nat.and_le_right
    omega
#print axioms kernel_row
end
end T20.RankAngles
