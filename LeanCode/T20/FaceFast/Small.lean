import T20.FaceFast.Stripes
namespace T20.FaceWide.Fast
open FaceTile FaceSparse Finset
open T20.FaceWide.Algebra
noncomputable section

def three (f : Fin 3 → ℤ) := f 0+f 1+f 2
def twelve (f : Fin 12 → ℤ) := f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10+f 11
def m3 (f : Fin 3 → Bool) := f 0 && f 1 && f 2
def m12 (f : Fin 12 → Bool) := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7 && f 8 && f 9 && f 10 && f 11

def small (F : Face) (ls : Axis → Nat) :=
  Nat.ble F.threshold.natAbs (2^48) && m3 (fun a => Nat.ble (F.mu a).natAbs (2^26)) &&
    m12 (fun k => Nat.ble (F.lam k).natAbs (2^26)) && m3 (fun a => goodRow (ls a))
def total (x y z p q r f : ℤ) :=
    ((x+y+z-f) <<< 0) +
    ((p+y+z-f) <<< 49152) +
    ((x+q+z-f) <<< 98304) +
    ((p+q+z-f) <<< 147456) +
    ((x+y+r-f) <<< 196608) +
    ((p+y+r-f) <<< 245760) +
    ((x+q+r-f) <<< 294912) +
    ((p+q+r-f) <<< 344064)


theorem three_eq (f : Fin 3 → ℤ) : three f = FaceEnum.sumF f := by
  simp only [three,FaceEnum.sumF_spec,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

theorem m3_ok {f : Fin 3 → Bool} (h : m3 f=true) : ∀ i, f i=true := by
  simp only [m3, Bool.and_eq_true, and_assoc] at h
  obtain ⟨f0,f1,f2⟩ := h
  intro i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2

theorem twelve_eq (f : Fin 12 → ℤ) : twelve f = FaceEnum.sumF f := by
  simp only [twelve,FaceEnum.sumF_spec,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

theorem m12_ok {f : Fin 12 → Bool} (h : m12 f=true) : ∀ i, f i=true := by
  simp only [m12, Bool.and_eq_true, and_assoc] at h
  obtain ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,f10,f11⟩ := h
  intro i
  fin_cases i
  · exact f0
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5
  · exact f6
  · exact f7
  · exact f8
  · exact f9
  · exact f10
  · exact f11

theorem total_eq (lo hi : Axis → ℤ) (floor : ℤ) :
    total (lo 0) (lo 1) (lo 2) (hi 0) (hi 1) (hi 2) floor =
    join (fun c => (if c.val.testBit 0 then hi 0 else lo 0) +
      (if c.val.testBit 1 then hi 1 else lo 1) +
      (if c.val.testBit 2 then hi 2 else lo 2)-floor) := by
  simp only [total,join,FaceEnum.sumF_spec,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,add_assoc]
  rfl

def patched (F : Face) (ls : Axis → Nat) : Face :=
  {F with line := fun a q b => Sliced.limb (ls a) q b}

theorem small_ok {F : Face} {ls : Axis → Nat} (h : small F ls=true) :
    FaceEnum.small (patched F ls)=true := by
  simp only [small,Bool.and_eq_true] at h
  obtain ⟨⟨⟨th,mu⟩,lam⟩,rows⟩ := h
  simp only [FaceEnum.small,patched,Bool.and_eq_true,FaceEnum.all_spec]
  exact ⟨⟨⟨decide_eq_true (Nat.le_of_ble_eq_true th),fun a => decide_eq_true (Nat.le_of_ble_eq_true (m3_ok mu a))⟩,
    fun k => decide_eq_true (Nat.le_of_ble_eq_true (m12_ok lam k))⟩,
    fun a i => ⟨decide_eq_true (row_ok (m3_ok rows a) i false),decide_eq_true (row_ok (m3_ok rows a) i true)⟩⟩

#print axioms total_eq
#print axioms small_ok
end
end T20.FaceWide.Fast
