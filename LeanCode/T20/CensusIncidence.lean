import T20.CensusLanePattern
namespace T20.PackedCensus.Incidence
open CAP CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section

def boundary (old : Nat) (D : RingData) (s : Nat) := CAP.slot 5 old (dig D.forward s)
def basis (old : Nat) (D : RingData) : Nat → Nat
 | 0 => 0
 | k+1 => basis old D k ||| (1 <<< (20*boundary old D k+k))
theorem basis_bit (old : Nat) (D : RingData) {n r : Nat} (hr : r<n) :
    (basis old D n).testBit (20*boundary old D r+r)=true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [basis,Nat.testBit_or,Bool.or_eq_true]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hr) with h|rfl
    · exact Or.inl (ih h)
    · exact Or.inr (by simp [Nat.one_shiftLeft,Nat.testBit_two_pow])

def legalBits (d s : Nat) := PackedCensus.eraseWord (CAP.mask (if Nat.beq s 0 then d-1 else d)) (CAP.mask (s+2))
theorem legal_bit {d s r : Nat} (sr : s+2≤r) (rd : r<d) (endpt : ¬(s=0 ∧ r+1=d)) :
    (legalBits d s).testBit r=true := by
  have h : r<(if Nat.beq s 0 then d-1 else d) := by
    split
    · rename_i z
      have sz : s=0 := Nat.eq_of_beq_eq_true z
      have nr : r+1≠d := fun t => endpt ⟨sz,t⟩
      omega
    · exact rd
  simp only [legalBits,PackedCensus.eraseWord,Nat.testBit_xor,Nat.testBit_and,CAP.mask_eq,
    Nat.testBit_two_pow_sub_one,decide_eq_true h,decide_eq_false (Nat.not_lt_of_ge sr)]
  rfl

theorem replicated {m y r : Nat} (hm : m<2^20) (hy : y<20) (hr : r<20) :
    (m * CAP.ones 20 20).testBit (20*y+r) = m.testBit r := by
  rw [CAP.ones_eq _ _ (by decide),←CAP.packSum_const,←cap_slot_bit hr,
    CAP.slot_packSum 20 20 _ (fun _ _ => hm) _ hy]

def absent (d s mask : Nat) := PackedCensus.eraseWord (legalBits d s) (CAP.slot 20 mask s)
def test (old base pos pat : Nat) (D : RingData) (s : Nat) :=
  frcN (absent D.degree s pos) fun m => Nat.beq m 0 ||
  frcN (base &&& (m * CAP.ones 20 20)) fun region =>
    Nat.beq (region &&& ((CAP.slot 400 pat (boundary old D s)) <<< (s+1))) region

theorem absent_lt {d : Nat} (hd : d≤20) (s m : Nat) : absent d s m<2^20 := by
  have bound (v : Nat) (hv : v≤20) : CAP.mask v<2^20 := by
    rw [CAP.mask_eq]
    exact (Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hv)
  have top : CAP.mask (if Nat.beq s 0 then d-1 else d)<2^20 := bound _ (by split <;> omega)
  have legal : legalBits d s<2^20 := Nat.xor_lt_two_pow top (Nat.and_le_left.trans_lt top)
  exact Nat.xor_lt_two_pow legal (Nat.and_le_left.trans_lt legal)

theorem test_bit {old pos pat : Nat} {D : RingData} {s r : Nat} (small : D.degree≤20) (sr : s+2≤r) (rd : r<D.degree)
    (endpt : ¬(s=0 ∧ r+1=D.degree)) (no : (CAP.slot 20 pos s).testBit r=false)
    (y20 : boundary old D r<20)
    (ok : test old (basis old D D.degree) pos pat D s=true) :
    pat.testBit (Profile.address (boundary old D s) (boundary old D r) (r-s-1))=true := by
  let y := boundary old D r
  let m := absent D.degree s pos
  have mb : m.testBit r=true := by
    simp only [m,absent,PackedCensus.eraseWord,Nat.testBit_xor,Nat.testBit_and,legal_bit sr rd endpt,no]
    rfl
  have reg : ((basis old D D.degree) &&& (m * CAP.ones 20 20)).testBit (20*y+r)=true := by
    rw [Nat.testBit_and,basis_bit _ _ rd,replicated (absent_lt small s pos) y20 (rd.trans_le small),mb];rfl
  simp only [test,force_apply,Bool.or_eq_true,Nat.beq_eq] at ok
  rcases ok with z|e
  · change m=0 at z
    rw [z,Nat.zero_testBit] at mb
    contradiction
  let region := (basis old D D.degree) &&& (m * CAP.ones 20 20)
  change (region &&& ((CAP.slot 400 pat (boundary old D s)) <<< (s+1))) = region at e
  have z := congrArg (fun w : Nat => w.testBit (20*y+r)) e
  change (region &&& _).testBit _=region.testBit _ at z
  rw [Nat.testBit_and,reg,Bool.true_and,Nat.testBit_shiftLeft,
    decide_eq_true (by omega : s+1≤20*y+r),Bool.true_and,
    show 20*y+r-(s+1)=20*y+(r-s-1) by omega,
    cap_slot_bit (by change 20*boundary old D r+(r-s-1)<400;omega)] at z
  change pat.testBit (400*boundary old D s+(20*y+(r-s-1)))=true at z
  rw [show Profile.address (boundary old D s) (boundary old D r) (r-s-1) = 400*boundary old D s+(20*y+(r-s-1)) by
    dsimp [Profile.address,y];ring]
  exact z
end
end T20.PackedCensus.Incidence
