import T20.RankSparseCubes
import CAP.Enum.ListSound
import CAP.Core.Force
namespace T20.RankAngles
open T20.FineCells CAP
noncomputable section

def shortWord (raw j k : ℕ) := raw >>> (608*(128*j+k)) &&& (2^224-1)
def recipWord (raw j k : ℕ) := raw >>> (64*(j*128+k)) &&& (2^64-1)
def part (x a : ℕ) := x >>> (32*a) &&& (2^32-1)

theorem part_eq {a : ℕ} (ha : a<7) (raw j k : ℕ) :
    part (shortWord raw j k) a = (raw >>> (32*((j*(4*32)+k)*19+a))) &&& (2^32-1) := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [part,shortWord,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight]
  have e : 608*(128*j+k)+(32*a+b)=32*((j*(4*32)+k)*19+a)+b := by omega
  by_cases h : b<32
  · simp only [e,decide_eq_true (show 32*a+b<224 by omega),Bool.and_true]
  · simp [h]

theorem eqField {d d' j k j' k' a b : ℕ} (ha : a<7) (hb : b<7)
    (same : part (shortWord d j k) a=part (shortWord d' j' k') b) :
    field 32 j k a d=field 32 j' k' b d' := by
  rw [part_eq ha,part_eq hb] at same
  simp only [field,signed,Support8.readI32,same]

def pieces (x y : ℕ) (p : Fin 3 → Fin 3) :=
  Nat.beq (part x 0) (part y 0) &&
  Enum.allBelow (fun a => let b := (p (Fin.ofNat 3 a)).val
    Nat.beq (part x (1+b)) (part y (1+a)) && Nat.beq (part x (4+b)) (part y (4+a))) 3
theorem pieces_sound {d d' j k j' k' r r' : ℕ} {p : Fin 3 → Fin 3}
    (hinv : recipWord r j k=recipWord r' j' k')
    (h : pieces (shortWord d j k) (shortWord d' j' k') p=true) :
    sameFields 32 j k d r j' k' d' r' p := by
  obtain ⟨z,t⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨eqField (by decide) (by decide) (Nat.beq_eq.mp z),?_,?_⟩
  · unfold recipWord at hinv
    unfold recip
    rw [show 4*32=128 by decide,hinv]
  · intro n a
    have f := (Enum.allBelow_iff _ _).mp t a.val a.isLt
    rw [show Fin.ofNat 3 a.val=a from Fin.ext (Nat.mod_eq_of_lt a.isLt)] at f
    obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp f
    cases n
    · exact (eqField (a:=1+(p a).val) (b:=1+a.val) (by omega) (by omega) (Nat.beq_eq.mp l)).symm
    · exact (eqField (a:=4+(p a).val) (b:=4+a.val) (by omega) (by omega) (Nat.beq_eq.mp u)).symm

def checkPoint (i j k a b c d e : ℕ) :=
  let use := maskO i j k
  (use == maskO j k i) && (use == maskO i k j) &&
    if use then
      frcN (shortWord a j k) fun s =>
      frcN (recipWord c j k) fun t =>
      Nat.beq t (recipWord d k i) && Nat.beq t (recipWord c k j) &&
      (frcN (shortWord b k i) fun r => pieces s r nextAxis) &&
      (frcN (shortWord a k j) fun r => pieces s r flipAxis)
    else !e.testBit (8*(128*j+k)) || (decide (field 32 j k 0 a < 0))

def checkRow (i j : ℕ) :=
  frcN (rawCubeBanks[i]!) fun a => frcN (rawCubeBanks[j]!) fun b =>
  frcN (invCubeBanks[i]!) fun c => frcN (invCubeBanks[j]!) fun d =>
  frcN (visitBanks[i]!) fun e => Enum.allBelow (fun k => checkPoint i j k a b c d e) 128

theorem row_valid {i j} (ok : checkRow i j=true) (k : Fin 128) : CubeLink i j k.val := by
  simp only [checkRow,frcN] at ok
  have step := (Enum.allBelow_iff _ _).mp ok k.val k.isLt
  unfold checkPoint at step
  obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp step
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,beq_iff_eq.mp a,beq_iff_eq.mp b,?_⟩
  · intro visit active
    by_contra skip
    simp only [skip,if_false,visit,Bool.not_true,Bool.false_or,decide_eq_true_eq] at t
    exact (not_lt_of_ge active) t
  · intro hit
    simp only [if_pos hit,frcN,Bool.and_eq_true_iff,Nat.beq_eq] at t
    exact ⟨pieces_sound t.1.1.1 t.1.2,pieces_sound t.1.1.2 t.2⟩
#print axioms row_valid
end
end T20.RankAngles
