import T20.CensusLanesCore
import T20.CensusNetworkSound
namespace T20.PackedCensus.Lanes
open CAP T20.CensusAssociation
noncomputable section
abbrev pack (n : Nat) (f : Nat → Nat) := CAP.packSum 1024 n f
abbrev Fits (n : Nat) (f : Nat → Nat) := ∀ i<n, f i < 2^1024
theorem at_bit {n : Nat} {f : Nat → Nat} (fit : Fits n f) (z : Nat) :
    (pack n f).testBit z = if z/1024<n then (f (z/1024)).testBit (z%1024) else false := by
  split_ifs with h
  · have e := cap_slot_bit (g:=pack n f) (i:=z/1024) (show z%1024 < 1024 by omega)
    rw [CAP.slot_packSum 1024 n f fit _ h,Nat.div_add_mod] at e
    exact e.symm
  · exact Nat.testBit_lt_two_pow ((CAP.packSum_lt 1024 n f fit).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem zip {f g : Nat → Nat} {n : Nat} (hf : Fits n f) (hg : Fits n g)
    (op : Nat → Nat → Nat) (bop : Bool → Bool → Bool)
    (bits : ∀ x y z, (op x y).testBit z=bop (x.testBit z) (y.testBit z))
    (zero : bop false false=false) (fit : Fits n fun j => op (f j) (g j)) :
    op (pack n f) (pack n g) = pack n (fun i => op (f i) (g i)) := by
  apply Nat.eq_of_testBit_eq
  intro z
  rw [bits,at_bit hf,at_bit hg,at_bit fit]
  split_ifs <;> simp [bits,zero]
theorem pxor {f g : Nat → Nat} {n : Nat} (hf : Fits n f) (hg : Fits n g) :
    (pack n f ^^^ pack n g) = pack n (fun i => f i ^^^ g i) :=
  zip hf hg _ _ Nat.testBit_xor rfl (fun i hi => Nat.xor_lt_two_pow (hf i hi) (hg i hi))
theorem por {f g : Nat → Nat} {n : Nat} (hf : Fits n f) (hg : Fits n g) :
    (pack n f ||| pack n g) = pack n (fun i => f i ||| g i) :=
  zip hf hg _ _ Nat.testBit_or rfl (fun i hi => Nat.or_lt_two_pow (hf i hi) (hg i hi))

theorem pmul {f : Nat → Nat} {n : Nat} (c : Nat) : pack n f * c = pack n (fun i => f i * c) := by
  simpa only [Nat.mul_comm c] using (CAP.packSum_mul 1024 n c f).symm

theorem pshift {f : Nat → Nat} {n : Nat} (d : Nat) : pack n f <<< d = pack n (fun i => f i <<< d) := by
  simp only [Nat.shiftLeft_eq]; exact pmul _

theorem uniform (n x : Nat) : units n*x=pack n (fun _ => x) := by
  rw [units,CAP.ones_eq _ _ (by decide),Nat.mul_comm]
  exact (CAP.packSum_const 1024 n x).symm

theorem pmasked {f m : Nat → Nat} {n d : Nat} (hf : Fits n f) (hm : Fits n m)
    (limit : ∀ i<n, m i < 2^(1024-d)) :
    ((pack n f >>> d) &&& pack n m) = pack n (fun i => (f i >>> d) &&& m i) := by
  have ho : Fits n (fun i => (f i >>> d) &&& m i) := fun i hi => Nat.and_le_right.trans_lt (hm i hi)
  apply Nat.eq_of_testBit_eq
  intro z
  rw [Nat.testBit_and,at_bit hm,at_bit ho]
  split_ifs with index
  · simp only [Nat.testBit_and,Nat.testBit_shiftRight]
    cases bit : (m (z/1024)).testBit (z%1024)
    · simp
    · have small : z%1024 < 1024-d := by
        by_contra! lo
        have e := Nat.testBit_lt_two_pow ((limit _ index).trans_le (Nat.pow_le_pow_right (by decide) lo))
        rw [bit] at e; contradiction
      have q : (d+z)/1024=z/1024 := by omega
      have r : (d+z)%1024=d+z%1024 := by omega
      rw [at_bit hf,q,r,if_pos index]
  · exact Bool.and_false _
end
end T20.PackedCensus.Lanes
