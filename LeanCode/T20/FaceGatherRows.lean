import T20.FaceGatherSigned
import T20.FaceEnum
namespace T20.FaceTile.Gather
open Finset
noncomputable section
def rowBias : Int := 2^33*(CAP.ones 96 8:ℤ)
def gathered (v e : Nat) (k : Fin 19) :=
  rowBias + combine (fun a => signedWord 512 v a.val) (fun a => signedWord 608 e a.val) k
private theorem word_add (a b : Bin → ℤ) : asWord a+asWord b = asWord (fun z => a z+b z) := by simp [asWord,add_mul,sum_add_distrib]
private theorem word_sub (a b : Bin → ℤ) : asWord a-asWord b = asWord (fun z => a z-b z) := by simp [asWord,sub_mul,sum_sub_distrib]
private theorem word_neg (a : Bin → ℤ) : -asWord a=asWord (fun z => -a z) := by simp [asWord,sum_neg_distrib]
private theorem unitW : (CAP.ones 96 8:ℤ)=asWord (fun _ => 1) := by
  rw [asWord,Fin.sum_univ_eq_sum_range (fun j => (1:ℤ)*2^(96*j)) 8]
  simpa only [CAP.packSum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,one_mul] using congrArg (fun v : Nat => (v:ℤ)) (CAP.ones_eq 96 8 (by decide))
private theorem bonus : rowBias=asWord (fun _ => 2^33) := by
  rw [rowBias,unitW,asWord,asWord,mul_sum]; apply sum_congr rfl; intro z _; ring

theorem word_eq (v e : Nat) (k : Fin 19) :
    gathered v e k=asWord (fun z => 2^33+fieldRow v e z k) := by
  have N (a : Nat) := signedWord_eq 16 v a (Or.inl rfl)
  have E (a : Nat) := signedWord_eq 19 e a (Or.inr rfl)
  change ∀ a : Nat,signedWord 512 v a=asWord (fun j => FacePilot.signed v 32 (j.val*16+a)) at N
  change ∀ a : Nat,signedWord 608 e a=asWord (fun j => FacePilot.signed e 32 (j.val*19+a)) at E
  unfold gathered fieldRow combine
  split_ifs <;> simp only [N,E,bonus,word_add,word_neg,word_sub,Nat.mul_comm 16 _,Nat.mul_comm 19 _]
private theorem i32 (v i : Nat) : |FacePilot.signed v 32 i|≤2^31 := by
  have h : FacePilot.slot v 32 i < 2^32 := Nat.mod_lt _ (by decide)
  unfold FacePilot.signed; dsimp only; split <;> exact abs_le.mpr ⟨by omega,by omega⟩
private theorem mag (v e : Nat) (z : Bin) (k : Fin 19) : |fieldRow v e z k| ≤ 2^32 := by
  have p (a : Nat) := abs_le.mp (i32 v (16*z.val+a))
  have q (b : Nat) := abs_le.mp (i32 e (19*z.val+b))
  dsimp only [fieldRow,combine]
  split_ifs with A B C
  · have := p (k.val); have := q (1+k.val); exact abs_le.mpr ⟨by omega,by omega⟩
  · have := p (k.val-3); have := q (4+(k.val-3)); exact abs_le.mpr ⟨by omega,by omega⟩
  · have := p (4+(k.val-6)); have := q (7+(k.val-6)); exact abs_le.mpr ⟨by omega,by omega⟩
  · have := p (3 : Fin 16).val; have := q (0 : Fin 19).val; exact abs_le.mpr ⟨by omega,by omega⟩

theorem matched {v e src : Nat} {k : Fin 19} (equal : (src:ℤ)=gathered v e k) (z : Bin) :
    (CAP.slot 96 src z.val:ℤ)-2^33=fieldRow v e z k := by
  let d (j : Nat) := (2^33 + fieldRow v e (Fin.ofNat 8 j) k).toNat
  have pos (i : Bin) : 0≤2^33+fieldRow v e i k := by have := (abs_le.mp (mag v e i k)).1; omega
  have small (j : Nat) (_ : j<8) : d j < 2^96 := by have := (abs_le.mp (mag v e (Fin.ofNat 8 j) k)).2; dsimp only [d];omega
  have eq : src = CAP.packSum 96 8 d := by
    apply Int.ofNat_inj.mp
    rw [equal,word_eq,asWord,CAP.packSum,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl; intro i _
    simp only [d,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show Fin.ofNat 8 i.val=i from Fin.ext (Nat.mod_eq_of_lt i.isLt),Int.toNat_of_nonneg (pos i)]
  rw [eq,CAP.slot_packSum 96 8 d small z.val z.isLt]
  simp only [d,show Fin.ofNat 8 z.val=z from Fin.ext (Nat.mod_eq_of_lt z.isLt),Int.toNat_of_nonneg (pos z)]
  ring
def fastRow (l : Layer) (t : Position) (u : Payload) (c : Corner) (r : Fin 64) :=
  CAP.frcN (nodeRow l t c r) fun n => CAP.frcN (errRow l t r) fun e =>
  FaceEnum.all (fun k : Fin 19 => (window (u c k) 96 (8*r.val) 8 : Int) == gathered n e k)
theorem fastRow_sound {l t u c r} (passed : fastRow l t u c r = true) : rowPass l t u c r=true := by
  have force {α} (z : Nat) (f : Nat → α) : CAP.frcN z f = f z := rfl
  simp only [fastRow,force,FaceEnum.all_spec,beq_iff_eq] at passed
  simp only [rowPass,force,decide_eq_true_eq]
  exact fun k z => matched (passed k) z
#print axioms fastRow_sound
end
end T20.FaceTile.Gather
