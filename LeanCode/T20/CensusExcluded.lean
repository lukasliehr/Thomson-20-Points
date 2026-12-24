import T20.CensusEmpty17At00
import T20.CensusEmpty17At01
import T20.CensusEmpty17At02
import T20.CensusEmpty17At03
import T20.CensusEmpty17At04
import T20.CensusEmpty17At05
import T20.CensusEmpty17At06
import T20.CensusEmpty18At00
import T20.CensusEmpty18At01
import T20.CensusEmpty18At02
import T20.CensusEmpty18At03
import T20.CensusEmpty18At04
import T20.CensusEmpty18At05
import T20.CensusEmpty19At00
import T20.CensusEmpty19At01
import T20.CensusEmpty19At02
import T20.CensusEmpty19At03
namespace T20.PackedCensus.Abstract
open T20.Hull20.Census
def forbid17 : HistSet := (.cut 68719579398 (.cut 1077972229 ex17at0 (.cut 3221263622 ex17at1 ex17at2)) (.cut 35185445870822 (.cut 1100585472260 ex17at3 ex17at4) (.cut 1152921504606858404 ex17at5 ex17at6)))
theorem forbid17OK : forbid17.every (fun k => emptyTest 17 (k/32) (k%32))=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨ex17at0OK,(Bool.and_eq_true_iff.mpr ⟨ex17at1OK,ex17at2OK⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨ex17at3OK,ex17at4OK⟩),(Bool.and_eq_true_iff.mpr ⟨ex17at5OK,ex17at6OK⟩)⟩)⟩)
def forbid18 : HistSet := (.cut 34360986852 (.cut 68263079 ex18at0 (.cut 1107496166 ex18at1 ex18at2)) (.cut 68719489156 ex18at3 (.cut 35184372105252 ex18at4 ex18at5)))
theorem forbid18OK : forbid18.every (fun k => emptyTest 18 (k/32) (k%32))=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨ex18at0OK,(Bool.and_eq_true_iff.mpr ⟨ex18at1OK,ex18at2OK⟩)⟩),(Bool.and_eq_true_iff.mpr ⟨ex18at3OK,(Bool.and_eq_true_iff.mpr ⟨ex18at4OK,ex18at5OK⟩)⟩)⟩)
def forbid19 : HistSet := (.cut 1074870310 (.cut 34837670 ex19at0 ex19at1) (.cut 34360896613 ex19at2 ex19at3))
theorem forbid19OK : forbid19.every (fun k => emptyTest 19 (k/32) (k%32))=true := (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mpr ⟨ex19at0OK,ex19at1OK⟩),(Bool.and_eq_true_iff.mpr ⟨ex19at2OK,ex19at3OK⟩)⟩)
def excluded (n h d : Nat) := if n=17 then forbid17.contains (32*h+d) else if n=18 then forbid18.contains (32*h+d) else if n=19 then forbid19.contains (32*h+d) else false
theorem exclude_sound {n h d : Nat} (hd : d<32) (k : excluded n h d=true) : ¬Possible n h d := by
  have f : (32*h+d)/32=h := by omega
  have g : (32*h+d)%32=d := by omega
  unfold excluded at k
  split at k
  · rename_i eq
    subst n
    exact disallowed (by simpa only [f,g] using HistSet.sound forbid17OK k)
  split at k
  · rename_i eq
    subst n
    exact disallowed (by simpa only [f,g] using HistSet.sound forbid18OK k)
  split at k
  · rename_i eq
    subst n
    exact disallowed (by simpa only [f,g] using HistSet.sound forbid19OK k)
  contradiction
#print axioms exclude_sound
end T20.PackedCensus.Abstract
