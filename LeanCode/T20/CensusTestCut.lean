import T20.CensusTranspose
import T20.CensusCutExact
namespace T20.CensusAssociation
open T20.Hull20 CAP
open T20.Hull20.Census (Ring newEdge pos)
noncomputable section

def testCut (g t center fresh move near n code : Nat) :=
  frcN (cutWord g center fresh move near) fun child => Nat.beq (permute n child code) t

theorem testCut_sound {g t move near code n : Nat} {i fresh : Vertex} {R : Ring} {q s r : Nat}
    (hm : move < 2^20) (hn : near < 2^20) (h : laneGraph 24 g = Census.edge q)
    (m : ∀ a : Vertex, move.testBit a.val = (Nat.blt s (pos R a) && Nat.blt (pos R a) r))
    (f : ∀ a : Vertex, near.testBit a.val =
        ((a==i) || (Nat.ble s (pos R a) && Nat.ble (pos R a) r)))
    (ok : testCut g t i.val fresh.val move near n code = true) :
    Same (laneGraph 24 t) (newEdge q fresh.val i R s r) := by
  have e := Nat.eq_of_beq_eq_true ok
  rw [←cut_exact hm hn h m f,←e]
  exact permute_sound _ _ _

end
end T20.CensusAssociation
