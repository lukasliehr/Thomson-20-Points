import T20.Rank.Addresses
import T20.Rank.PriceBook
namespace T20.Rank
open FaceQueue Routing
noncomputable section
noncomputable def priceParts : Fin 37 → Nat := ![fileSlice% "work/rank/prices/pairs.bin" 0 72960,
fileSlice% "work/rank/prices/pairs.bin" 72960 72960,
fileSlice% "work/rank/prices/pairs.bin" 145920 72960,
fileSlice% "work/rank/prices/pairs.bin" 218880 72960,
fileSlice% "work/rank/prices/pairs.bin" 291840 72960,
fileSlice% "work/rank/prices/pairs.bin" 364800 72960,
fileSlice% "work/rank/prices/pairs.bin" 437760 72960,
fileSlice% "work/rank/prices/pairs.bin" 510720 72960,
fileSlice% "work/rank/prices/pairs.bin" 583680 72960,
fileSlice% "work/rank/prices/pairs.bin" 656640 72960,
fileSlice% "work/rank/prices/pairs.bin" 729600 72960,
fileSlice% "work/rank/prices/pairs.bin" 802560 72960,
fileSlice% "work/rank/prices/pairs.bin" 875520 72960,
fileSlice% "work/rank/prices/pairs.bin" 948480 72960,
fileSlice% "work/rank/prices/pairs.bin" 1021440 72960,
fileSlice% "work/rank/prices/pairs.bin" 1094400 72960,
fileSlice% "work/rank/prices/pairs.bin" 1167360 72960,
fileSlice% "work/rank/prices/pairs.bin" 1240320 72960,
fileSlice% "work/rank/prices/pairs.bin" 1313280 72960,
fileSlice% "work/rank/prices/pairs.bin" 1386240 72960,
fileSlice% "work/rank/prices/pairs.bin" 1459200 72960,
fileSlice% "work/rank/prices/pairs.bin" 1532160 72960,
fileSlice% "work/rank/prices/pairs.bin" 1605120 72960,
fileSlice% "work/rank/prices/pairs.bin" 1678080 72960,
fileSlice% "work/rank/prices/pairs.bin" 1751040 72960,
fileSlice% "work/rank/prices/pairs.bin" 1824000 72960,
fileSlice% "work/rank/prices/pairs.bin" 1896960 72960,
fileSlice% "work/rank/prices/pairs.bin" 1969920 72960,
fileSlice% "work/rank/prices/pairs.bin" 2042880 72960,
fileSlice% "work/rank/prices/pairs.bin" 2115840 72960,
fileSlice% "work/rank/prices/pairs.bin" 2188800 72960,
fileSlice% "work/rank/prices/pairs.bin" 2261760 72960,
fileSlice% "work/rank/prices/pairs.bin" 2334720 72960,
fileSlice% "work/rank/prices/pairs.bin" 2407680 72960,
fileSlice% "work/rank/prices/pairs.bin" 2480640 72960,
fileSlice% "work/rank/prices/pairs.bin" 2553600 72960,
fileSlice% "work/rank/prices/pairs.bin" 2626560 38760]
def fileFor (r : Fin 1169) := Fin.ofNat 5 (entryFile r)
def matrixFor (r : Fin 1169) := bytes (stream (fileFor r)) (entryPos r) 3808
def pricesFor (r : Fin 1169) := bytes (priceParts ⟨r.val/32,by omega⟩) (2280*(r.val%32)) 2280
def maskFor (r : Fin 1169) := mask (graphId (fileFor r))
def recordOK (r : Fin 1169) := priceBlock (maskFor r) (matrixFor r) (pricesFor r) 0 190
private theorem forceN {α} (n : Nat) (k : Nat → α) : CAP.frcN n k=k n := rfl
private theorem test_from {m u p : Nat} (ok : priceBlock m u p 0 190=true) (h : Fin 190) :
    testPrice m u p h.val=true := by
  simp only [priceBlock,forceN,Nat.zero_add] at ok
  exact (CAP.Enum.allBelow_iff _ _).mp ok h.val h.isLt
theorem test_at {r : Fin 1169} (ok : recordOK r = true) (h : Fin 190) :
    testPrice (maskFor r) (matrixFor r) (pricesFor r) h=true :=
  test_from (m:=maskFor r) (u:=matrixFor r) (p:=pricesFor r) ok h
end
end T20.Rank
