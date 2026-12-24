import T20.CensusReach
namespace T20.PackedCensus
open CAP.Enum T20.Hull20 T20.CensusAssociation
noncomputable section

theorem small_link {n : Nat} {src : List Census.Row} {dst : List Census.Graph} {srcBank dstBank : Nat → Nat}
    (hn : n < 20) (lev : Census.level n src dst = true)
    (input : ∀ (j : Nat) (hj : j < src.length), matrixLayout (srcBank j) src[j].g = true)
    (output : ∀ (j : Nat) (hj : j < dst.length), matrixLayout (dstBank j) dst[j] = true) :
    Layer n src.length dst.length srcBank dstBank := by
  intro j hj H split _
  have eq : laneGraph 24 (srcBank j) = Census.edge src[j].g :=
    funext fun a => funext fun b => eq_of_beq (Census.allPairs_sound (input j hj) a b)
  rw [eq] at split
  obtain ⟨g,hg,iso⟩ := Census.split_sound hn lev
    (List.mem_map.mpr ⟨_,List.getElem_mem hj,rfl⟩) split (fun _ _ => rfl)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hg
  have e : laneGraph 24 (dstBank i) = Census.edge dst[i] :=
    funext fun a => funext fun b => eq_of_beq (Census.allPairs_sound (output i hi) a b)
  exact ⟨i,hi,e ▸ iso⟩
end
end T20.PackedCensus
