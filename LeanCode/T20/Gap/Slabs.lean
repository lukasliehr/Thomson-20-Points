import T20.Gap.Packed

namespace T20.Gap.Marked
noncomputable section

/-- Dyadic covering boxes. Bounds are proved with exact rational arithmetic. -/
def slab0 : Slab := ⟨⟨70279,60793,65536⟩,⟨43668,87404,65536⟩,⟨90335,1182,65536⟩⟩
def slab1 : Slab := ⟨⟨70279,60793,65536⟩,⟨43668,87404,65536⟩,⟨89138,1198,65536⟩⟩
def slab2 : Slab := ⟨⟨70279,60793,65536⟩,⟨43668,87404,65536⟩,⟨87925,1214,65536⟩⟩
def slab4 : Slab := ⟨⟨69665,61407,65536⟩,⟨43668,87404,65536⟩,⟨93604,914,65536⟩⟩
def slab5 : Slab := ⟨⟨69665,61407,65536⟩,⟨43668,87404,65536⟩,⟨92449,1156,65536⟩⟩
def slab6 : Slab := ⟨⟨69665,61407,65536⟩,⟨43668,87404,65536⟩,⟨91516,934,65536⟩⟩

structure MarkedSigns : Prop where
  sign0 : slab0.Nonnegative (full slab0 0 1 (25) (50))
  sign1 : slab1.Nonnegative (full slab1 1 2 (50) (75))
  sign2 : slab2.Nonnegative (full slab2 2 3 (75) (100))
  sign4 : slab4.Nonnegative (full slab4 4 5 (-40) (-20))
  sign5 : slab5.Nonnegative (full slab5 5 6 (-20) (5))
  sign6 : slab6.Nonnegative (full slab6 6 7 (5) (25))

theorem ranges (ordinary : ∀ i, Ordinary (row i)) (h : MarkedSigns) : RangeChecks := by
  refine ⟨ordinary,?_,?_,?_,?_,?_,?_⟩
  · have e := full_band (θ:=0.425) (d:=slab0)
      (by constructor <;> norm_num [slab0]) (by constructor <;> norm_num [slab0])
      (by constructor <;> norm_num [slab0]) h.sign0
    norm_num at e ⊢
    exact e
  · have e := full_band (θ:=0.425) (d:=slab1)
      (by constructor <;> norm_num [slab1]) (by constructor <;> norm_num [slab1])
      (by constructor <;> norm_num [slab1]) h.sign1
    norm_num at e ⊢
    exact e
  · have e := full_band (θ:=0.425) (d:=slab2)
      (by constructor <;> norm_num [slab2]) (by constructor <;> norm_num [slab2])
      (by constructor <;> norm_num [slab2]) h.sign2
    norm_num at e ⊢
    exact e
  · have e := full_band (θ:=0.435) (d:=slab4)
      (by constructor <;> norm_num [slab4]) (by constructor <;> norm_num [slab4])
      (by constructor <;> norm_num [slab4]) h.sign4
    norm_num at e ⊢
    exact e
  · have e := full_band (θ:=0.435) (d:=slab5)
      (by constructor <;> norm_num [slab5]) (by constructor <;> norm_num [slab5])
      (by constructor <;> norm_num [slab5]) h.sign5
    norm_num at e ⊢
    exact e
  · have e := full_band (θ:=0.435) (d:=slab6)
      (by constructor <;> norm_num [slab6]) (by constructor <;> norm_num [slab6])
      (by constructor <;> norm_num [slab6]) h.sign6
    norm_num at e ⊢
    exact e

#print axioms ranges
end
end T20.Gap.Marked
