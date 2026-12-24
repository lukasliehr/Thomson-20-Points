import T20.Dihedral8X0
import T20.Dihedral8X1
import T20.Dihedral8X2
import T20.Dihedral8X3
import T20.Dihedral8X4
import T20.Dihedral8X5
import T20.Dihedral8X6
import T20.Dihedral8X7
namespace T20.Dihedral
theorem all_cuts8 : ∀ i j k, check8 i j k := by
  intro i
  fin_cases i
  · exact slab0
  · exact slab1
  · exact slab2
  · exact slab3
  · exact slab4
  · exact slab5
  · exact slab6
  · exact slab7
#print axioms all_cuts8
end T20.Dihedral
