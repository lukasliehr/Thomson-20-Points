import T20.Routing
import T20.FaceMeshGroup00
import T20.FaceMeshGroup01
import T20.FaceMeshGroup02
import T20.FaceMeshGroup03
import T20.FaceMeshGroup04
import T20.FaceMeshGroup05
import T20.FaceMeshGroup06
import T20.FaceMeshGroup07
import T20.FaceMeshGroup08
import T20.FaceMeshGroup09
import T20.FaceMeshGroup10
import T20.FaceMeshGroup11
import T20.FaceMeshGroup12
import T20.FaceMeshGroup13
import T20.FaceMeshGroup14
import T20.FaceMeshGroup15
import T20.FaceMeshGroup16
import T20.FaceMeshGroup17
import T20.FaceMeshGroup18
import T20.FaceMeshGroup19
import T20.FaceMeshGroup20
import T20.FaceMeshGroup21
import T20.FaceMeshGroup22
import T20.FaceMeshGroup23
import T20.FaceMeshGroup24
import T20.FaceMeshGroup25
import T20.FaceMeshGroup26
import T20.FaceMeshGroup27
import T20.FaceMeshGroup28
import T20.FaceMeshGroup29
import T20.FaceMeshGroup30
import T20.FaceMeshGroup31
import T20.FaceMeshGroup32
namespace T20.FaceGraph
set_option maxRecDepth 200000
noncomputable def banks : List Bank := group0 ++ (group1 ++ (group2 ++ (group3 ++ (group4 ++ (group5 ++ (group6 ++ (group7 ++ (group8 ++ (group9 ++ (group10 ++ (group11 ++ (group12 ++ (group13 ++ (group14 ++ (group15 ++ (group16 ++ (group17 ++ (group18 ++ (group19 ++ (group20 ++ (group21 ++ (group22 ++ (group23 ++ (group24 ++ (group25 ++ (group26 ++ (group27 ++ (group28 ++ (group29 ++ (group30 ++ (group31 ++ (group32))))))))))))))))))))))))))))))))
theorem release : banks.map Bank.block = Routing.archive := rfl
theorem all_meshes : Complete banks := append all0 (append all1 (append all2 (append all3 (append all4 (append all5 (append all6 (append all7 (append all8 (append all9 (append all10 (append all11 (append all12 (append all13 (append all14 (append all15 (append all16 (append all17 (append all18 (append all19 (append all20 (append all21 (append all22 (append all23 (append all24 (append all25 (append all26 (append all27 (append all28 (append all29 (append all30 (append all31 (all32))))))))))))))))))))))))))))))))
theorem all_incidence_data (b : Bank) (hb : b∈banks) (i : Fin b.block.size) (rf : Routing.bytes b.block.routes i 1 = 1) : check (row b i) = true := row_valid (all_meshes b hb) i rf
#print axioms all_incidence_data
end T20.FaceGraph
