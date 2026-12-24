import T20.FaceLayoutComplete
import T20.FaceSparseSourceComplete
import T20.FaceNumericalGroup00
import T20.FaceNumericalGroup01
import T20.FaceNumericalGroup02
import T20.FaceNumericalGroup03
import T20.FaceNumericalGroup04
import T20.FaceNumericalGroup05
import T20.FaceNumericalGroup06
import T20.FaceNumericalGroup07
import T20.FaceNumericalGroup08
import T20.FaceNumericalGroup09
import T20.FaceNumericalGroup10
import T20.FaceNumericalGroup11
import T20.FaceNumericalGroup12
import T20.FaceNumericalGroup13
import T20.FaceNumericalGroup14
import T20.FaceNumericalGroup15
import T20.FaceNumericalGroup16
import T20.FaceNumericalGroup17
import T20.FaceNumericalGroup18
import T20.FaceNumericalGroup19
import T20.FaceNumericalGroup20
import T20.FaceNumericalGroup21
import T20.FaceNumericalGroup22
import T20.FaceNumericalGroup23
import T20.FaceNumericalGroup24
import T20.FaceNumericalGroup25
import T20.FaceNumericalGroup26
import T20.FaceNumericalGroup27
import T20.FaceNumericalGroup28
import T20.FaceNumericalGroup29
import T20.FaceNumericalGroup30
import T20.FaceNumericalGroup31
import T20.FaceNumericalGroup32
namespace T20.FaceRoute
set_option maxRecDepth 200000
theorem all_receipts : VerifiedArchive (FaceSparse.resources FaceSparse.bank_proofs) fullArchive := ⟨original_layout.1,partAppend (correct0 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct1 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct2 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct3 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct4 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct5 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct6 _ (fun _ => rfl)) (partAppend (correct7 _ (fun _ => rfl)) (partAppend (correct8 _ (fun _ => rfl)) (partAppend (correct9 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct10 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct11 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct12 _ (fun _ => rfl)) (partAppend (correct13 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct14 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct15 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct16 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct17 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct18 _ (fun _ => rfl)) (partAppend (correct19 _ (fun _ => rfl)) (partAppend (correct20 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct21 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct22 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct23 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct24 _ (fun _ => rfl)) (partAppend (correct25 _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)) (partAppend (correct26 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct27 _ (fun _ => rfl)) (partAppend (correct28 _ (fun _ => rfl)) (partAppend (correct29 _ (fun _ => rfl)) (partAppend (correct30 _ (fun _ => rfl) (fun _ => rfl)) (partAppend (correct31 _ (fun _ => rfl) (fun _ => rfl)) ((correct32 _ (fun _ => rfl))))))))))))))))))))))))))))))))))⟩
theorem c18_excludes : ∀ r : CensusPosition,r.route=1 → r.mask≠FaceLeaf0.mask → ∀ Y : Config,admissible Y → stationary Y → CaseGeometry.Hull r.mask Y → lowEnergy Y → False := face_from_archive _ _ all_receipts
#print axioms c18_excludes
end T20.FaceRoute
