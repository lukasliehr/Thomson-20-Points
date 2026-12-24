import T20.GeometryCrossSSDData
import T20.SepActiveLeaf
namespace T20.Bern.CrossSSD
open CAP.Bernstein
set_option maxHeartbeats 0
set_option maxRecDepth 50000
set_option Elab.async false

theorem node : Safe small lo aux :=
  active_valid_safe small cap.pre (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.split 2 (.split 0 (.leaf 1 0) (.split 1 (.leaf 1 0) (.leaf 1 0))) (.leaf 1 0)))) (.leaf 1 0)))) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)))) (.split 1 (.split 2 (.leaf 1 0) (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.split 2 (.split 0 (.split 1 (.leaf 1 0) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0)) (.leaf 1 0))) (.leaf 1 0)))
      lo aux (by decide +kernel)
end T20.Bern.CrossSSD
