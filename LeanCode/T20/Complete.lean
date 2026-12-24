import T20.TerminalComplete
import T20.FaceArchiveComplete

/-! The Thomson problem for twenty points with every certificate check discharged. -/
namespace T20

theorem complete : Conclusion := conclusion_of terminal_checks FaceRoute.c18_excludes

#print axioms complete
end T20
