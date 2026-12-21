import Mathlib

namespace BioProblems.Statements.StimulusTargetCost

/- Methods, SQUAD model (1)–(3), D2D (4), External Stimuli Framework, Results
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11068525.1/PMC11068525.1.xml -/

noncomputable def envelope (A d α m : ℝ) := A*Real.exp (-2*d*m)+α*m
theorem nonvacuous : envelope 1 1 1 0=1 := by norm_num [envelope]

end BioProblems.Statements.StimulusTargetCost
