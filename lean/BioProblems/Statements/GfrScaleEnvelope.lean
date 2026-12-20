import Mathlib

namespace BioProblems.Statements.GfrScaleEnvelope

/- PMC11706418, (1)–(4), Fig. 1 and S2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11706418.1/PMC11706418.1.xml -/

noncomputable def scale (F f a : ℝ) := F * f * (1-a)

theorem nonvacuous : scale 1 1 (7/10) = 3 * scale 1 1 (9/10) ∧
    0 < scale 1 1 (9/10) := by norm_num [scale]

end BioProblems.Statements.GfrScaleEnvelope
