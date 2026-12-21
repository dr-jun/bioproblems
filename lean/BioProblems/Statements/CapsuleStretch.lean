import Mathlib

namespace BioProblems.Statements.CapsuleStretch

/- Methods (1)–(5), 13 antipodal pairs, Fig. 3 and Figs. S3–S4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4597369.1/PMC4597369.1.xml -/

noncomputable def lenSq (r t q : ℝ) := r^2*q + t^2*(1-q)
theorem nonvacuous : lenSq (1/2) 2 (1/2) = 17/8 := by norm_num [lenSq]

end BioProblems.Statements.CapsuleStretch
