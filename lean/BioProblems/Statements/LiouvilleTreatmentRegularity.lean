import Mathlib

namespace BioProblems.Statements.LiouvilleTreatmentRegularity

/- PMC13714371, (2.1)–(2.4), Theorem 2.1, Propositions 5–10, synthetic control experiments
   https://pmc-oa-opendata.s3.amazonaws.com/PMC13714371.1/PMC13714371.1.xml -/

noncomputable def switched (d j u z t : ℝ) :=
  (j+u)/d + (z-(j+u)/d)*Real.exp (-d*t)

theorem nonvacuous : switched 1 1 1 1 0 = 1 := by simp [switched]

end BioProblems.Statements.LiouvilleTreatmentRegularity
