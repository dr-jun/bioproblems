import Mathlib

namespace BioProblems.Statements.TumourApproachLaw

/- arXiv:1907.10284, force and sign models, apprProb and both triplet log likelihoods · https://arxiv.org/abs/1907.10284 -/
noncomputable def effect (s r d : ℝ) := s*Real.exp (-r/d)

theorem nonvacuous : effect 1 0 1 = 1 := by norm_num [effect]

end BioProblems.Statements.TumourApproachLaw
