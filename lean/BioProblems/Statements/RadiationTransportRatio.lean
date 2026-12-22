import Mathlib

namespace BioProblems.Statements.RadiationTransportRatio

/- PMC10042520 · Mass transport model, Eqs. 1–2, Fig. 1E–F · https://pmc.ncbi.nlm.nih.gov/articles/PMC10042520/ -/
noncomputable def base (K J : ℝ → ℝ) (t s : ℝ) :=
  2*s^2*(s*J t-J (t/s))/(s*t*K t*(1-s^2))
noncomputable def model (K J : ℝ → ℝ) (t s f : ℝ) :=
  2*f*(J t-s*J (t*s))/(t*(s^2-1)*K (t*s))
noncomputable def avg (R : ℝ → ℝ → ℝ) (t s : ℝ) :=
  ∫ u in (1:ℝ)..(1/s), R t u

theorem nonvacuous : ∃ t s : ℝ, 0 < t ∧ 0 < s ∧ s < 1 :=
  ⟨1,1/2,by norm_num,by norm_num,by norm_num⟩

end BioProblems.Statements.RadiationTransportRatio
