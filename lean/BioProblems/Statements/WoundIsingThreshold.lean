import Mathlib

namespace BioProblems.Statements.WoundIsingThreshold

/- arXiv:q-bio/0610015 · Formulation of the model, mapping without proliferation, Eq. Onsager and threshold figure · https://arxiv.org/abs/q-bio/0610015 -/
noncomputable def rate (r : ℝ) (n : ℕ) := r^n
noncomputable def bulk (q : ℝ) := 4*(1-q)/q^2
theorem nonvacuous : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ bulk q = 1 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have g := Real.sqrt_nonneg 2
  have a : 0 < 2*Real.sqrt 2-2 := by nlinarith
  refine ⟨2*Real.sqrt 2-2,a,by nlinarith,?_⟩
  unfold bulk
  rw [div_eq_iff (pow_ne_zero 2 a.ne')]
  nlinarith

end BioProblems.Statements.WoundIsingThreshold
