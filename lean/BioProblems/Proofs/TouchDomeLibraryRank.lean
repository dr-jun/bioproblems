import BioProblems.Statements.TouchDomeLibraryRank
open BioProblems.Statements.TouchDomeLibraryRank

namespace BioProblems.Proofs.TouchDomeLibraryRank

/- PMC10798558 · Fig. 1D, Bayesian negative binomial regression in single-cell analysis, lineage tracing · https://pmc.ncbi.nlm.nih.gov/articles/PMC10798558/ -/
theorem solution_rank (s t a b c d e f x y z w : ℝ)
    (hxy : x ≠ y) (hx : mu s x a = mu t x b) (hy : mu s y a = mu t y b)
    (hz : mu s z c = mu t z d) (hw : mu s w e = mu t w f) :
    s = t ∧ a = b ∧ c = d ∧ e = f := by
  unfold mu at *
  have h : (s-t)*(x-y) = 0 := by linarith
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hxy))
  subst t
  exact ⟨rfl, by linarith, by linarith, by linarith⟩

theorem solution_null (s h x a : ℝ) :
    mu (s+h) x (a-h*x) = mu s x a ∧ (a-h*x)-(s+h) = a-s-h*(1+x) := by
  unfold mu
  constructor <;> ring

theorem solution_reversal : mu 1 1 2 = mu 2 1 1 ∧ mu 1 1 2 > 0 ∧
    (2 : ℝ) > 1 ∧ ¬ (1 : ℝ) > 2 := by norm_num [mu]

theorem solution_identifiable_contrast (s t x a b c d : ℝ)
    (h : mu s x a = mu t x b) (g : mu s x c = mu t x d) : a-c = b-d := by
  unfold mu at *
  linarith

end BioProblems.Proofs.TouchDomeLibraryRank
