import BioProblems.Statements.CmlCoexistenceWindow
open BioProblems.Statements.CmlCoexistenceWindow

namespace BioProblems.Proofs.CmlCoexistenceWindow

/- PMC5497988 · §3.2.2, Table 2, Figs. 3a–c, Eqs. 4–6, 11–13 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5497988/ -/
theorem solution_interval (t L x y : ℝ) (hl : 0 < L) :
    coexist t L x y ↔ 100 < t ∧ t < 200 ∧ x=2*(t-100)*L ∧ y=(200-t)*L := by
  unfold coexist
  constructor
  · rintro ⟨hx,hy,a,b⟩
    refine ⟨?_,?_,by linarith,by linarith⟩
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right h hl.le]
    · by_contra! h
      nlinarith [mul_le_mul_of_nonneg_right h hl.le]
  · rintro ⟨h,g,rfl,rfl⟩
    exact ⟨by positivity,by positivity,by ring,by ring⟩

theorem solution_stable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -a-b < 0 ∧ 0 < (-a)*(-b)-(-a)*(-b/2) := by
  constructor <;> nlinarith [mul_pos ha hb]

theorem solution_refutation (L : ℝ) (hl : 0 < L) :
    coexist 150 L (100*L) (50*L) ∧
    (∀ a b : ℝ, 0 < a → 0 < b → -a-b < 0 ∧ 0 < (-a)*(-b)-(-a)*(-b/2)) := by
  exact ⟨⟨by positivity,by positivity,by ring,by ring⟩,solution_stable⟩

theorem solution_no_focal (t x y : ℝ) (ht : 0 < t) (hx : 0 < x)
    (a : x=100/t*y) (b : y=t/200*x) : False := by
  rw [b] at a
  field_simp at a
  nlinarith [mul_pos ht hx]

theorem solution_rescale (c x f : ℝ) : c*(x*f)=(c*x)*f := by ring

theorem solution_dissipation (r u : ℝ) (hu : 0 < u) :
    r * (Real.exp (-r/u) - 1) ≤ 0 := by
  rcases le_total r 0 with h|h
  · exact mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr
      (Real.one_le_exp_iff.mpr (div_nonneg (neg_nonneg.mpr h) hu.le)))
  · exact mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) hu.le)))

end BioProblems.Proofs.CmlCoexistenceWindow
