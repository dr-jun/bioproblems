import BioProblems.Statements.SurvivalMonthCoherence
open BioProblems.Statements.SurvivalMonthCoherence

namespace BioProblems.Proofs.SurvivalMonthCoherence

/- PMC9503480 · Sections 2–3, phase I and II, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC9503480/ -/
theorem solution_tail (a b c d e f : ℝ) :
    moment a b c d e f=6*(a+b+c+d+e)-30*f ∧
    (1-a)+(a-b)+(b-c)+(c-d)+(d-e)+(e-f)=1-f := by
  unfold moment
  constructor <;> ring

theorem solution_bin (x h y : ℝ) (hy : 0 ≤ y) (hh' : y ≤ h) :
    x*h ≤ x*(h-y)+(x+5)*y ∧ x*(h-y)+(x+5)*y ≤ (x+5)*h := by
  constructor <;> nlinarith

theorem solution_attainable (D L m : ℝ) (hd : 0<D) :
    (L ≤ D*m ∧ D*m ≤ L+5*D) ↔
      ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ D*m=L+5*D*r := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨(D*m-L)/(5*D),div_nonneg (by linarith) (by linarith),
      (div_le_iff₀ (by positivity : 0<5*D)).2 (by linarith),
      by field_simp; ring⟩
  · rintro ⟨r,hr,hr',he⟩
    constructor <;> nlinarith

theorem solution_selected (n m a b : ℝ) (hn : 0 < n) (hm : 0 < m) :
    (n*a+m*b)/(n+m)=a ↔ b=a := by
  rw [div_eq_iff (by positivity : n+m ≠ 0)]
  constructor
  · intro h
    apply mul_left_cancel₀ hm.ne'
    linarith
  · intro h
    rw [h]
    ring

end BioProblems.Proofs.SurvivalMonthCoherence
