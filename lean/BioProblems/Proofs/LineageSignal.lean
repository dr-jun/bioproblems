import BioProblems.Statements.LineageSignal
open BioProblems.Statements.LineageSignal

namespace BioProblems.Proofs.LineageSignal

/- PMC5653659 · Methods, Eq 1–3, stochastic differentiation model and perturbations · https://pmc-oa-opendata.s3.amazonaws.com/PMC5653659.1/PMC5653659.1.xml -/
theorem solution_order (x y : ℝ) (hx : 0 ≤ x) (hy : y ≤ 1) (h : x < y) :
    quartic x < quartic y := by
  have hp : 0 < x+y := by linarith
  have hk : 0 ≤ x*y := mul_nonneg hx (by linarith)
  have ht : 0 < x^2+y^2 := by nlinarith [sq_pos_of_pos (show 0 < y by linarith)]
  have hq : 0 < (x+y)*(x^2+y^2)+4*x*y+4*(x+y)*(2-x-y) := by
    have hg := mul_pos hp ht
    have hw := mul_nonneg hp.le (show 0 ≤ 2-x-y by linarith)
    nlinarith
  unfold quartic
  linarith [mul_pos (sub_pos.mpr h) hq]

theorem solution_unique : ∃! w : ℝ, w ∈ Set.Icc 0 1 ∧ quartic w = 0 := by
  have hc : ContinuousOn quartic (Set.Icc 0 1) := by unfold quartic; fun_prop
  obtain ⟨w,hw,h⟩ := intermediate_value_Icc zero_le_one hc
    (show (0 : ℝ) ∈ Set.Icc (quartic 0) (quartic 1) by constructor <;> norm_num [quartic])
  refine ⟨w,⟨hw,h⟩,?_⟩
  rintro y ⟨hy,he⟩
  rcases lt_trichotomy y w with h'|h'|h'
  · linarith [solution_order y w hy.1 hw.2 h']
  · exact h'
  · linarith [solution_order w y hw.1 hy.2 h']

theorem solution_symmetric (x e a b k : ℝ) :
    (a/2+(1-b)/2-k*x)+(b/2+(1-a)/2-k*e)=1-k*(x+e) := by ring

theorem solution_equilibrium (z : ℝ) :
    (1+z)^4 * ((1-z)^4+1)+((1+z)^4+1) -
      (1+z)*((1+z)^4+1)*((1-z)^4+1) = -z*quartic (z^2) := by
  unfold quartic
  ring

theorem solution_signal (h X E : ℝ) :
    (h*X+ (1-h)*E) - E = h*(X-E) := by ring

theorem solution_stiff (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b ≤ 6) :
    0 < 1-10/20+(a+b)/40 ∧ 1-10/20+(a+b)/40 < 1 := by
  constructor <;> linarith

theorem solution_hill (y : ℝ) (hy : 0 ≤ y) :
    0 ≤ 8*y^3/(1+y^4)^2 ∧ 8*y^3/(1+y^4)^2 < 3 := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  have hp : 0 ≤ (y-1)^2*(3*y^2+2*y+1) := by positivity
  linarith [show 0 ≤ y^8 by positivity]

theorem solution_covariance (a b c : ℝ) :
    1-a-b-c-(1-a-b)*(1-a-c) = a*(1-a-b-c)-b*c := by ring

end BioProblems.Proofs.LineageSignal
