import BioProblems.Statements.MetastaticRenewal
open BioProblems.Statements.MetastaticRenewal

namespace BioProblems.Proofs.MetastaticRenewal

/- PMC3335074, Eqs. (1)–(3), Table 1 scenarios A, B, AR and BR · https://pmc.ncbi.nlm.nih.gov/articles/PMC3335074/ -/
theorem solution_new_generation (m p x : ℝ) (hm : 0< m) (hp : 0<p) (hx : 0<x) :
    0<offspring m p x := mul_pos (mul_pos hm hp) hx

theorem solution_lower (m t : ℝ) (hm : 0< m) (ht : 0<t) :
    m*t < Real.exp (m*t)-1 := by
  linarith [Real.add_one_lt_exp (mul_pos hm ht).ne']

theorem solution_saturation (b a t : ℝ) (hb : 0<b) (ha : 0<a) (ht : 0<t) :
    0 < b*(1-Real.exp (-a*t)) ∧ b*(1-Real.exp (-a*t))<b := by
  have he : Real.exp (-a*t)<1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ha ht])
  exact ⟨mul_pos hb (sub_pos.mpr he),by nlinarith [mul_pos hb (Real.exp_pos (-a*t))]⟩

theorem solution_convolution_bound (m t k : ℝ) (hm : 0≤ m) (ht : 0≤t) (hk : m≤k)
    (n : ℕ) : (m*t)^n/(n.factorial : ℝ) ≤ (k*t)^n/(n.factorial : ℝ) := by
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg hm ht) (mul_le_mul_of_nonneg_right hk ht) n) (by positivity)

theorem solution_after_removal (m r t : ℝ) (hm : 0< m) (hr : 0<r) (ht : r<t) :
    Real.exp (m*r)-1 < (Real.exp (m*r)-1)*Real.exp (m*(t-r)) := by
  have h1 := Real.one_lt_exp_iff.mpr (mul_pos hm hr)
  have h2 := Real.one_lt_exp_iff.mpr (mul_pos hm (sub_pos.mpr ht))
  exact lt_mul_of_one_lt_right (sub_pos.mpr h1) h2

end BioProblems.Proofs.MetastaticRenewal
