import BioProblems.Statements.HypoxicRobinOrientation
open BioProblems.Statements.HypoxicRobinOrientation

namespace BioProblems.Proofs.HypoxicRobinOrientation

/- PMC3510407 · Eqs. (1a)–(1c), (2) and vessel exchange conditions · https://pmc.ncbi.nlm.nih.gov/articles/PMC3510407/ -/
theorem solution_robin (l j v w : ℝ) (hl : 0 < l) (hj : 0 < j) :
    fieldO l j v w 0-v = j*((w-v)/(l+2*j)) ∧
    w-fieldO l j v w l = j*((w-v)/(l+2*j)) := by
  unfold fieldO; constructor <;> field_simp <;> ring
theorem solution_wrong_sign :
    ∃ a m : ℝ, a < 0 ∧ m = 1-a ∧ m = 3-(a+m) := by
  exact ⟨-1,2,by norm_num⟩
theorem solution_monotone (d e k c : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hk : 0 < k) (hc : 0 ≤ c) :
    0 ≤ (c*d/(k+d)-c*e/(k+e))*(d-e) := by
  rw [show (c*d/(k+d)-c*e/(k+e))*(d-e) = c*k*(d-e)^2/((k+d)*(k+e)) by
    field_simp; ring]
  positivity
theorem solution_energy (x y z j g : ℝ) (hj : 0 < j) (hz : 0 ≤ z) (hg : 0 ≤ g)
    (h : (x^2+y^2)/j + z + g = 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ g = 0 := by
  have hn : 0 ≤ (x^2+y^2)/j := by positivity
  have h0 : (x^2+y^2)/j = 0 := by linarith
  have := (div_eq_zero_iff.mp h0).resolve_right hj.ne'
  exact ⟨by nlinarith, by nlinarith, by linarith, by linarith⟩

end BioProblems.Proofs.HypoxicRobinOrientation
