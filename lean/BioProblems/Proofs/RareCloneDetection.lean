import BioProblems.Statements.RareCloneDetection
open BioProblems.Statements.RareCloneDetection

namespace BioProblems.Proofs.RareCloneDetection

/- PMC4589505 · Diversity index calculation, Analysis of changes in diversity and Inferring temporal ordering · https://pmc.ncbi.nlm.nih.gov/articles/PMC4589505/ -/
theorem solution_minimal (p δ : ℝ) (hp : 0 ≤ p) (h : p ≤ 1) (n : ℕ)
    (lo : δ < miss p n) (hi : miss p (n+1) ≤ δ) (k : ℕ) :
    miss p k ≤ δ ↔ n+1 ≤ k := by
  have hm : Antitone (miss p) := by
    intro i j hij
    exact pow_le_pow_of_le_one (by linarith : 0 ≤ 1-p) (by linarith) hij
  exact ⟨fun hk => Nat.succ_le_of_lt (lt_of_not_ge fun hkn => lo.not_ge ((hm hkn).trans hk)),
    fun hk => (hm hk).trans hi⟩
theorem solution_assay (a b p : ℝ) (h : a ≠ b) :
    (b+(a-b)*p-b)/(a-b)=p := by
  rw [div_eq_iff (sub_ne_zero.mpr h)]
  ring
theorem solution_alias (b p q : ℝ) : b+(b-b)*p = b+(b-b)*q := by ring
theorem solution_product (x y : ℝ) (hx : 0<x) (hy : 0<y) :
    -((-x)*(-y)) < 0 ∧ 0 < x*y := by
  constructor <;> nlinarith [mul_pos hx hy]
theorem solution_pool (n m x y : ℝ) (hn : 0<n) (hm : 0 < m) (h : x ≤ y) :
    x ≤ (n*x+m*y)/(n+m) ∧ (n*x+m*y)/(n+m) ≤ y := by
  rw [le_div_iff₀ (by positivity : 0<n+m),div_le_iff₀ (by positivity : 0<n+m)]
  constructor <;> nlinarith
theorem solution_clock (n r t : ℝ) (hn : 0<n) (hr : r ≠ 0) :
    Real.log (n*Real.exp (r*t)/n)/r=t := by
  rw [mul_div_cancel_left₀ _ hn.ne', Real.log_exp, mul_div_cancel_left₀ _ hr]

end BioProblems.Proofs.RareCloneDetection
