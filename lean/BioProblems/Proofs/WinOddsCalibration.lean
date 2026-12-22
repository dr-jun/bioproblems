import BioProblems.Statements.WinOddsCalibration

namespace BioProblems.Proofs.WinOddsCalibration

/- 2511.14292 · §2, CPI, EstEqPIM, NuStand, NuAug, §2 inference · https://arxiv.org/abs/2511.14292 -/
open BioProblems.Statements.WinOddsCalibration

theorem solution_pair (w m : ℝ) : (w-m)-((1-w)-(1-m))=2*(w-m) := by ring

theorem solution_calibration (n : ℕ) (w m : ℕ → ℝ) (v : ℝ) (_hn : 0 < n)
    (hs : (∑ i ∈ Finset.range n, ((w i-m i)-((1-w i)-(1-m i))))=0) :
    augmented ((∑ i ∈ Finset.range n, w i)/n) v
      ((∑ i ∈ Finset.range n, m i)/n)=v := by
  simp_rw [solution_pair] at hs
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hs
  have he : (∑ i ∈ Finset.range n, w i)=(∑ i ∈ Finset.range n, m i) := by linarith
  unfold augmented
  rw [he]
  ring

theorem solution_order (p q : ℝ) (hp : p < 1) (hq : q < 1) :
    odds p ≤ odds q ↔ p ≤ q := by
  unfold odds
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

theorem solution_wald_failure : odds (11/10) < odds (9/10) ∧ (9/10:ℝ) < 11/10 := by
  norm_num [odds]

theorem solution_penalty (p a b : ℝ) (hp : 0 < p) (hq : p < 1) :
    (1-p)*a^2/p+p*b^2/(1-p)+2*a*b=p*(1-p)*(a/p+b/(1-p))^2 := by
  have hr : 0 < 1-p := by linarith
  field_simp
  ring

theorem solution_half (p : ℝ) (h : p < 1) :
    odds p=1 ↔ p=1/2 := by
  rw [odds,div_eq_iff (by linarith)]
  constructor <;> intro he <;> linarith

end BioProblems.Proofs.WinOddsCalibration
