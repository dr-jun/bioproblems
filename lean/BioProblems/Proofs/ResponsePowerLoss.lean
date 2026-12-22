import BioProblems.Statements.ResponsePowerLoss
open BioProblems.Statements.ResponsePowerLoss

namespace BioProblems.Proofs.ResponsePowerLoss

/- PMC5072688 · Eqs. 3–8, Figs. 3–4, Table 3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC5072688/ -/
theorem solution_raw_counter : term (1/4) (1/2) / Real.log 2 < 0 := by
  unfold term
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num)))
    (Real.log_pos (by norm_num))

theorem solution_lower (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p-q ≤ term p q := by
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
  rw [Real.log_div hq.ne' hp.ne',mul_sub p (q/p),mul_div_cancel₀ _ hp.ne'] at h
  unfold term
  rw [Real.log_div hp.ne' hq.ne']
  linarith

theorem solution_strict (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hpu : p < 1) (hqu : q < 1) (hne : p ≠ q) : 0 < bern p q := by
  have hn : q/p ≠ 1 := fun h => hne ((div_eq_one_iff_eq hp.ne').mp h).symm
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp) hn) hp
  rw [Real.log_div hq.ne' hp.ne',mul_sub p (q/p),mul_div_cancel₀ _ hp.ne'] at h
  have u := solution_lower (1-p) (1-q) (by linarith) (by linarith)
  unfold bern
  unfold term at u ⊢
  rw [Real.log_div hp.ne' hq.ne']
  linarith

theorem solution_zero (p : ℝ) (hp : 0 < p) (h : p < 1) : bern p p = 0 := by
  simp [bern,term,div_self hp.ne',div_self (sub_pos.mpr h).ne']

theorem solution_design (a b c t x : ℝ) :
    a + (b+2*t)*x + (c-t)*(2*x) = a+b*x+c*(2*x) := by ring

end BioProblems.Proofs.ResponsePowerLoss
