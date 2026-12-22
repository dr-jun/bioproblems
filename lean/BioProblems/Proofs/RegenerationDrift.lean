import BioProblems.Statements.RegenerationDrift
open BioProblems.Statements.RegenerationDrift

namespace BioProblems.Proofs.RegenerationDrift

/- PMC13824067 · Fig 4B–G, Fig 5, Wright–Fisher variance and statistical analysis · https://pmc-oa-opendata.s3.amazonaws.com/PMC13824067.1/PMC13824067.1.xml -/
theorem solution_conditional (p m2 n : ℝ) (h : m2-p^2 = diversity p/n) :
    p-m2 = (1-1/n)*diversity p := by
  unfold diversity at *
  rw [div_eq_mul_one_div] at h
  linarith
theorem solution_rounds (H : ℕ → ℝ) (p n : ℝ) (hi : H 0 = diversity p)
    (step : ∀ t, H (t+1) = (1-1/n)*H t) (t : ℕ) :
    H t = (1-1/n)^t*diversity p := by
  induction t with
  | zero => simpa using hi
  | succ t ih => rw [step,ih,pow_succ]; ring
theorem solution_variance (h p z : ℝ) (hz : p-z=h) :
    z-p^2 = diversity p-h := by unfold diversity; linarith
theorem solution_identifiable (p m n : ℝ) (hp : 0 < p) (hq : p < 1)
    (hm : 0 < m) (hn : 0 < n) :
    diversity p/m = diversity p/n ↔ m=n := by
  have hh : 0 < diversity p := mul_pos hp (sub_pos.mpr hq)
  rw [div_eq_div_iff hm.ne' hn.ne',mul_right_inj' hh.ne',eq_comm]
theorem solution_vaf (p : ℝ) : diversity p/4 = p/2*(1/2-p/2) := by
  unfold diversity; ring
theorem solution_grid_bound (i n : ℕ) (hi : 0 < i) (hin : i < n) :
    (n:ℝ)-1 ≤ (i:ℝ)*(n-i : ℝ) := by
  have a : (1:ℝ) ≤ i := by exact_mod_cast hi
  have b : (i:ℝ)+1 ≤ n := by exact_mod_cast hin
  nlinarith
theorem solution_heterozygote (p m n : ℝ) (hp : 0 < p) (hq : p < 1)
    (hm : 0 < m) (hn : m < n) : diversity p/n < diversity p/m := by
  exact div_lt_div_of_pos_left (mul_pos hp (sub_pos.mpr hq)) hm hn

end BioProblems.Proofs.RegenerationDrift
