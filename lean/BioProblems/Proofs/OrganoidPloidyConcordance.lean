import BioProblems.Statements.OrganoidPloidyConcordance

namespace BioProblems.Proofs.OrganoidPloidyConcordance

/- PMC6328084 · Copy number variation, Ranking concordance or discordance between models and chromosome-specific concordance · https://pmc.ncbi.nlm.nih.gov/articles/PMC6328084/ -/
open BioProblems.Statements.OrganoidPloidyConcordance

theorem solution_boundary (x y p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    agrees x y p q ↔ 4*|x*q-y*p| ≤ p*q := by
  unfold agrees
  rw [show x/p-y/q=(x*q-y*p)/(p*q) by field_simp,
    abs_div,abs_of_pos (mul_pos hp hq),div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_invariance (x y p q a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    agrees (a*x) (b*y) (a*p) (b*q) ↔ agrees x y p q := by
  unfold agrees
  rw [mul_div_mul_left _ _ ha,mul_div_mul_left _ _ hb]

theorem solution_either (i t x c : ℝ) :
    score i t x (t+x-c) = i/c := by
  unfold score
  rw [show t+x-(t+x-c)=c by ring]

theorem solution_coverage (i t x c : ℝ) (hc : 0 < c) :
    score i t x c = i/c * (c/(t+x-c)) := by
  rw [← mul_div_assoc,div_mul_cancel₀ _ hc.ne']
  rfl

theorem solution_missing : score 1 2 2 3 = 1 ∧ score 1 2 2 1 = 1/3 := by norm_num [score]

theorem solution_trio (x y z p q r : ℝ) (h : agrees x y p q) (k : agrees y z q r) :
    |x/p-z/r| ≤ 1/2 := by
  unfold agrees at h k
  linarith [abs_sub_le (x/p) (y/q) (z/r)]

theorem solution_sharp :
    agrees 4 5 4 4 ∧ agrees 5 6 4 4 ∧ ¬ agrees 4 6 4 4 ∧ |(4:ℝ)/4-6/4|=1/2 := by
  norm_num [agrees]

end BioProblems.Proofs.OrganoidPloidyConcordance
