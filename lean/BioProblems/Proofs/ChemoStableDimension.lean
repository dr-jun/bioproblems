import BioProblems.Statements.ChemoStableDimension

open BioProblems.Statements.ChemoStableDimension

/- Eqs. (1.3), (1.8)–(1.11), Remark 3.1, Theorems 4.1–4.2
   https://arxiv.org/src/1803.05330 -/
namespace BioProblems.Proofs.ChemoStableDimension
noncomputable section

theorem solution_no_nonnegative_root (l : ℝ) (h : 0 ≤ l) :
    (l+1/2)^2*(l+5/2)*(l+1) ≠ 0 := by positivity
theorem solution_decay (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x*(1-x-y-z-3/2) ≤ -x/2 ∧ y*(1-y-x-3/2) ≤ -y/2 := by
  constructor <;> nlinarith [mul_nonneg hx hy,mul_nonneg hx hz]
theorem solution_wrong_pk : ¬ HasDerivAt (fun _ : ℝ => (1:ℝ)) (-1) 0 := by
  intro h
  linarith [h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))]
theorem solution_correct_pk (x : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  simpa using (hasDerivAt_id' x).neg.exp

end
end BioProblems.Proofs.ChemoStableDimension
