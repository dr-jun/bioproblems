import BioProblems.Statements.EffectiveRateAliasing
open BioProblems.Statements.EffectiveRateAliasing

namespace BioProblems.Proofs.EffectiveRateAliasing

/- PMC13132453 · Eqs. (1)–(3), model reduction and Eqs. (6)–(7) · https://pmc.ncbi.nlm.nih.gov/articles/PMC13132453/ -/
theorem solution_equivalence (a b f k l u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    eff (u*a) (u*b) f (v*k) (v*l) = eff a b f k l := by
  unfold eff
  rw [← mul_add, mul_div_mul_left _ _ hv, show 2*(u*a)*f = u*(2*a*f) by ring,
    mul_div_mul_left _ _ hu]
theorem solution_compensation (a b f k l u : ℝ) (hu : 0 < u) :
    eff a b (f/u^2) (u*k) l = eff a b f k l := by
  unfold eff
  rw [show u*k/l=u*(k/l) by ring,mul_pow]
  field_simp
theorem solution_not_unique (a b f k l : ℝ) (hk : 0 < k) (hl : 0 < l) :
    ∃ x y, k < x ∧ l < y ∧ eff a b f k l = eff a b f x y := by
  refine ⟨2*k,2*l,by linarith,by linarith,?_⟩
  simpa using (solution_equivalence a b f k l 1 2 (by norm_num) (by norm_num)).symm

end BioProblems.Proofs.EffectiveRateAliasing
