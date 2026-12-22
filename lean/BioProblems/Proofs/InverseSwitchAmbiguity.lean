import BioProblems.Statements.InverseSwitchAmbiguity
open BioProblems.Statements.InverseSwitchAmbiguity

namespace BioProblems.Proofs.InverseSwitchAmbiguity

/- PMC4263113 · Eqs. (1), (2), (7)–(13), Tables 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4263113/ -/
theorem solution_transpose {m n : ℕ} (Y : Fin m → Fin n → ℕ) (c : Fin m → ℝ)
    (hc : ∀ i, 0 < c i) (j : Fin n) :
    Real.log (monomial Y c j) = ∑ i, (Y i j : ℝ)*Real.log (c i) := by
  unfold monomial
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (hc i).ne')]
  simp only [Real.log_pow]
theorem solution_row_counterexample :
    Real.log (Real.exp 1 ^ (1:ℕ) * Real.exp 1 ^ (0:ℕ)) = 1 ∧
    Real.log (Real.exp 1 ^ (1:ℕ) * Real.exp 1 ^ (0:ℕ)) ≠
      1*Real.log (Real.exp 1)+2*Real.log (Real.exp 1) := by
  norm_num [Real.log_exp]
theorem solution_tangency (a b h : ℝ) (ha : a ≠ 0) :
    block a b h = 0 ↔ h*(-b/a) = 0 := by
  have id : block a b h = h*(-b/a)*a := by
    unfold block
    field_simp
    ring
  rw [id,mul_eq_zero,or_iff_left ha]
theorem solution_time_scaling (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (x : ℝ) :
    (a*f x = 0 ↔ f x = 0) ∧ (a*f x < 0 ↔ f x < 0) := by
  exact ⟨by simp [ha.ne'],by simpa only [mul_zero] using
    (mul_lt_mul_iff_right₀ ha : a*f x < a*0 ↔ f x < 0)⟩
theorem solution_equilibrium_curve {f : ℝ → ℝ} (a : ℝ) (_ha : 0 < a)
    (x : ℝ → ℝ) (h : ∀ t, HasDerivAt x (f (x t)) t) (t : ℝ) :
    HasDerivAt (fun s => x (a*s)) (a*f (x (a*t))) t := by
  simpa only [Function.comp_def, mul_one, mul_comm] using
    (h (a*t)).comp t ((hasDerivAt_id' t).const_mul a)

end BioProblems.Proofs.InverseSwitchAmbiguity
