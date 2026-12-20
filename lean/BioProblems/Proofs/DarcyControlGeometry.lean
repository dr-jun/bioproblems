import BioProblems.Statements.DarcyControlGeometry
open BioProblems.Statements.DarcyControlGeometry

/- CHHS, global weak solutions and subsequent uniqueness question, admissible controls, NCLO2 and second-order sufficient condition.
   https://arxiv.org/src/2308.01569 -/
namespace BioProblems.Proofs.DarcyControlGeometry
noncomputable section

-- Volume and time one. S is terminal tracking error squared, Q control energy.
theorem solution_global (m S Q : ℝ) (budget : m ≤ 1/2)
    (state : (m-1)^2 ≤ S) :
    price (1/4) (1/4) + (Q-m+1/4)/4 ≤ price S Q := by
  unfold price
  nlinarith [sq_nonneg (m-1/2)]

theorem solution_bad_clip :
    let adj := (1:ℝ)/2-1
    let β := (1:ℝ)/2
    clip (-adj/β) = 1 ∧ 1/2 < clip (-adj/β) ∧
    ∀ m : ℝ, m ≤ 1/2 → 0 ≤ (adj+β*(1/2))*(m-1/2) := by
  norm_num [clip]
  intros
  linarith

-- Whole feasible set metric projection, including an active mass cap.
theorem solution_corrected (m Q : ℝ) (cap : m ≤ 1/2) (h : m^2 ≤ Q) :
    1/4+(Q-m+1/4) ≤ Q-2*m+1 ∧
    (Q-2*m+1=1/4 → m=1/2 ∧ Q=1/4) := by
  constructor
  · linarith
  · intro he
    have hm : m=1/2 := by nlinarith [sq_nonneg (m-1/2)]
    exact ⟨hm,by linarith⟩


-- A simultaneous positive lower bound on viscosity and its derivative
-- on the entire real line would make assumption (A2) empty.
theorem solution_derivative_reading (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (m : ℝ) (hm : 0 < m) (hv : ∀ x, m ≤ f x) (hd : ∀ x, m ≤ deriv f x) :
    False := by
  let a := -(f 0 / m)
  have h0 := hm.trans_le (hv 0)
  have ha : a < 0 := neg_neg_of_pos (div_pos h0 hm)
  obtain ⟨c,_,hc⟩ := exists_deriv_eq_slope f ha hf.continuous.continuousOn hf.differentiableOn
  have h := hd c
  rw [hc, le_div_iff₀ (sub_pos.mpr ha)] at h
  have eq : m*(0-a)=f 0 := by
    dsimp [a]
    rw [zero_sub,neg_neg,mul_div_cancel₀ _ hm.ne']
  linarith [hv a]

-- The repaired two-sided viscosity requirement allows variable coefficients.
theorem solution_valid_bounds (x : ℝ) :
    1 ≤ 2+Real.sin x ∧ 2+Real.sin x ≤ 3 ∧ |Real.cos x| ≤ 1 ∧ |Real.sin x| ≤ 1 :=
  ⟨by linarith [Real.neg_one_le_sin x],by linarith [Real.sin_le_one x],
    Real.abs_cos_le_one x,Real.abs_sin_le_one x⟩

end
end BioProblems.Proofs.DarcyControlGeometry
