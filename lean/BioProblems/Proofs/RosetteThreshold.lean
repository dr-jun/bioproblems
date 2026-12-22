import BioProblems.Statements.RosetteThreshold
open BioProblems.Statements.RosetteThreshold

namespace BioProblems.Proofs.RosetteThreshold

/- 2211.05591 · Fig 1 and Supplement Mean-field model, model_junction2–5, lpunto1 and l1eQf · https://arxiv.org/src/2211.05591 -/
theorem solution_invariant (C E h l v : ℝ) (hh : 0 < h) :
    -E*(l-v)+(E/h)*(h*(l-v))=0 ∧
    (-E*(l-v)+(C/h)*(h*(l-v))=0 ↔ C=E ∨ l=v) := by
  have e (a : ℝ) : -E*(l-v)+(a/h)*(h*(l-v))=(a-E)*(l-v) := by field_simp; ring
  rw [e E,e C]
  simp [mul_eq_zero,sub_eq_zero]
theorem solution_counterexample :
    -(2:ℝ)*(2-1) ≠ -((1:ℝ)/1)*(1*(2-1)) := by norm_num
theorem solution_condition (L k g b : ℝ) (h : 0 < L) (hg : 0 < g) :
    (∃ x : ℝ, 0 < x ∧ x < L ∧ (2*k+g-b)*x = L*(2*k-b)) ↔ b < 2*k := by
  constructor
  · rintro ⟨x,hx,hl,e⟩
    by_contra! bad
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl.le) (sub_nonpos.mpr bad),mul_pos hg hx]
  · intro hb
    have hd : 0 < 2*k+g-b := by linarith
    exact ⟨eqLength L k g b,div_pos (mul_pos h (sub_pos.mpr hb)) hd,
      (div_lt_iff₀ hd).mpr (by nlinarith [mul_pos hg h]),mul_div_cancel₀ _ hd.ne'⟩
theorem solution_endpoint (L k g x : ℝ) (h : 0 < L) (hg : 0 < g) :
    ((2*k+g-2*k)*x=L*(2*k-2*k) ↔ x=0) ∧
    ¬(2*k+g-(2*k+g))*x=L*(2*k-(2*k+g)) := by
  constructor
  · simp [hg.ne']
  · nlinarith [mul_pos h hg]
theorem solution_global (C E h x y : ℝ) (hh : 0 < h) :
    C/h*x-E/h*y < 0 ↔ C*x < E*y := by
  rw [sub_neg,div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hh]

end BioProblems.Proofs.RosetteThreshold
