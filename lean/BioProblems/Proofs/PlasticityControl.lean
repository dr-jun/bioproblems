import BioProblems.Statements.PlasticityControl
open BioProblems.Statements.PlasticityControl

/- Models and methods, Supplement df0ftsuppl, avgratessuppl, (A), thm:linearcase and thm:uniformcase.
   https://arxiv.org/src/2412.16391 -/
namespace BioProblems.Proofs.PlasticityControl
noncomputable section

theorem solution_net_birth (b₀ d₀ b₁ d₁ s t m n : ℝ) :
    ((b₀-d₀-m)*s+n*t)+((b₁-d₁-n)*t+m*s)=(b₀-d₀)*s+(b₁-d₁)*t := by ring

theorem solution_printed_birth :
    (3-1:ℝ) ≠ 2-1 ∧ (3-1-1:ℝ)+1 ≠ (2-1)*1 := by norm_num

theorem solution_root (a b m n x : ℝ) (hx : drift a b m n x = 0) :
    poly a b m n (growth a b x) = 0 ∧
    (growth a b x-b+n)*(1-x) = m*x ∧
    (growth a b x-a+m)*x = n*(1-x) := by
  unfold drift at hx
  unfold poly growth
  refine ⟨?_,?_,?_⟩
  · linear_combination (b-a) * hx
  · linear_combination hx
  · linear_combination -hx

theorem solution_compare (a A b m n r R : ℝ)
    (h : a ≤ A) (hr : poly a b m n r=0) (hR : poly A b m n R=0)
    (u : 0 < r-b+n) (v : 0 < R-A+m) : r ≤ R := by
  unfold poly at *
  by_contra! w
  have e : (r-R)*(r-b+n + (R-A+m))=(a-A)*(r-b+n) := by
    linear_combination hr - hR
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) u.le))
    (e ▸ mul_pos (sub_pos.mpr w) (add_pos u v) : 0 < (a-A)*(r-b+n))

theorem solution_transient (a b m n s x : ℝ) :
    x*drift a b m n x - (growth a b x-s)*x*(1-x) =
      (s-b+n)*x*(1-x)-m*x^2 := by unfold drift growth; ring

theorem solution_no_finite_hit (x y : ℝ) (h : y < x) (a b m n : ℝ)
    (he : drift a b m n y = 0) :
    drift a b m n x = (x-y)*((a-b)*(1-x-y)-m-n) ∧ 0 < x-y := by
  refine ⟨?_,sub_pos.mpr h⟩
  unfold drift at *
  linear_combination he

theorem solution_tail (x y : ℝ) (he : drift 2 1 2 1 y = 0)
    (h : y < x) : drift 2 1 2 1 x = -(2+x+y)*(x-y) ∧
    growth 2 1 x - growth 2 1 y > 0 := by
  unfold drift growth at *
  constructor
  · linear_combination he
  · linarith

theorem solution_tangent (a k c t : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    net a k t - k/(1+t)^2*(c-t) ≤ net a k c := by
  have h : net a k c - (net a k t - k/(1+t)^2*(c-t)) =
      k*(c-t)^2/((1+c)*(1+t)^2) := by
    unfold net
    field_simp
    ring
  exact sub_nonneg.mp (h.symm ▸ (by positivity : 0 ≤ k*(c-t)^2/((1+c)*(1+t)^2)))

theorem solution_on (a k c C : ℝ) (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : c ≤ C) :
    net a k C ≤ net a k c := by
  have hC := hc.trans hd
  unfold net
  apply sub_le_sub_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hd hk]

end
end BioProblems.Proofs.PlasticityControl
