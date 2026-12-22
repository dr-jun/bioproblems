import BioProblems.Statements.RegulatorScaleOrbit
open BioProblems.Statements.RegulatorScaleOrbit

namespace BioProblems.Proofs.RegulatorScaleOrbit

/- PMC2832896, equation (5), spline reconstruction and training, publisher PDF · https://pmc.ncbi.nlm.nih.gov/articles/PMC2832896/ -/
theorem solution_activation (k K p r : ℝ) (hr : 0 < r) (h : 0 < K) :
    act k (r*K) (r*p) = act k K p := by
  unfold act
  have hx : 0 < (r*K)^4+(r*p)^4 := by positivity
  have hy : 0 < K^4+p^4 := by positivity
  rw [div_eq_div_iff hx.ne' hy.ne']
  ring

theorem solution_repression (k K p r : ℝ) (hr : 0 < r) (h : 0 < K) :
    rep (r^4*k) (r*K) (r*p) = rep k K p := by
  unfold rep
  have hx : 0 < (r*K)^4+(r*p)^4 := by positivity
  have hy : 0 < K^4+p^4 := by positivity
  rw [div_eq_div_iff hx.ne' hy.ne']
  ring

theorem solution_distinct (r K : ℝ) (h : 0 < K) (hr : r < 1) : r*K < K := by
  nlinarith

theorem solution_bounded (x r M : ℝ) (hx : 0 ≤ x) (hm : x ≤ M)
    (hr : 0 ≤ r) (h : r ≤ 1) : 0 ≤ r*x ∧ r*x ≤ M :=
  ⟨mul_nonneg hr hx, by nlinarith⟩

theorem solution_identified (k K p q : ℝ) (hk : 0 < k) (h : 0 < K)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : act k K p = act k K q) : p = q := by
  unfold act at he
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have h₁ : k*K^4*(p^4-q^4) = 0 := by linarith
  have h₂ := (mul_eq_zero.mp h₁).resolve_left (by positivity)
  exact (pow_left_inj₀ hp hq (by decide : 4 ≠ 0)).mp (sub_eq_zero.mp h₂)

end BioProblems.Proofs.RegulatorScaleOrbit
