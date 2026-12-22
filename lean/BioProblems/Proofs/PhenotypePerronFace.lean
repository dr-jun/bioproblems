import BioProblems.Statements.PhenotypePerronFace
open BioProblems.Statements.PhenotypePerronFace

namespace BioProblems.Proofs.PhenotypePerronFace

/- arXiv 1311.6222, Theorem 1 and Appendix B, frequency equation · https://arxiv.org/abs/1311.6222 -/
theorem solution_perturb {ι : Type} [Fintype ι] (x u : ι → ℝ)
    (hx : simplex x) (hu : simplex u) (e : ℝ) (he : 0 < e) (he' : e ≤ 1)
    (w : (ι → ℝ) →ₗ[ℝ] ℝ) (hw : w x = 0) (hwu : w u = 1) :
    simplex ((1-e) • x + e • u) ∧ w ((1-e) • x + e • u) = e ∧ 0 < e := by
  refine ⟨⟨?_, ?_⟩, ?_, he⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr he') (hx.1 i)) (mul_nonneg he.le (hu.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hu.2]
    ring
  · simp [hw, hwu]

theorem solution_normalization_error :
    (0:ℝ)+0 ≠ 1 ∧ ∑ i : Fin 3, (![0,1,0] : Fin 3 → ℝ) i = 1 := by
  norm_num [Fin.sum_univ_succ]

theorem solution_normalize {ι : Type} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : 0 < ∑ i, x i) : simplex (fun i => x i / ∑ j, x j) := by
  exact ⟨fun i => div_nonneg (hx i) h.le, by rw [← Finset.sum_div, div_self h.ne']⟩

theorem solution_uniform (u c z d M ε δ : ℝ)
    (hu : |u| ≤ 1) (hz : |z-c*u| ≤ M*δ) (hd : |d-c| ≤ M*δ)
    (hl : 1/2 ≤ d) (he : 0 < ε) (hm : 4*M*δ < ε) :
    |z/d-u| < ε := by
  rw [div_sub' (by linarith : d ≠ 0), abs_div, abs_of_pos (by linarith : 0 < d)]
  apply (div_lt_iff₀ (by linarith : 0 < d)).mpr
  have h := mul_le_mul_of_nonneg_left hu (abs_nonneg (d-c))
  rw [← abs_mul] at h
  have ht := abs_sub_le (z-c*u) 0 ((d-c)*u)
  rw [sub_zero, zero_sub, abs_neg] at ht
  rw [show z - d * u = (z-c*u)-(d-c)*u by ring]
  linarith [mul_le_mul_of_nonneg_left hl he.le]

theorem solution_no_stable_separated_set {X : Type} [MetricSpace X] (u p : X)
    (F : ℝ → X → X) (S : Set X) (hp : p ∈ S) (r : ℝ) (hr : 0 < r)
    (sep : ∀ q ∈ S, r ≤ dist u q)
    (dense : ∀ δ : ℝ, 0 < δ → ∃ x, dist x p < δ ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 ≤ t ∧ dist u (F t x) < ε) :
    ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, ∀ x, dist x y < δ →
      ∀ t : ℝ, 0 ≤ t → ∃ q ∈ S, dist (F t x) q < ε) := by
  intro stable
  obtain ⟨δ,hδ,h⟩ := stable (r/2) (half_pos hr)
  obtain ⟨x,hx,hx'⟩ := dense δ hδ
  obtain ⟨t,ht,ht'⟩ := hx' (r/2) (half_pos hr)
  obtain ⟨q,hq,hq'⟩ := h p hp x hx t ht
  linarith [dist_triangle u (F t x) q, sep q hq]

end BioProblems.Proofs.PhenotypePerronFace
