import BioProblems.Statements.NutrientBox
open BioProblems.Statements.NutrientBox

/- cost, Uad, ss1–ss5, H1–H6, Theorems 4.1–4.3, Remark 5.
   https://arxiv.org/src/1601.04567 -/
namespace BioProblems.Proofs.NutrientBox
noncomputable section

theorem solution_projection (l h u b r : ℝ) (hu : u ∈ Set.Icc l h) (hb : 0 < b) :
    VI l h u b r ↔ u = clip l h (-r/b) := by
  have hl := hu.1
  have hh := hu.2
  let x := -r/b
  have he : x*b = -r := div_mul_cancel₀ _ hb.ne'
  have hx : clip l h x ∈ Set.Icc l h := ⟨le_max_left _ _,
    max_le (hl.trans hh) (min_le_right _ _)⟩
  have hp : VI l h (clip l h x) b r := by
    intro v hv
    unfold clip
    rcases le_total x l with e|e
    · rw [max_eq_left ((min_le_left x h).trans e)]
      exact mul_nonneg (by nlinarith) (sub_nonneg.mpr hv.1)
    · rcases le_total x h with k|k
      · rw [min_eq_left k,max_eq_right e, show r+b*x=0 by linarith,zero_mul]
      · rw [min_eq_right k,max_eq_right (hl.trans hh)]
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (sub_nonpos.mpr hv.2)
  constructor
  · intro hv
    change u = clip l h x
    by_contra ne
    nlinarith [hv _ hx,hp u hu,mul_pos hb (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
  · exact fun e => e.symm ▸ hp

theorem solution_free (l h u r : ℝ) (hu : u ∈ Set.Icc l h) :
    VI l h u 0 r ↔ (0 < r → u=l) ∧ (r < 0 → u=h) := by
  constructor
  · intro H
    constructor
    · intro hr
      by_contra ne
      have a := H l ⟨le_rfl,hu.1.trans hu.2⟩
      nlinarith [mul_neg_of_pos_of_neg hr (sub_neg.mpr (hu.1.lt_of_ne (Ne.symm ne)))]
    · intro hr
      by_contra ne
      have a := H h ⟨hu.1.trans hu.2,le_rfl⟩
      nlinarith [mul_neg_of_neg_of_pos hr (sub_pos.mpr (hu.2.lt_of_ne ne))]
  · rintro ⟨a,b⟩ v hv
    rw [zero_mul,add_zero]
    rcases lt_trichotomy r 0 with h1|h1|h1
    · rw [b h1]
      exact mul_nonneg_of_nonpos_of_nonpos h1.le (sub_nonpos.mpr hv.2)
    · simp [h1]
    · rw [a h1]
      exact mul_nonneg h1.le (sub_nonneg.mpr hv.1)
theorem solution_trace {X : Type} [TopologicalSpace X] (f : X → ℝ) (hf : Continuous f)
    (x : X) (hx : x ∈ closure {z | f z = 0}) : f x = 0 :=
  closure_minimal (Set.Subset.refl _) (isClosed_eq hf continuous_const) hx
theorem solution_boundary : (2:ℝ)*1 ≠ 0 ∧ (2:ℝ)*1-2*1^3 = 0 := by norm_num

theorem solution_incompatible (f : ℝ → ℝ) (hf : ContinuousAt f 0)
    (h : ∀ t : ℝ, 0 < t → f t = 0) : f 0 ≠ 2 := by
  intro he
  obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp hf 1 (by norm_num)
  have e := H (x := δ/2) (by rw [Real.dist_eq,sub_zero,abs_of_pos (by linarith)];linarith)
  rw [he,h (δ/2) (by linarith)] at e
  norm_num [Real.dist_eq] at e

-- The integrated Laplacian is a continuous linear functional on H².
-- A sequence of Neumann slices cannot converge weakly to the quadratic datum.
theorem solution_no_flux_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (u₀ : E) (flux : E →L[ℝ] ℝ) (V : ℝ) (hv : 0 < V)
    (h : ∀ n, flux (u n) = 0) (hi : flux u₀ = 6 * V) :
    ¬ (∀ f : E →L[ℝ] ℝ, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds (f u₀))) := by
  intro H
  have a := H flux
  simp only [h, hi] at a
  have b : 0 = 6 * V := tendsto_nhds_unique tendsto_const_nhds a
  linarith

theorem solution_compatible_stationary (z w : ℝ) (hw : w = z) :
    (0:ℝ) = 1*(z-w) ∧ (0:ℝ) = -(1*(z-w))+0 ∧
    ∀ x y u : ℝ, 0 ≤ (x-z)^2 + (y-z)^2 + u^2 := by
  subst w
  exact ⟨by ring, by ring, fun x y u => by positivity⟩

end
end BioProblems.Proofs.NutrientBox
