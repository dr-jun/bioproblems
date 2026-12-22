import BioProblems.Statements.TumourCoverage

namespace BioProblems.Proofs.TumourCoverage
open BioProblems.Statements.TumourCoverage

variable {X : Type*} {f : X → ℝ} {w θ m : ℝ}

theorem solution_strict (hw : Worst f w) (hp : 0 < w) (ht : 0 < θ) :
    Covers f θ m ↔ θ/w < m := by
  obtain ⟨⟨x,hx⟩,hl⟩ := hw
  rw [div_lt_iff₀ hp]
  constructor
  · intro h
    simpa only [hx] using h x
  · intro h y
    have hm : 0 < m := pos_of_mul_pos_left (ht.trans h) hp.le
    exact h.trans_le (mul_le_mul_of_nonneg_left (hl y) hm.le)

theorem solution_no_minimizer (hw : Worst f w) (hp : 0 < w) (ht : 0 < θ)
    (h : Covers f θ m) : ∃ r, 0 < r ∧ r < m ∧ Covers f θ r := by
  have H := solution_strict (m := m) hw hp ht
  have hm := H.mp h
  have ha := div_pos ht hp
  refine ⟨(θ/w + m)/2, by linarith, by linarith, ?_⟩
  exact (solution_strict hw hp ht).mpr (by linarith)

theorem solution_closed (hw : Worst f w) (hp : 0 < w) (ht : 0 < θ) :
    (∀ x, θ ≤ m * f x) ↔ θ/w ≤ m := by
  obtain ⟨⟨x,hx⟩,hl⟩ := hw
  rw [div_le_iff₀ hp]
  constructor
  · intro h
    simpa only [hx] using h x
  · intro h y
    have hm : 0 < m := pos_of_mul_pos_left (ht.trans_le h) hp.le
    exact h.trans (mul_le_mul_of_nonneg_left (hl y) hm.le)

theorem solution_optimal_sites {I : Type*} (a : I → ℝ) (ha : ∀ i, 0 < a i)
    (i : I) (ht : 0 < θ) :
    (∀ j, θ / a i ≤ θ / a j) ↔ ∀ j, a j ≤ a i := by
  apply forall_congr'
  intro j
  rw [div_le_div_iff₀ (ha i) (ha j), mul_le_mul_iff_right₀ ht]

theorem solution_gaussian_normalization :
    4 * Real.pi ≠ 1 ∧ (4 * Real.pi) ^ 3 / (4 * Real.pi) = (4 * Real.pi)^2 := by
  have := Real.pi_gt_three
  exact ⟨by linarith, by field_simp⟩

theorem solution_uptake_sign (A B p q : ℝ) (h : A * p = B * q)
    (x y : ℝ) :
    A*p*(x+y) + B*q*(x-y) = 2*A*p*x ∧
    A*p*(x+y) - B*q*(x-y) = 2*A*p*y := by
  rw [← h]
  constructor <;> ring

theorem solution_flux (a k m : ℝ) (ha : 0 < a) (hk : 0 < k) (hm : 0 < m) :
    -a*(k*m) < 0 ∧ 0 < k*m ∧ -a*m + k*m = -(a-k)*m := by
  exact ⟨mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (mul_pos hk hm), mul_pos hk hm, by ring⟩

theorem solution_threshold_gap : (0.5 : ℝ) = 10000000 * (0.5 / 10000000) ∧
    (0.5 : ℝ) ≠ 0.5 / 10000000 := by norm_num

/-- After capping the singular kernel above the possible worst response,
compactness supplies the attained value needed by the strict theorem. -/
theorem solution_min_response {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [Nonempty Y] (g : Y → ℝ) (hc : Continuous g) (hp : ∀ y, 0 < g y) :
    ∃ v, 0 < v ∧ Worst g v := by
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  exact ⟨g y, hp y, ⟨y,rfl⟩, fun z => hy (Set.mem_univ z)⟩

theorem solution_caps {I : Type*} [Fintype I] (a p : I → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (ha : ∀ i, 0 ≤ a i) (hp : ∀ i, 0 < p i) :
    min B (∑ i, p i * min (a i) (B/p i)) =
    min B (∑ i, p i * a i) := by
  classical
  by_cases h : ∀ i, a i ≤ B / p i
  · have e : ∀ i, min (a i) (B/p i) = a i := fun i => min_eq_left (h i)
    simp only [e]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have he : p i * (B/p i) = B := by rw [mul_div_cancel₀ _ (hp i).ne']
    have hl : B ≤ ∑ j, p j * min (a j) (B/p j) := by
      calc
        B = p i * min (a i) (B/p i) := by rw [min_eq_right hi.le, he]
        _ ≤ _ := Finset.single_le_sum
          (fun j _ => mul_nonneg (hp j).le (le_min (ha j) (div_nonneg hb (hp j).le)))
          (Finset.mem_univ i)
    have hr : B ≤ ∑ j, p j * a j := hl.trans (Finset.sum_le_sum
      (fun j _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hp j).le))
    rw [min_eq_left hl, min_eq_left hr]

end BioProblems.Proofs.TumourCoverage
