import BioProblems.Statements.SaturatedChannels
open BioProblems.Statements.SaturatedChannels

/- stationarity_partials, convexity_proof, prop:pointwise_minimizers and affine comparison.
   https://arxiv.org/src/2609.11213 -/
namespace BioProblems.Proofs.SaturatedChannels
noncomputable section

theorem solution_gap (a φ x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (H a φ y-H a φ x)*((1+x)*(1+y)) =
      a*(1+x)*(y-x)^2+(y-x)*(a*(1+x)^2+φ) := by
  unfold H
  have : 0 < 1+x := by positivity
  have : 0 < 1+y := by positivity
  field_simp
  ring

theorem solution_strict (a φ M x : ℝ) (ha : 0 < a) (hx : x ∈ Set.Icc 0 M)
    (h : ∀ y ∈ Set.Icc (0:ℝ) M, 0 ≤ (y-x)*(a*(1+x)^2+φ)) : optimal a φ M x := by
  refine ⟨hx,?_⟩
  intro y hy ne
  have h1 := hx.1
  have h2 := hy.1
  have hp := mul_pos (show 0 < a*(1+x) by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  have ht := add_pos_of_pos_of_nonneg hp (h y hy)
  rw [← solution_gap a φ x y h1 h2] at ht
  exact sub_pos.mp (pos_of_mul_pos_left ht (by positivity))

theorem solution_channels (a φ M : ℝ) (ha : 0 < a) (hm : 0 ≤ M) :
    (-a ≤ φ → optimal a φ M 0) ∧
    (φ ≤ -a*(1+M)^2 → optimal a φ M M) ∧
    (-a*(1+M)^2 < φ → φ < -a →
      let x := Real.sqrt (-φ/a)-1
      0 < x ∧ x < M ∧ optimal a φ M x ∧ 0 < -2*φ/(1+x)^3) := by
  refine ⟨fun h => solution_strict a φ M 0 ha ⟨le_rfl,hm⟩ ?_,
    fun h => solution_strict a φ M M ha ⟨hm,le_rfl⟩ ?_,?_⟩
  · intro y hy
    exact mul_nonneg (by linarith [hy.1]) (by linarith)
  · intro y hy
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hy.2) (by linarith)
  · intro lo hi x
    have hn : 0 < -φ := by linarith
    have h1 : 1 < -φ/a := (lt_div_iff₀ ha).mpr (by linarith)
    have h2 : -φ/a < (1+M)^2 := (div_lt_iff₀ ha).mpr (by linarith)
    have h3 := Real.sq_sqrt (div_pos hn ha).le
    have h4 := Real.sqrt_nonneg (-φ/a)
    have xl : 0 < x := by unfold x; nlinarith
    have xu : x < M := by unfold x; nlinarith
    have eq : a*(1+x)^2+φ = 0 := by
      unfold x
      rw [show 1+(Real.sqrt (-φ/a)-1) = Real.sqrt (-φ/a) by ring,h3,mul_div_cancel₀ _ ha.ne']
      ring
    refine ⟨xl,xu,solution_strict a φ M x ha ⟨xl.le,xu.le⟩ ?_,
      div_pos (by linarith) (by positivity)⟩
    intro y _
    rw [eq,mul_zero]

theorem solution_affine (d M y : ℝ) (hy : y ∈ Set.Icc 0 M) :
    (0 < d → 0 < y → 0 < d*y) ∧ (d < 0 → y < M → d*M < d*y) ∧
    (d = 0 → d*y = d*M) ∧ 0 ≤ y := by
  exact ⟨mul_pos,fun h k => mul_lt_mul_of_neg_left k h,fun h => by simp [h],hy.1⟩

end
end BioProblems.Proofs.SaturatedChannels
