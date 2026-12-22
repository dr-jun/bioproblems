import BioProblems.Statements.StrictRewardCalibration
open BioProblems.Statements.StrictRewardCalibration

namespace BioProblems.Proofs.StrictRewardCalibration

/- arXiv:2505.17285v1 · Assumptions I–V, DTR Fisher Consistency, product ψ, N1–N2, F1–F2, paragraph following Necessary conditions · https://arxiv.org/abs/2505.17285v1 -/
open Filter Topology MeasureTheory

theorem solution_decoder (x y : ℝ) :
    encodeChoice x y = .one ↔ y < x := by
  unfold encodeChoice
  split_ifs <;> simp_all

theorem solution_support (x y : ℝ) (hy : 0 ≤ y) :
    (∀ s, reward s x y ≤ max x y + y) ∧
    ∃ s, reward s x y = max x y + y ∧ outcome s x y = max x y := by
  constructor
  · intro s
    cases s <;> simp only [reward] <;> linarith [le_max_left x y,le_max_right x y]
  · rcases le_total x y with h|h
    · exact ⟨.two,by simp [reward,outcome,max_eq_right h,two_mul]⟩
    · exact ⟨.one,by simp [reward,outcome,max_eq_left h]⟩

theorem solution_boundary_failure :
    outcome .exceptional 1 0 < max 1 0 ∧
    ∀ s, reward s 1 0 ≤ reward .exceptional 1 0 := by
  constructor
  · norm_num [outcome]
  · intro s; cases s <;> norm_num [reward]

theorem solution_positive_calibration (s : Score) (x y : ℝ) (_hy : 0 < y)
    :
    reward s x y ≤ max x y + y - min y (max x y - outcome s x y) := by
  have h₁ := min_le_left y (max x y - outcome s x y)
  have h₂ := min_le_right y (max x y - outcome s x y)
  cases s <;> simp only [outcome,reward] at * <;>
    linarith [le_max_left x y, le_max_right x y]

theorem solution_policy_bound (s : Score) (x y r t m M : ℝ)
    (hm : 0 < m) (ht : m ≤ t) (_hr : 0 ≤ r)
    (hx : r ≤ x) (hy : t ≤ y) (hM : max x y ≤ M) :
    0 ≤ max x y - outcome s r t ∧
    m*(max x y - outcome s r t) ≤ M*(max x y + y - reward s r t) := by
  have h1 := le_max_left x y
  have h2 := le_max_right x y
  have h3 : m ≤ M := by linarith
  have h4 : 0 ≤ M := by linarith
  cases s with
  | one =>
    simp only [outcome,reward]
    exact ⟨by linarith,mul_le_mul h3 (by linarith) (by linarith) h4⟩
  | two =>
    simp only [outcome,reward]
    exact ⟨by linarith,mul_le_mul h3 (by linarith) (by linarith) h4⟩
  | exceptional =>
    simp only [outcome,reward]
    refine ⟨by linarith,?_⟩
    calc
      _ ≤ m*M := mul_le_mul_of_nonneg_left (by linarith) hm.le
      _ = M*m := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h4

theorem solution_integrated_regret {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (m M : ℝ) (x y r t : Ω → ℝ) (s : Ω → Score)
    (hm : 0 < m)
    (h : ∀ᵐ i ∂μ, m ≤ t i ∧ 0 ≤ r i ∧ r i ≤ x i ∧ t i ≤ y i ∧ max (x i) (y i) ≤ M)
    (hi : Integrable (fun i => max (x i) (y i) - outcome (s i) (r i) (t i)) μ)
    (hj : Integrable (fun i => max (x i) (y i) + y i - reward (s i) (r i) (t i)) μ) :
    m * (∫ i, max (x i) (y i) - outcome (s i) (r i) (t i) ∂μ) ≤
    M * (∫ i, max (x i) (y i) + y i - reward (s i) (r i) (t i) ∂μ) := by
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae (hi.const_mul m) (hj.const_mul M)
  filter_upwards [h] with i h'
  exact (solution_policy_bound _ _ _ _ _ _ _ hm h'.1 h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2).2

theorem solution_every_sequence (v w : ℕ → ℝ) (x y m M : ℝ) (hm : 0 < m)
    (hv : ∀ i, v i ≤ x)
    (hb : ∀ i, m*(x-v i) ≤ M*(y-w i))
    (hw : Tendsto w atTop (𝓝 y)) : Tendsto v atTop (𝓝 x) := by
  have hh : Tendsto (fun i => x-M*(y-w i)/m) atTop (𝓝 (x-M*(y-y)/m)) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hw)).div_const _)
  simp only [sub_self,mul_zero,zero_div,sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds ?_ hv
  intro i
  change x - M*(y-w i)/m ≤ v i
  rw [sub_le_comm,le_div_iff₀ hm]
  linarith [hb i]

theorem solution_dilation (a b : ℝ) (ha : 0 < a) (h : a < b) :
    ∃ c : ℝ, 1 < c ∧ c*a < b := by
  refine ⟨(a+b)/(2*a), ?_, ?_⟩
  · rw [one_lt_div (by positivity)]; linarith
  · field_simp; linarith

theorem solution_predicted_mass (p q v w B δ : ℝ)
    (_hgap : 0 < δ) (he : 0 < p-q)
    (h : (q*v+w) ≤ B-δ)
    (hg : B-δ/2 ≤ p*v+w) : δ/(2*(p-q)) ≤ v := by
  rw [div_le_iff₀ (by positivity)]
  linarith

end BioProblems.Proofs.StrictRewardCalibration
