import BioProblems.Statements.DelayedChemoConstraint

/- 10.1155/2014/982978 • §§4–6 Eqs (15)–(16), Thms 5–6, Eqs (24)–(32)
   Finite horizon, continuous nonnegative histories, bounded infusion, normal population ≥3/4. Existence for feasible L∞ problem, validity of claimed necessary optimality system including active constraint. Distinguish piecewise controls. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Proofs.DelayedChemoConstraint
open BioProblems.Statements.DelayedChemoConstraint
noncomputable section

/-- End-of-horizon feasibility forces the exposure integral Q to vanish.
L bounds the sup norm of the two logarithmic differences. -/
theorem solution_exposure {Q L δ : ℝ}
    (hq : 0 ≤ Q) (hl : 0 ≤ L) (h : L ≤ 2*L/100+4*Q)
    (hend : δ ≤ 2*L/100-Q) (hfloor : 0 ≤ δ) : Q = 0 ∧ L = 0 := by
  constructor <;> linarith

theorem solution_backwards {E T : ℝ} (he : 0 ≤ E) (hes : E ≤ 1/100) (ht : 9/10 ≤ T) :
    0 < 2*E+3*T ∧ 0 < 3*T-2*E := by constructor <;> linarith

theorem solution_endpoint {Q L δ p : ℝ}
    (hq : 0 ≤ Q) (hl : 0 ≤ L) (h : L ≤ 2*L/100+4*Q)
    (hend : δ ≤ 2*L/100-Q) (hfloor : 0 ≤ δ)
    (hpos : 0 < p)
    (hctrl : Q = 0 → min 1 p ≤ 0) : False := by
  have hf := hctrl (solution_exposure hq hl h hend hfloor).1
  exact (lt_min (by norm_num : (0:ℝ) < 1) hpos).not_ge hf

theorem solution_negative_input : min (1:ℝ) (-1/1) < 0 ∧
    payoff (-1) 1 0 < payoff (-1) 1 (-1) := by norm_num [payoff]

theorem solution_projection (p b m v : ℝ) (hb : 0 < b) (hm : 0 ≤ m)
    (hv : 0 ≤ v) (hu : v ≤ m) :
    0 ≤ clip p b m ∧ clip p b m ≤ m ∧
    payoff p b v + b/2*(v-clip p b m)^2 ≤ payoff p b (clip p b m) := by
  refine ⟨le_max_left _ _,max_le hm (min_le_left _ _),?_⟩
  have aux : (p-b*clip p b m)*(v-clip p b m) ≤ 0 := by
    unfold clip
    rcases le_total (p/b) 0 with h|h
    · rw [min_eq_right (h.trans hm),max_eq_left h]
      simpa using mul_nonpos_of_nonpos_of_nonneg (show p ≤ 0 by simpa using (div_le_iff₀ hb).mp h) hv
    rcases le_total m (p/b) with g|g
    · rw [min_eq_left g,max_eq_right hm]
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(le_div_iff₀ hb).mp g]) (by linarith)
    rw [min_eq_right g,max_eq_right h,mul_div_cancel₀ _ hb.ne']
    simp
  unfold payoff
  linarith

theorem solution_adj_sign (a e t n l₁ l₂ l₃ l₄ : ℝ) :
    -(l₁*(-2*a*e)+l₂*(-3*a*t)+l₃*(-a*n)-l₄) =
    2*l₁*a*e+3*l₂*a*t+l₃*a*n+l₄ := by ring

theorem solution_existence {V : Type*} [TopologicalSpace V] (K : Set V)
    (hk : IsCompact K) (hne : K.Nonempty) (J : V → ℝ)
    (hu : UpperSemicontinuousOn J K) :
    ∃ v ∈ K, ∀ w ∈ K, J w ≤ J v := by
  obtain ⟨v,hv,ho⟩ := hu.exists_isMaxOn hne hk
  exact ⟨v,hv,fun _ hw => ho hw⟩

/-- With positive immunotherapy gain, X and Y denote differences in
log tumour and negative log normal cells. G is the effector deficit. -/
theorem solution_log_system (X Y a b G q : ℝ) :
    (-a*X+b*Y+G-3*q) + (a*X-b*Y+q) = G-2*q ∧
    a*X-b*Y+q = -(a+b)*Y+a*(X+Y)+q := by
  constructor <;> ring

theorem solution_combined_floor {Q R Y : ℝ} (hq : 0 ≤ Q) (hr : 0 ≤ R)
    (h : (1-2/100)*Q-2/100*Q+R ≤ Y) (hf : Y ≤ 0) :
    Q = 0 ∧ R = 0 := by constructor <;> linarith

theorem solution_combined_contradiction {p : ℝ} (hp : p < 1) :
    min (1:ℝ) p ≠ 1 ∧ clip p 1 1 ≠ 1 := by
  have h : min (1:ℝ) p < 1 := lt_of_le_of_lt (min_le_right _ _) hp
  constructor
  · exact h.ne
  · unfold clip
    rw [div_one]
    exact (max_lt (by norm_num : (0:ℝ) < 1) h).ne

theorem solution_tumour_coefficient (n μ E T : ℝ) :
    -n*E*T-(-μ*E*T) = (μ-n)*E*T ∧
    -(1:ℝ)*1*1 ≠ -(2:ℝ)*1*1 := by
  constructor
  · ring
  · norm_num

end
end BioProblems.Proofs.DelayedChemoConstraint
