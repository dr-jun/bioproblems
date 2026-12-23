import BioProblems.Statements.LineageGaussianSwitch
open BioProblems.Statements.LineageGaussianSwitch

namespace BioProblems.Proofs.LineageGaussianSwitch

/- PMC13186565 · Figure 1A–C, Equations 1–3, Appendix 1 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13186565/ -/
open Filter MeasureTheory
open scoped Topology

theorem solution_slope (x : ℝ) :
    HasDerivAt response (kernel x / Real.sqrt Real.pi) x := by
  have h : Continuous kernel := by unfold kernel; fun_prop
  have h' := intervalIntegral.integral_hasDerivAt_right
    (h.intervalIntegrable 0 x) h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  exact (h'.div_const (Real.sqrt Real.pi)).const_add (1/2)

theorem solution_strict : StrictMono response := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(solution_slope x).deriv]
  unfold kernel
  positivity

theorem solution_symmetry (u : ℝ) : response (-u) = 1-response u := by
  have h : (∫ x in (0:ℝ)..u, kernel (-x)) = ∫ x in -u..0, kernel x := by
    rw [intervalIntegral.integral_comp_neg,neg_zero]
  simp only [kernel, neg_sq] at h
  unfold response kernel
  rw [intervalIntegral.integral_symm (-u) (0:ℝ),← h]
  ring

theorem solution_tail : Tendsto response atTop (𝓝 1) := by
  have hi : Integrable kernel := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  have hm : (∫ x in Set.Ioi (0:ℝ), kernel x) = Real.sqrt Real.pi / 2 := by
    simpa only [kernel,div_one] using integral_gaussian_Ioi 1
  rw [hm] at h
  have h' := (h.div_const (Real.sqrt Real.pi)).const_add (1/2)
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  rw [show (1:ℝ)/2 + Real.sqrt Real.pi / 2 / Real.sqrt Real.pi = 1 by
    field_simp
    ring] at h'
  exact h'

theorem solution_prob (u : ℝ) : 0 < response u ∧ response u < 1 := by
  have h (x : ℝ) : response x < 1 := by
    apply lt_of_lt_of_le (solution_strict (show x < x+1 by linarith))
    exact ge_of_tendsto solution_tail (eventually_atTop.2 ⟨x+1,fun _ he => solution_strict.monotone he⟩)
  have m := h (-u)
  rw [solution_symmetry] at m
  exact ⟨by linarith,h u⟩

theorem solution_cutoff (a b r s t : ℝ) (hs : 0 < s) :
    (1/2 < stalk a b r s t ↔ r < a-b*t) ∧
    (stalk a b r s t = 1/2 ↔ r = a-b*t) := by
  have hz : response 0 = 1/2 := by simp [response]
  have hp : 0 < s * Real.sqrt 2 := by positivity
  unfold stalk
  rw [← hz,solution_strict.lt_iff_lt, solution_strict.injective.eq_iff,
    lt_div_iff₀ hp,div_eq_iff hp.ne']
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_time (a b r s t u : ℝ) (hs : 0 < s) (ht : t < u) :
    (stalk a b r s u < stalk a b r s t ↔ 0 < b) ∧
    (stalk a b r s u = stalk a b r s t ↔ b = 0) := by
  have hp : 0 < s * Real.sqrt 2 := by positivity
  unfold stalk
  rw [solution_strict.lt_iff_lt,solution_strict.injective.eq_iff,
    div_lt_div_iff_of_pos_right hp,div_left_inj' hp.ne']
  constructor
  · constructor <;> intro h <;> nlinarith
  · constructor
    · intro h
      rcases lt_trichotomy b 0 with hl|hl|hl <;> nlinarith
    · intro h
      simp [h]

theorem solution_noise (x s d : ℝ) (hs : 0 < s) (hd : s < d) :
    (response (x/d) < response (x/s) ↔ 0 < x) ∧
    (response (x/s) < response (x/d) ↔ x < 0) := by
  rw [solution_strict.lt_iff_lt,solution_strict.lt_iff_lt,
    div_lt_div_iff₀ (hs.trans hd) hs,div_lt_div_iff₀ hs (hs.trans hd)]
  constructor <;> constructor <;> intro h <;> nlinarith

theorem solution_identification (a b r s c d q v : ℝ) (hs : 0 < s) (hv : 0 < v) :
    (∀ t : ℝ, stalk a b r s t = stalk c d q v t) ↔
    (a-r)*v=(c-q)*s ∧ b*v=d*s := by
  have h (t : ℝ) : stalk a b r s t = stalk c d q v t ↔
      (a-b*t-r)*v=(c-d*t-q)*s := by
    unfold stalk
    rw [solution_strict.injective.eq_iff,div_eq_div_iff (by positivity) (by positivity),
      ← mul_assoc,← mul_assoc]
    exact mul_left_inj' (by positivity : Real.sqrt 2 ≠ 0)
  simp_rw [h]
  constructor
  · intro he
    constructor <;> linarith [he 0,he 1]
  · rintro ⟨hc,hb⟩ t
    linarith [congrArg (fun z => z*t) hb]

theorem solution_deterministic (a b r t : ℝ) (hb : 0 < b) :
    (r < a-b*t ↔ t < (a-r)/b) ∧ (a-b*t < r ↔ (a-r)/b < t) := by
  rw [lt_div_iff₀ hb,div_lt_iff₀ hb]
  constructor <;> constructor <;> intro h <;> linarith

theorem solution_positive_limit (z : ℝ) (hz : 0 < z) :
    Tendsto (fun s : ℝ => response (z/s)) (𝓝[>] 0) (𝓝 1) :=
  by
    simp only [div_eq_mul_inv]
    exact solution_tail.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hz)

theorem solution_negative_limit (z : ℝ) (hz : z < 0) :
    Tendsto (fun s : ℝ => response (z/s)) (𝓝[>] 0) (𝓝 0) := by
  have h := (solution_positive_limit (-z) (by linarith)).const_sub 1
  simpa only [neg_div,solution_symmetry,sub_sub_cancel,sub_self] using h

theorem solution_tie (a b r t s : ℝ) (h : a-b*t=r) :
    stalk a b r s t = 1/2 ∧ ¬ r < a-b*t := by
  simp [stalk,h,response]

theorem solution_flat (a r s t : ℝ) :
    Tendsto (fun b : ℝ => stalk a b r s t) (𝓝 0)
      (𝓝 (response ((a-r)/(s*Real.sqrt 2)))) := by
  have h : Continuous (fun b : ℝ => (a-b*t-r)/(s*Real.sqrt 2)) := by fun_prop
  have g : Continuous response := continuous_iff_continuousAt.mpr
    fun x => (solution_slope x).continuousAt
  simpa only [Function.comp_def,stalk,zero_mul,sub_zero] using (g.comp h).tendsto 0

theorem solution_exp_print (d w : ℝ) :
    (1-Real.exp d * Real.sqrt (Real.exp (-2*d)))*w/2 = 0 := by
  rw [show Real.exp (-2*d) = (Real.exp (-d))^2 by
    rw [sq,← Real.exp_add];congr 1;ring,
    Real.sqrt_sq (Real.exp_pos _).le,← Real.exp_add]
  simp

theorem solution_exp_correct (a c r s d : ℝ) (hs : 0 < s) :
    0 < response ((c-a*Real.exp (-d)-r)/(s*Real.sqrt 2)) ∧
    (1/2 < response ((c-a*Real.exp (-d)-r)/(s*Real.sqrt 2)) ↔
    r < c-a*Real.exp (-d)) :=
  ⟨(solution_prob _).1,(solution_cutoff c a r s (Real.exp (-d)) hs).1⟩

theorem solution_gamma_normalizer (k : ℝ) (hk : 0 < k) :
    (∫ x in Set.Ioi (0:ℝ), Real.exp (-x) * x ^ (k-1)) / Real.Gamma k = 1 := by
  rw [← Real.Gamma_eq_integral hk,div_self (Real.Gamma_pos_of_pos hk).ne']

theorem solution_gamma_print :
    (∫ x in Set.Ioi (0:ℝ), Real.exp (-x)) / Real.Gamma 3 ≠ 1 ∧
    (∫ x in Set.Ioi (0:ℝ), Real.exp (-x)) ≠ ∫ x in Set.Ioi (1:ℝ), Real.exp (-x) := by
  have g : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = 2+1 by norm_num,Real.Gamma_add_one (by norm_num),Real.Gamma_two,mul_one]
  rw [g,integral_exp_neg_Ioi,integral_exp_neg_Ioi]
  constructor
  · norm_num
  · rw [Ne,Real.exp_injective.eq_iff]
    norm_num

theorem solution_gamma_support (a b t r x θ : ℝ) (hx : 0 < x) (ht : 0 < θ) :
    r < a-b*t+θ*x ↔ max 0 ((r-a+b*t)/θ) < x := by
  rw [max_lt_iff,and_iff_right hx,div_lt_iff₀ ht]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.LineageGaussianSwitch
