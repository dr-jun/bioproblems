import BioProblems.Statements.RareTrialJointTail

namespace BioProblems.Proofs.RareTrialJointTail

/- PMC7789189 · Bayesian disease progression model, formulas a–c, Figs. 2–4 and Sample size computation · https://pmc.ncbi.nlm.nih.gov/articles/PMC7789189/ -/
open BioProblems.Statements.RareTrialJointTail

theorem solution_interior (x : ℝ) : 0 < visit x ∧ visit x < 1 := by
  unfold visit
  constructor
  · positivity
  · exact (div_lt_iff₀ (by positivity)).mpr (by linarith [Real.exp_pos (-x)])

theorem solution_beta (u v : ℝ) (hu : 0 < u) (hh : u < 1) (hv : 0 < v) :
    0 < u*v ∧ 0 < (1-u)*v ∧ u*v/(u*v+(1-u)*v)=u := by
  refine ⟨mul_pos hu hv,mul_pos (sub_pos.mpr hh) hv,?_⟩
  rw [show u*v+(1-u)*v=v by ring]
  field_simp

theorem solution_strict (q l : ℝ) (hq : 0 < q) (hl : 0 < l) :
    q < productTail q l := by
  unfold productTail
  nlinarith [mul_pos hq hl, mul_nonneg hq.le (sq_nonneg l)]

theorem solution_mixture_bound (l r : ℝ) (hl : 46/10 < l)
    (hr : 0 ≤ r) (hu : r < 4) :
    (1/2)*productTail (2/100) r+3/2048 < (16:ℝ)/100 ∧
    (16:ℝ)/100 < productTail (1/100) l := by
  unfold productTail
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr hu.le)]
  · nlinarith [sq_nonneg (l-46/10)]

theorem solution_mixture_event (a b c : ℝ)
    (ha : 1023/1024 ≤ a) (hb : 1023/1024 ≤ b) (hc : 1023/1024 ≤ c) :
    1/100 < (1/2)*a*b*c := by
  have h1 : 0 < a := by linarith
  have h2 : 0 < b := by linarith
  have h3 : 0 < c := by linarith
  calc
    _ < (1/2:ℝ)*(1023/1024)*(1023/1024)*(1023/1024) := by norm_num
    _ ≤ _ := by gcongr

theorem solution_level_counter :
    ¬ (∃ k : ℕ, 20*k=2^12) ∧ ¬ (∃ k : ℕ, 20*k=2^24) := by
  constructor <;> rintro ⟨k,hk⟩ <;> norm_num at hk <;> omega

theorem solution_exact_size (a b t : ℝ) (ha : a ≤ t) (hb : t ≤ a+b)
    (hp : 0 < b) :
    0 ≤ (t-a)/b ∧ (t-a)/b ≤ 1 ∧ a+((t-a)/b)*b=t := by
  refine ⟨div_nonneg (sub_nonneg.mpr ha) hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  rw [div_mul_cancel₀ _ hp.ne']
  ring

end BioProblems.Proofs.RareTrialJointTail
