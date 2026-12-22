import BioProblems.Statements.TrialWindowProduct

namespace BioProblems.Proofs.TrialWindowProduct

/- PMC12572394 · §§2.1–2.2 rate definitions, Fig. 2a–b and Source Data · https://pmc.ncbi.nlm.nih.gov/articles/PMC12572394/ -/
open BioProblems.Statements.TrialWindowProduct

theorem solution_chain (n a b c : ℝ) (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) :
    rate a (n-a)*rate b (a-b)*rate c (b-c)=c/n := by
  simp only [rate,add_sub_cancel]
  field_simp

theorem solution_swap (s f t g : ℝ) (h : 0 < s+f) (k : 0 < t+g) :
    rate s f < rate t g ↔ s*g<t*f := by
  unfold rate
  rw [div_lt_div_iff₀ h k]
  constructor <;> intro hh <;> linarith

theorem solution_temporal (x y z a b c : ℝ) :
    a*b*c-x*y*z=(a-x)*y*z+a*(b-y)*z+a*b*(c-z) := by ring

theorem solution_linkage_counter :
    rate 1 1*rate 1 1*rate 1 1 ≠ rate 1 1 ∧
    rate 1 1*rate 1 1*rate 1 1 ≠ rate 0 2 := by
  norm_num [rate]

theorem solution_unresolved (s f u v : ℝ) (_hs : 0 ≤ s) (_hf : 0 ≤ f)
    (h : 0 < s+f) (hv : 0 ≤ v) (hu : v ≤ u) :
    s/(s+f+u) ≤ (s+v)/(s+f+u) ∧ (s+v)/(s+f+u) ≤ (s+u)/(s+f+u) := by
  constructor <;> apply div_le_div_of_nonneg_right <;> linarith

theorem solution_rounding (x y z a b c : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) :
    x*y*z ≤ a*b*c :=
  mul_le_mul (mul_le_mul ha hb hy (hx.trans ha)) hc hz (mul_nonneg (hx.trans ha) (hy.trans hb))

end BioProblems.Proofs.TrialWindowProduct
