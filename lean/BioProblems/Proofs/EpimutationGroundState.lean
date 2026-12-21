import BioProblems.Statements.EpimutationGroundState
open BioProblems.Statements.EpimutationGroundState

namespace BioProblems.Proofs.EpimutationGroundState

/- Eqs. (1)–(18), Theorems 1–2 and Appendix 1 (19)–(25)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4994266.1/PMC4994266.1.xml -/

theorem solution_center (x g e c : ℝ) (he : 0 < e) (hc : 0 ≤ c) :
    g-e*x^2-c*(x-1)^2 = adjusted g e c-(e+c)*(x-c/(e+c))^2 := by
  unfold adjusted
  field_simp
  ring

theorem solution_comparison (a b e g : ℝ) (he : 0 < e) (ha : 0 ≤ a) (h : a < b) :
    adjusted g e b < adjusted g e a ∧ a/(e+a) < b/(e+b) := by
  have hb := ha.trans h.le
  have hm := mul_pos he (sub_pos.mpr h)
  have hv : a/(e+a) < b/(e+b) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  unfold adjusted
  rw [mul_div_assoc,mul_div_assoc]
  exact ⟨sub_lt_sub_left (mul_lt_mul_of_pos_left hv he) g,hv⟩

theorem solution_periodic_cost (g e b c q k z : ℝ) (he : 0 < e)
    (hc : 0 ≤ c) (hz : 0 ≤ z)
    (hk : k = g-e*q^2-c*(q-1)^2-b+z) (hq : q=c/(e+c)) :
    adjusted g e c-b ≤ k := by
  rw [solution_center q g e c he hc, ← hq] at hk
  nlinarith

end BioProblems.Proofs.EpimutationGroundState
