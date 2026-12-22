import BioProblems.Statements.BasalLineageCubic
open BioProblems.Statements.BasalLineageCubic

namespace BioProblems.Proofs.BasalLineageCubic

/- PMC9729105 · Fig. 3, Fig. 4h, Supplementary Fig. 9b, Cdkn1b cubic linear models · https://pmc.ncbi.nlm.nih.gov/articles/PMC9729105/ -/
theorem solution_four (a b c d : ℝ)
    (h0 : cubic a b c d 0=0) (h1 : cubic a b c d 1=0)
    (h2 : cubic a b c d 2=0) (h3 : cubic a b c d 3=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  simp only [cubic] at *
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩
theorem solution_genotype (x y t : ℝ) (ht : t ≠ 0) (h : x*t^3=y*t^3) : x=y :=
  mul_right_cancel₀ (pow_ne_zero 3 ht) h
theorem solution_compensation (u v w : ℝ) : (u+w)-(v+w)=u-v := by ring
theorem solution_overlap (a b j : ℝ) (ha : 0<a) (hb : 0<b)
    (h : j/a=15/100) (k : j/b=24/100) :
    0<j ∧ b/a=5/8 := by
  rw [div_eq_iff ha.ne'] at h
  rw [div_eq_iff hb.ne'] at k
  rw [div_eq_iff ha.ne']
  constructor <;> linarith

end BioProblems.Proofs.BasalLineageCubic
