import BioProblems.Statements.MelanomaMixtureReadout
open BioProblems.Statements.MelanomaMixtureReadout

namespace BioProblems.Proofs.MelanomaMixtureReadout

/- PMC6838387 · Mathematical model for personalized adaptive xenograft treatment, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6838387/ -/
theorem solution_inverse (s r u v a b : ℝ) (h : u ≠ v) :
    (rate s r u v a b-v*(s+r))/(u-v)=s := by
  unfold rate
  apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
  ring

theorem solution_hidden (s r u a b z : ℝ) :
    rate (s+z) (r-z) u u a b=rate s r u u a b := by unfold rate; ring

theorem solution_transition (s r p q a b c d : ℝ)
    (h : s*q-p*r ≠ 0) (e : a*s-b*r=c*s-d*r) (f : a*p-b*q=c*p-d*q) :
    a=c ∧ b=d := by
  have g : (a-c)*(s*q-p*r)=0 := by linear_combination q*e-r*f
  have j : (b-d)*(s*q-p*r)=0 := by linear_combination p*e-s*f
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right h),
    sub_eq_zero.mp ((mul_eq_zero.mp j).resolve_right h)⟩

theorem solution_frequency (s r u v a b : ℝ) :
    (u*s-a*s+b*r)*(s+r)-s*rate s r u v a b =
    (u-v)*s*r+(b*r-a*s)*(s+r) := by unfold rate; ring

end BioProblems.Proofs.MelanomaMixtureReadout
