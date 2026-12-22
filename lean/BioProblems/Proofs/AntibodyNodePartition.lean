import BioProblems.Statements.AntibodyNodePartition
open BioProblems.Statements.AntibodyNodePartition

namespace BioProblems.Proofs.AntibodyNodePartition

/- PMC9036243, Appendix A Eqs. (A1)–(A15) and SUV · https://pmc.ncbi.nlm.nih.gov/articles/PMC9036243/ -/
theorem solution_root (c r k d : ℝ) (h : d^2=(c-r-k)^2+4*c*k) :
    balance c r k ((c-r-k+d)/2)=0 := by unfold balance; linarith

theorem solution_mass (c r k f : ℝ) (h : balance c r k f=0) :
    (c-f)*(k+f)=r*f := by unfold balance at h; linarith

theorem solution_bound (c r k f : ℝ) (hr : 0≤r) (hk : 0<k) (hf : 0≤f)
    (h : balance c r k f=0) : f≤c := by
  have hp := solution_mass c r k f h
  by_contra! he
  have hn := mul_neg_of_neg_of_pos (sub_neg.mpr he) (add_pos_of_pos_of_nonneg hk hf)
  linarith [mul_nonneg hr hf]

theorem solution_unique (c r k f g : ℝ) (hr : 0≤r) (hk : 0<k) (hf : 0≤f)
    (hg : 0≤g) (h : balance c r k f=0) (j : balance c r k g=0) : f=g := by
  have he : (f-g)*((k+f)*(k+g)+r*k)=0 := by
    unfold balance at h j
    linear_combination (k+g)*h-(k+f)*j
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (ne_of_gt (by positivity)))

theorem solution_flux (a b c d e g x : ℝ) :
    (a-b-c+d)+(b-e-g)+(e-d-x)=a-c-g-x := by ring

end BioProblems.Proofs.AntibodyNodePartition
