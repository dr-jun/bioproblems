import BioProblems.Statements.WarburgFluxAccounting
open BioProblems.Statements.WarburgFluxAccounting

namespace BioProblems.Proofs.WarburgFluxAccounting

/- arXiv:2404.18613, Mathematical framework labels 20–33 and Fig 7 · https://arxiv.org/abs/2404.18613 -/
theorem solution_fluxes (h g l i b t n z v w u e : ℝ) (H : Balance h g l i b t n z v w u e) :
    w=3*t ∧ l=2*g-t ∧ z=5*t ∧ u=2*g+5*w-e ∧ n=t ∧
    (2*g < (5/2)*z+(3/2)*v ↔ g < 7*t) ∧ (w=0 ↔ t=0) := by
  obtain ⟨a,c,d,f,j,k,m,p,r⟩ := H
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | linarith | constructor <;> intro <;> linarith

theorem solution_pdh (s a d x y : ℝ) (hd : 0 < d)
    (hx : 0=s-a-d*x) (hy : 0=a-d*y) : x+y=s/d := by
  apply (eq_div_iff hd.ne').2
  nlinarith

end BioProblems.Proofs.WarburgFluxAccounting
