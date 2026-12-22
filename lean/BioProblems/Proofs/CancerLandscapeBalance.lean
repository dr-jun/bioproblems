import BioProblems.Statements.CancerLandscapeBalance
open BioProblems.Statements.CancerLandscapeBalance

namespace BioProblems.Proofs.CancerLandscapeBalance

/- PMC7061528 · Master equation (1)–(6) and kinetic paths · https://pmc.ncbi.nlm.nih.gov/articles/PMC7061528/ -/
variable {ι : Type*} [Fintype ι]
theorem solution_conservation (M : ι → ι → ℝ) (p : ι → ℝ)
    (h : ∀ j, ∑ i, M i j=0) : ∑ i, rhs M p i = 0 := by
  unfold rhs
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul,h]
theorem solution_necessary [DecidableEq ι] (M : ι → ι → ℝ)
    (h : ∀ p, ∑ i, rhs M p i=0) (j : ι) : ∑ i, M i j=0 := by
  simpa [rhs] using h (fun i => if i=j then 1 else 0)
theorem solution_decompose (M N : ι → ι → ℝ) (p : ι → ℝ) (i : ι) :
    rhs (fun a b => M a b+N a b) p i=rhs M p i+rhs N p i := by
  simp [rhs,add_mul,Finset.sum_add_distrib]
theorem solution_index_error :
    ((-2:ℝ)*1+2*0)+(1*1-1*0) ≠ 0 ∧
    ((-2:ℝ)*1+1*0)+(2*1-1*0)=0 := by norm_num
theorem solution_stationary (a b x y : ℝ) (h : 0 < a+b) (hxy : x+y=1) :
    current a b x y=0 ↔ x=b/(a+b) ∧ y=a/(a+b) := by
  unfold current
  rw [eq_div_iff h.ne',eq_div_iff h.ne']
  constructor
  · intro hf
    constructor
    · linear_combination hf+b*hxy
    · linear_combination -hf+a*hxy
  · rintro ⟨hx,_⟩
    linear_combination hx-b*hxy
theorem solution_group (n : ℝ) :
    n*(n-1)*(n-2)*(n-3)/6=4*(n*(n-1)*(n-2)*(n-3)/24) := by ring
theorem solution_four : 4*3*2*(1:ℝ)/6 ≠ 1 ∧ 4*3*2*(1:ℝ)/24=1 := by norm_num

end BioProblems.Proofs.CancerLandscapeBalance
