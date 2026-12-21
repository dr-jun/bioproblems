import BioProblems.Statements.ReprogramOrderLaw
open BioProblems.Statements.ReprogramOrderLaw

namespace BioProblems.Proofs.ReprogramOrderLaw

/- PMC3990627, Figures 4–5 and Methods dNormal and AICc · https://doi.org/10.1371/journal.pone.0095304 -/
theorem solution_penalty (n k m : ℝ) (hm : 0 < m) (hn : k+m+1 < n) :
    penalty n (k+m)-penalty n k = 2*n*(n-1)*m/((n-k-1)*(n-(k+m)-1)) := by
  have ha : 0<n-k-1 := by linarith
  have hb : 0<n-(k+m)-1 := by linarith
  unfold penalty
  field_simp
  ring
theorem solution_joint (a b z : ℝ) :
    (z+(a-z)=a) ∧ (z+(b-z)=b) ∧ (z+(a-z)+(b-z)+(1-a-b+z)=1) := by
  constructor
  · ring
  · constructor <;> ring
theorem solution_frechet (a b z : ℝ) :
    (0≤z ∧ 0≤a-z ∧ 0≤b-z ∧ 0≤1-a-b+z) ↔
      max 0 (a+b-1) ≤ z ∧ z ≤ min a b := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨h,i,j,k⟩
    exact ⟨⟨h,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h,i⟩,j,k⟩
    exact ⟨h,by linarith,by linarith,by linarith⟩

end BioProblems.Proofs.ReprogramOrderLaw
