import BioProblems.Statements.AntibodyComplexExposure
open BioProblems.Statements.AntibodyComplexExposure

namespace BioProblems.Proofs.AntibodyComplexExposure

/- PMC7576624, PK structural model, Supplemental Methods, equations for amounts and titer · https://pmc.ncbi.nlm.nih.gov/articles/PMC7576624/ -/
theorem solution_unique (D A K x y : ℝ) (hk : 0 < K)
    (hx : boundMass D A K x) (hy : boundMass D A K y) : x=y := by
  rcases hx with ⟨_,h₁,_,h₂⟩
  rcases hy with ⟨_,_,h₃,h₄⟩
  have h : (x-y)*(D-x+A-y+K)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by linarith))

theorem solution_monotone (D A B K x y : ℝ) (hk : 0 < K) (hab : A < B)
    (hx : boundMass D A K x) (hy : boundMass D B K y) (hd : 0 < D) : x<y := by
  rcases hx with ⟨_,h₁,h₂,h₃⟩
  rcases hy with ⟨_,h₄,h₅,h₆⟩
  have hs : x < D := lt_of_le_of_ne h₁ (by
    intro he
    rw [he,sub_self,zero_mul] at h₃
    exact (mul_pos hk hd).ne h₃)
  have he : (y-x)*(D-x+B-y+K)=(D-x)*(B-A) := by linarith
  have hh : 0 < (y-x)*(D-x+B-y+K) := he.symm ▸ mul_pos (sub_pos.mpr hs) (sub_pos.mpr hab)
  exact sub_pos.mp (pos_of_mul_pos_left hh (by linarith))

theorem solution_exposure (M b h E q : ℝ) (hb : 0 < b) (hh : b < h)
    (hq : 0 < q) (he : M=b*E+(h-b)*q) : E < M/b := by
  rw [lt_div_iff₀ hb]
  nlinarith

theorem solution_free (M b h E q : ℝ) (hb : 0 < b) (hh : 0 < h)
    (hq : 0 < q) (he : M=b*E+h*q) : E < M/b := by
  rw [lt_div_iff₀ hb]
  nlinarith

end BioProblems.Proofs.AntibodyComplexExposure
