import BioProblems.Statements.EmbryoClockGeometry
open BioProblems.Statements.EmbryoClockGeometry

namespace BioProblems.Proofs.EmbryoClockGeometry

/- PMC7470844, main Eq. (1), Appendix 1 Eqs. (4)–(6) and Table 3, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7470844/ -/
theorem solution_determinant (d t i : ℝ) : linearDet d t i=2*d^2-t^2-i^2 := by
  unfold linearDet
  ring

theorem solution_trace (g t : ℝ) (hg : 0<g) :
    0 < (g^3+t)+(g^3-t) := by linarith [pow_pos hg 3]

theorem solution_counter :
    linearDet (1/8) (1/8) (1/4)<0 ∧
    (1:ℝ)*(-(-1))+(-1)*(-1)>0 := by rw [nonvacuous]; norm_num

theorem solution_repair (y z : ℝ) : y*(-y)+z*(-z)= -(y^2+z^2) := by ring

theorem solution_cross (g : ℝ) (hg : g^2+g=1) (h : 1/2<g) (hu : g<1) :
    g^3=g*(1-g) ∧ 0<(g^3)^2-((1-g)^3)^2 ∧ 0<3*g^2+2*g-1 := by
  have he : (1-g)^3 < g^3 := by
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · nlinarith [congrArg (fun x : ℝ => x*g) hg]
  · exact sub_pos.mpr (pow_lt_pow_left₀ he (pow_nonneg (by linarith) 3) (by norm_num))
  · nlinarith [sq_nonneg g]

theorem solution_radial (y z r : ℝ) :
    y*(y*(1-r)-z)+z*(z*(1-r)+y)=(y^2+z^2)*(1-r) ∧
    y*(z*(1-r)+y)-z*(y*(1-r)-z)=y^2+z^2 := by constructor <;> ring

end BioProblems.Proofs.EmbryoClockGeometry
