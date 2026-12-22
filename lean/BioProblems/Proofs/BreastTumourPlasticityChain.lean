import BioProblems.Statements.BreastTumourPlasticityChain

noncomputable section
namespace BioProblems.Proofs.BreastTumourPlasticityChain
open BioProblems.Statements.BreastTumourPlasticityChain

theorem solution_discriminant (u v w z : ℝ) (hv : 0 < v) (hw : 0 < w) :
    0 < (modeSum u v w z)^2-4*modeProd u v w z := by
  unfold modeSum modeProd
  nlinarith [sq_nonneg (u+v-w-z), mul_pos hv hw]
theorem solution_balance (a b c k l : ℝ) (hb : 0 < b) (hc : 0 < c) :
    a*k=b*(a*k/b) ∧ b*l=c*(b*l/c) := by
  constructor <;> field_simp
theorem solution_energy (a b k l x y z : ℝ) :
    a*k*x*(x-y)+y*(a*k*(y-x)+b*l*(y-z))+b*l*z*(z-y) =
    a*k*(x-y)^2+b*l*(y-z)^2 := by ring
theorem solution_association (x a b c d : ℝ) :
    x*a*b+(1-x)*c*d-(x*a+(1-x)*c)*(x*b+(1-x)*d)=x*(1-x)*(a-c)*(b-d) := by ring

end BioProblems.Proofs.BreastTumourPlasticityChain
