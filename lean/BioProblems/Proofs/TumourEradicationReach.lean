import BioProblems.Statements.TumourEradicationReach

open BioProblems.Statements.TumourEradicationReach

/- Sections 3.1–3.3, ARX (15), Simeoni (18) and SDC (19)–(20)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11852421.1/PMC11852421.1.xml -/
namespace BioProblems.Proofs.TumourEradicationReach
noncomputable section

theorem solution_finite (v H : ℝ) (hv : 0 < v) : 0 < viable v H :=
  mul_pos hv (Real.exp_pos H)

theorem solution_burden (v H d : ℝ) (hv : 0 < v) (hd : 0 ≤ d) :
    0 < viable v H + d := add_pos_of_pos_of_nonneg (solution_finite v H hv) hd

theorem solution_zero (H : ℝ) : viable 0 H=0 := by simp [viable]

theorem solution_sign :
    firstLag (-2.9653) 6.7573 1 0 ≠ firstLag 2.9653 6.7573 1 0 := by norm_num [firstLag]

theorem solution_transfer (a b c x y z : ℝ) :
    -a*x+(-b*y+(-c*z))= -(a*x+b*y+c*z) := by ring

theorem solution_sdc (a b z w q : ℝ) :
    (1-a)*q*z+a*q*w-q*z=a*q*(w-z) ∧ (1-b)*q*z+b*q*z=q*z := by
  constructor <;> ring

theorem solution_sdc_witness :
    (1-(1:ℝ))*1*1+1*1*0≠1*1 ∧ (1-(1:ℝ))*1*1+1*1*1=1*1 := by norm_num

theorem solution_total (g q a b c k : ℝ) :
    (g-q)+(q-k*a)+k*(a-b)+k*(b-c)=g-k*c := by ring

end
end BioProblems.Proofs.TumourEradicationReach
