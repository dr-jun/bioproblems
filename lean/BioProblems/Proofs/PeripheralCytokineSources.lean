import BioProblems.Statements.PeripheralCytokineSources
open BioProblems.Statements.PeripheralCytokineSources

namespace BioProblems.Proofs.PeripheralCytokineSources

/- PMC10681545 · ksyn=BL·kdeg, Supplementary Information, Model Equations, tumor/skin/central IL6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10681545/ -/
theorem solution_kernel (a b x y z : ℝ) :
    efflux a b (x+b*z) (y-a*z)=efflux a b x y := by unfold efflux; ring

theorem solution_known (a b x y u v : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a ≠ b)
    (e : efflux a b x y=efflux a b u v)
    (f : efflux a b (a*x) (b*y)=efflux a b (a*u) (b*v)) : x=u ∧ y=v := by
  unfold efflux at *
  have z : a*(a-b)*(x-u)=0 := by linear_combination f-b*e
  have j := sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left
    (mul_ne_zero ha.ne' (sub_ne_zero.mpr h)))
  subst u
  have w : b*(y-v)=0 := by linarith
  exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left hb.ne')⟩

theorem solution_balance (a b x y u v k c : ℝ) :
    (u-a*x)+(v-b*y)+(efflux a b x y-k*c)=u+v-k*c := by unfold efflux; ring

end BioProblems.Proofs.PeripheralCytokineSources
