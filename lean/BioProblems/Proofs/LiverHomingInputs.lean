import BioProblems.Statements.LiverHomingInputs
open BioProblems.Statements.LiverHomingInputs

namespace BioProblems.Proofs.LiverHomingInputs

/- PMC6286806 · Eqs. (1)–(4), Table 1, Modelling results · https://pmc.ncbi.nlm.nih.gov/articles/PMC6286806/ -/
theorem solution_barrier (a b K g B S : ℝ) (hk : 0 < K) :
    uptake a b K g B S K ≤ 0 ↔ a*B ≤ g*K := by
  simp [uptake, div_self hk.ne']

theorem solution_equilibrium (a b K g B S x : ℝ)
    (h : 0 < g+b*S/K) :
    uptake a b K g B S x = 0 ↔ x=(a*B+b*S)/(g+b*S/K) := by
  rw [eq_div_iff h.ne']
  unfold uptake
  constructor <;> intro h1 <;> linear_combination -h1

theorem solution_contraction (a b K g B S x y : ℝ) :
    uptake a b K g B S x - uptake a b K g B S y = -(g+b*S/K)*(x-y) := by
  unfold uptake
  ring

theorem solution_factor (a b K g B S M I : ℝ → ℝ) (t : ℝ)
    (hm : HasDerivAt M (uptake (a t) (b t) (K t) (g t) (B t) (S t) (M t)) t)
    (hi : HasDerivAt I (g t+b t*S t/K t) t) :
    HasDerivAt (fun u => Real.exp (I u)*M u)
      (Real.exp (I t)*(a t*B t+b t*S t)) t := by
  convert hi.exp.mul hm using 1 <;> first | rfl | (unfold uptake; ring)

theorem solution_alias (a b K g B S x : ℝ) :
    uptake a b (2*K) (g+b*S/(2*K)) B S x = uptake a b K g B S x := by
  unfold uptake
  ring

theorem solution_signal_rank (b c d e s t : ℝ) (hne : s ≠ t)
    (h : c+b*s=e+d*s) (j : c+b*t=e+d*t) : b=d ∧ c=e := by
  have he : b=d := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (b-d)*(s-t)=0 by linear_combination h-j)).resolve_right
    exact sub_ne_zero.mpr hne
  subst d
  exact ⟨rfl,by linarith⟩

end BioProblems.Proofs.LiverHomingInputs
