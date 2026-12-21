import BioProblems.Statements.GompertzObserverMass
open BioProblems.Statements.GompertzObserverMass

namespace BioProblems.Proofs.GompertzObserverMass

/- PMC8687374 · Sections 2–4, Eqs. 2–11, 14–19, 24–26 and simulation · https://pmc.ncbi.nlm.nih.gov/articles/PMC8687374/ -/
theorem solution_log_generator {x : ℝ} (hx : 0 < x) (a b u s : ℝ) :
    (1/x)*((a-u)*x-b*x*Real.log x) + 1/2*(-1/x^2)*(s*x)^2 =
    a-u-b*Real.log x-s^2/2 := by
  field_simp
  ring

theorem solution_diffusion (s x y dy ddy : ℝ) :
    s^2/2*(x^2*ddy+4*x*dy+2*y) - s^2*x^2/2*ddy =
      s^2*y+2*s^2*x*dy := by ring

theorem solution_counter :
    (1:ℝ)/2*(1^2*0+4*1*0+2*1) ≠ 1*1^2/2*0 := by norm_num

theorem solution_ratio {v : ℝ} (hv : 0 < v) (s : ℝ) :
    (s^2*v/210)/(2/(15*v)) = mass s v := by
  unfold mass
  field_simp
  ring

theorem solution_degenerate {s c : ℝ} (hs : 0 < s) (hc : 0 < c) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ mass s v < c := by
  let v := min (1/2 : ℝ) (c/s^2)
  have hv : 0 < v := lt_min (by norm_num) (by positivity)
  have ha : v ≤ 1/2 := min_le_left _ _
  have hb : v*s^2 ≤ c := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨v,hv,by linarith,?_⟩
  unfold mass
  nlinarith [mul_le_mul_of_nonneg_left hb hv.le,mul_le_mul_of_nonneg_left ha hc.le]

theorem solution_grid {m : ℕ} (z : Fin m → ℝ) (h : 0 < ∑ j, z j) :
    ∑ j, z j / (∑ k, z k) = 1 := by rw [← Finset.sum_div,div_self h.ne']

theorem solution_variance {s b t : ℝ} (hs : 0 < s) (hb : 0 < b) (ht : 0 < t) :
    0 < s^2*(1-Real.exp (-2*b*t))/(2*b) := by
  have h : Real.exp (-2*b*t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos hb ht])
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr h)) (by positivity)

theorem solution_adjoint_variation (x y dy p dp : ℝ) :
    p*(y+x*dy) = (dp*x*y+p*y+p*x*dy)-x*y*dp := by ring

theorem solution_gradient_counter :
    let y : ℝ := 1/2*(1-1/2)
    let dy : ℝ := 1-2*(1/2)
    y+1/2*dy ≠ dy := by norm_num

end BioProblems.Proofs.GompertzObserverMass
