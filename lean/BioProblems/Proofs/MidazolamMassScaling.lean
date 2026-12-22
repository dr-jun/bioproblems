import BioProblems.Statements.MidazolamMassScaling

namespace BioProblems.Proofs.MidazolamMassScaling

/- PMC12075740 · §2.2, Table 2, supplemental equations S1–S2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC12075740/ -/
open BioProblems.Statements.MidazolamMassScaling

theorem solution_normalized (c u r : ℝ) (hu : 0 < u) :
    cl c u r / mass u = c*r/(70*u) := by
  unfold cl mass
  field_simp

theorem solution_exposure (c u r d : ℝ) (hc : 0 < c) (hu : 0 < u) (hr : 0 < r) :
    (d*mass u)/cl c u r = 70*d*u/(c*r) := by
  unfold cl mass
  field_simp

theorem solution_order (c u v r : ℝ) (hc : 0 < c) (hu : 0 < u)
    (hv : u < v) (hr : 0 < r) :
    cl c u r < cl c v r ∧ cl c v r / mass v < cl c u r / mass u := by
  rw [solution_normalized _ _ _ (hu.trans hv), solution_normalized _ _ _ hu]
  exact ⟨mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hv hu.le (by decide : 3 ≠ 0)) hc) hr,
    div_lt_div_of_pos_left (mul_pos hc hr) (by positivity) (by linarith)⟩

theorem solution_alias (c u r : ℝ) :
    cl c (2*u) (r/8)=cl c u r := by unfold cl; ring

theorem solution_integrated (dose tot inter area other : ℝ) (hc : 0 < tot)
    (h₁ : -dose= -(tot+inter)*area+inter*other)
    (h₂ : 0=inter*area-inter*other) : area=dose/tot := by
  rw [eq_div_iff hc.ne']
  linarith

end BioProblems.Proofs.MidazolamMassScaling
