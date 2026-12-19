import BioProblems.Statements.CheckpointRelaxation

open BioProblems.Statements.CheckpointRelaxation

/- Eqs. (1)–(7) and paragraph following (7), objective, bounds, days 7–50 and virtual cohort
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12571031.1/PMC12571031.1.xml -/
namespace BioProblems.Proofs.CheckpointRelaxation
noncomputable section

theorem solution_inverse (a u : ℝ) (h : 0<a) (hu : u≤1) : invGate a (gate a u)=u := by
  have hp : 0<1+a*(1-u) := by nlinarith
  unfold invGate gate
  field_simp
  ring
theorem solution_relaxation :
    let u := invGate 4 ((gate 4 (1/2)+gate 4 (4/5))/2)
    u=11/16 ∧ ((1/2:ℝ)+4/5)/2 < u ∧ ((1/2:ℝ)^2+(4/5)^2)/2 < u^2 := by
  norm_num [gate,invGate]
theorem solution_curvature (a u : ℝ) (ha : 0<a) (hu : u<1) :
    0 ≤ 6-4*(1+a)*gate a u ↔ 3*a*u ≤ 1+a := by
  have hp : 0<1+a*(1-u) := by nlinarith
  unfold gate
  field_simp
  constructor <;> intro h <;> nlinarith
theorem solution_terminal (r k i e t : ℝ) (hk : 0<k) 
    (h : r*(43-i/k)-e*t ≤ 0) : r*(43*k-i) ≤ e*k*t := by
  have f := mul_nonpos_of_nonpos_of_nonneg h hk.le
  field_simp at f
  nlinarith
theorem solution_required (r k i e t U : ℝ) (h : r*(43*k-i) ≤ e*k*t)
    (h₁ : e*k*t ≤ e*k*U) (hr : 0<r) : 43*k-e*k*U/r ≤ i := by
  rw [sub_le_comm,le_div_iff₀ hr]
  nlinarith

end
end BioProblems.Proofs.CheckpointRelaxation
