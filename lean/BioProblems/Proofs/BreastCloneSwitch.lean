import BioProblems.Statements.BreastCloneSwitch

noncomputable section
namespace BioProblems.Proofs.BreastCloneSwitch
open BioProblems.Statements.BreastCloneSwitch

theorem solution_equilibrium (z u x : ℝ) :
    nextFrac z u x - z = (1-u)*(x-z) := by unfold nextFrac; ring

theorem solution_unique (z u x : ℝ) (hu : u≠0) :
    nextFrac z u x=x ↔ x=z := by
  have h := solution_equilibrium z u x
  constructor
  · intro e
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show u*(x-z)=0 by linarith)).resolve_left hu
  · intro e; linarith [show u*(x-z)=0 by rw [e]; ring]

theorem solution_iterate (z u x : ℝ) (n : ℕ) :
    (nextFrac z u)^[n] x - z = (1-u)^n*(x-z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',solution_equilibrium,ih,pow_succ]; ring

theorem solution_limit (z u x : ℝ) (h : 0<u) (hu : u<2) :
    Filter.Tendsto (fun n : ℕ => (nextFrac z u)^[n] x) Filter.atTop (nhds z) := by
  have hp : |1-u|<1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hl := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hp).mul_const (x-z)).add_const z
  simpa [← solution_iterate] using hl

theorem solution_count (z u : ℝ) (hu : 0≤u) :
    switched z u ≤ u/2 := by
  unfold switched
  nlinarith [mul_nonneg hu (sq_nonneg (2*z-1))]

theorem solution_not_twenty :
    switched (1/2) (1/5) ≠ 1/5 ∧ switched (1/2) (1/5)=1/10 ∧
      switched (1/2) (2/5)=1/5 := by norm_num [switched]

theorem solution_repair (v z : ℝ) (hz : 0<z) (h : z<1) :
    switched z (v/(2*z*(1-z)))=v := by
  have h1 : 0<1-z := by linarith
  unfold switched
  field_simp; ring

theorem solution_repair_feasible (v z : ℝ) (hz : 0<z) (h : z<1) :
    (v/(2*z)≤1 ∧ v/(2*(1-z))≤1) ↔ v≤2*min z (1-z) := by
  have h1 : 0<1-z := by linarith
  rw [div_le_one (by positivity),div_le_one (by positivity)]
  rcases le_total z (1-z) with e|e
  · rw [min_eq_left e]; constructor <;> intro he <;> (first | linarith | (constructor <;> linarith))
  · rw [min_eq_right e]; constructor <;> intro he <;> (first | linarith | (constructor <;> linarith))

end BioProblems.Proofs.BreastCloneSwitch
