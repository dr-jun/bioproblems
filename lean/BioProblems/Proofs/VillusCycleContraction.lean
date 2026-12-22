import BioProblems.Statements.VillusCycleContraction
open BioProblems.Statements.VillusCycleContraction

namespace BioProblems.Proofs.VillusCycleContraction

/- PMC11468757, eq. (1), Fig. 2B, Table 2, In-Silico Modeling · https://pmc.ncbi.nlm.nih.gov/articles/PMC11468757/ -/
theorem solution_spacing : (250:ℝ)-2*75 ≠ 150 ∧ (250:ℝ)-2*75=100 := by norm_num

theorem solution_spacing_inverse (p r g : ℝ) : p-2*r=g ↔ r=(p-g)/2 := by
  constructor <;> intro h <;> linarith

theorem solution_diffusion (a b u v w : ℝ) :
    u*(a*(v-u))+v*(a*(u-v)+b*(w-v))+w*(b*(v-w)) =
    -a*(u-v)^2-b*(v-w)^2 := by ring

theorem solution_reset (a b c x y z : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    keepEnergy a b c 0 y 0 ≤ keepEnergy a b c x y z := by
  unfold keepEnergy
  nlinarith [mul_nonneg ha (sq_nonneg x),mul_nonneg hc (sq_nonneg z)]

theorem solution_cycle {α : Type} [MetricSpace α] (F : α → α) (q : ℝ)
    (hn : 0 ≤ q) (hf : ∀ a b, dist (F a) (F b) ≤ q*dist a b) (n : ℕ)
    (a b : α) : dist ((F^[n]) a) ((F^[n]) b) ≤ q^n*dist a b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (hf _ _).trans (mul_le_mul_of_nonneg_left ih hn)

end BioProblems.Proofs.VillusCycleContraction
