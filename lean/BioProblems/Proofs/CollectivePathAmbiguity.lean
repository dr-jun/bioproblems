import BioProblems.Statements.CollectivePathAmbiguity

noncomputable section
namespace BioProblems.Proofs.CollectivePathAmbiguity
open BioProblems.Statements.CollectivePathAmbiguity

theorem solution_bounds {d l : ℝ} (h : 0 ≤ d) (g : d ≤ l) (hl : 0 < l) :
    0 ≤ straight d l ∧ straight d l ≤ 1 ∧ (straight d l = 1 ↔ d = l) :=
  ⟨div_nonneg h hl.le,(div_le_one hl).mpr g,div_eq_one_iff_eq hl.ne'⟩

theorem solution_units {r : ℝ} (hr : 0 < r) (d l : ℝ) :
    straight (r*d) (r*l) = straight d l := mul_div_mul_left d l hr.ne'

theorem solution_reflection (u v : ℝ) :
    straight |u-v| (|u|+|v|) = straight |(-u)-(-v)| (|-u|+|-v|) := by
  rw [show -u - -v = -(u-v) by ring,abs_neg,abs_neg,abs_neg]

theorem solution_center (x y q : ℝ) : center (x+q) (y-q) = center x y := by
  unfold center
  ring

theorem solution_micrometre_counterexample :
    straight (1000*22) (1000*40) ≠ 1000*straight 22 40 ∧
    straight 22 40 = straight (1000*22) (1000*40) := by norm_num [straight]

end BioProblems.Proofs.CollectivePathAmbiguity
