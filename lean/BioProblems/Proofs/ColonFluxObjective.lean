import BioProblems.Statements.ColonFluxObjective
open BioProblems.Statements.ColonFluxObjective

namespace BioProblems.Proofs.ColonFluxObjective

/- PMC8614794 · §§2.2–2.4, Eqs. (1)–(8) · https://pmc.ncbi.nlm.nih.gov/articles/PMC8614794/ -/
theorem solution_midpoint {ι : Type} (I : Finset ι) (x y : ι → ℝ) :
    energy I x + energy I y - 2*energy I (fun i => (x i+y i)/2) =
    energy I (fun i => x i-y i)/2 := by
  unfold energy
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem solution_unique_internal {ι : Type} (I : Finset ι) (x y : ι → ℝ)
    (hx : energy I x ≤ energy I (fun i => (x i+y i)/2))
    (hy : energy I y ≤ energy I (fun i => (x i+y i)/2)) :
    ∀ i ∈ I, x i = y i := by
  intro i hi
  have hp : (x i-y i)^2 ≤ energy I (fun j => x j-y j) :=
    Finset.single_le_sum (f:=fun j => (x j-y j)^2) (fun j _ => sq_nonneg _) hi
  by_contra h
  linarith [solution_midpoint I x y,sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

theorem solution_weight (x y : ℝ) (h : x ≤ y) : blend x y = (3*x+y)/4 := by
  rw [blend,min_eq_left h]
  ring

theorem solution_threshold (c d t : ℝ) :
    t ≤ priority c d ↔ t ≤ c ∧ 2*t-c ≤ d := by
  unfold priority
  rw [le_div_iff₀ (by norm_num),← sub_le_iff_le_add',le_min_iff]
  constructor <;> intro h <;> constructor <;> linarith

theorem solution_plateau (c d : ℝ) : priority c d = c ↔ c ≤ d := by
  unfold priority
  rcases le_total c d with h|h
  · rw [min_eq_left h]; constructor <;> intro a <;> linarith
  · rw [min_eq_right h]; constructor <;> intro a <;> linarith

theorem solution_contrast (p a b : ℝ) (hp : 0 < p) (ha : 0 < a) (hb : 0 < b) :
    Real.log (p/b)-Real.log (a/b)=Real.log (p/a) := by
  rw [Real.log_div hp.ne' hb.ne',Real.log_div ha.ne' hb.ne',Real.log_div hp.ne' ha.ne']
  ring

end BioProblems.Proofs.ColonFluxObjective
