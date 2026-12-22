import BioProblems.Statements.RvxEnergySelectivity
open BioProblems.Statements.RvxEnergySelectivity

namespace BioProblems.Proofs.RvxEnergySelectivity

/- PMC5562737 · Table 2, Energy origin of selective mechanism, Eqs. (1)–(5) · https://pmc.ncbi.nlm.nih.gov/articles/PMC5562737/ -/
theorem solution_printed :
    (-6.27 : ℝ) - 8.63 ≠ 14.90 ∧ (-8.63 : ℝ) - 1.23 ≠ 9.86 ∧
    free (-6.27) (-8.63) 8.95 (-1.23) 2.17 ≠ -5.08 ∧
    free (-6.27) (-8.63) 9.36 (-1.23) 2.17 ≠ -4.67 := by norm_num [free]

theorem solution_components :
    (-6.27 : ℝ) - 8.63 = -14.90 ∧ (-8.63 : ℝ) - 1.23 = -9.86 ∧
    free (-6.27) (-8.63) 8.95 (-1.23) 2.17 = -5.01 ∧
    free (-6.27) (-8.63) 9.36 (-1.23) 2.17 = -4.60 := by norm_num [free]

theorem solution_rounding (e v p n t : ℝ) (he : |e + 6.27| ≤ 0.005)
    (hv : |v + 8.63| ≤ 0.005) (hn : |n + 1.23| ≤ 0.005)
    (ht : |t - 2.17| ≤ 0.005) (hp : |p - 8.95| ≤ 0.005) :
    -5.035 ≤ free e v p n t ∧ free e v p n t ≤ -4.985 := by
  simp only [abs_le] at *
  unfold free
  constructor <;> linarith

theorem solution_residue (x y δ : ℝ) : x+δ+(y-δ) = x+y := by ring

theorem solution_other_misprints :
    (-20.20 : ℝ) - 3.29 = -23.49 ∧ (-20.20 : ℝ) - 3.29 ≠ -23.46 ∧
    (-6.27 : ℝ) + 8.95 = 2.68 ∧ (-6.27 : ℝ) + 8.95 ≠ 2.60 ∧
    free (-16.25) (-22.62) 24.37 (-3.30) 12.64 = -5.16 ∧
    free (-16.25) (-22.62) 24.37 (-3.30) 12.64 ≠ -4.55 ∧
    (-38.87 : ℝ) + 21.07 = -17.80 ∧ (-38.87 : ℝ) + 21.07 ≠ -17.19 ∧
    (-14.90 : ℝ) + 7.72 = -7.18 ∧ (-14.90 : ℝ) + 7.72 ≠ -7.25 ∧
    (-14.90 : ℝ) + 8.13 = -6.77 ∧ (-14.90 : ℝ) + 8.13 ≠ -6.84 := by norm_num [free]

end BioProblems.Proofs.RvxEnergySelectivity
