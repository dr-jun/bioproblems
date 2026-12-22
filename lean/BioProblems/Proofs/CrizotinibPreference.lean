import BioProblems.Statements.CrizotinibPreference
open BioProblems.Statements.CrizotinibPreference

namespace BioProblems.Proofs.CrizotinibPreference

/- PMC4683072 · Eqs. (1)–(5), Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC4683072/ -/
theorem solution_split :
    parts (-18930) (-4416) (-653) 20377 2162 = -1460 ∧
    (1300-1447:ℝ) + (-5284+5069) = -362 ∧
    (1507-2162:ℝ) = -655 ∧ (362:ℝ)+655=1017 ∧
    (2960-2238:ℝ) = 722 ∧ (1375:ℝ) / 72 > 19 := by norm_num [parts]

theorem solution_error (e : ℝ) (x : Fin 5 → ℝ) (h : ∀ i, |x i| ≤ e) :
    |∑ i, x i| ≤ 5*e := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans (by simp)

theorem solution_sharp (e : ℝ) (he : 0 ≤ e) :
    (∀ x y : Fin 5 → ℝ, (∀ i, |x i| ≤ e) → (∀ i, |y i| ≤ e) →
      -2477 + (∑ i, x i) < -1460 + ∑ i, y i) ↔ 10*e < 1017 := by
  constructor
  · intro h
    have h1 := h (fun _ => e) (fun _ => -e) (fun _ => by simp [abs_of_nonneg he])
      (fun _ => by simp [abs_of_nonneg he])
    simp at h1
    linarith
  · intro h x y hx hy
    linarith [(abs_le.mp (solution_error e x hx)).2, (abs_le.mp (solution_error e y hy)).1]

theorem solution_table_three :
    (-190-40-17:ℝ) = -247 ∧ (-247:ℝ) ≠ -166 ∧
    (-152+11+20:ℝ) = -121 ∧ (-121:ℝ) ≠ -142 ∧
    (-100-13+53:ℝ) = -60 ∧ (-60:ℝ) ≠ -16 ∧
    (-249-50-3:ℝ) = -302 ∧ (-424+26-11:ℝ) = -409 := by norm_num

theorem solution_rounding (x y z t : ℝ) (hx : |x+190| ≤ 1/2) (hy : |y+40| ≤ 1/2)
    (hz : |z+17| ≤ 1/2) (ht : |t+166| ≤ 1/2) : x+y+z < t := by
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).2,(abs_le.mp hz).2,(abs_le.mp ht).1]

end BioProblems.Proofs.CrizotinibPreference
