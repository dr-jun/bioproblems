import BioProblems.Statements.MammaryPulseTimes

noncomputable section
namespace BioProblems.Proofs.MammaryPulseTimes
open BioProblems.Statements.MammaryPulseTimes

theorem solution_printed (q S : ℝ) (hq : q ≤ 1) (hs : 0 < S) :
    ¬(S = q ∧ q = 3/S) := by
  rintro ⟨e,f⟩
  rw [eq_div_iff hs.ne'] at f
  nlinarith

theorem solution_feasible (q r : ℝ) (hq : 0 < q) (h1 : q ≤ 1)
    (hr : 0 ≤ r) (h2 : r ≤ 1) :
    3 ≤ 3/q ∧ 14 ≤ cycle q r ∧ cycle q r ≤ 14+3/q ∧
    (3/q ≤ cycle q r ↔ 3*(1-r) ≤ 14*q) := by
  unfold cycle
  have hp : 0 < 3/q := by positivity
  refine ⟨(le_div_iff₀ hq).mpr (by linarith),by nlinarith,by nlinarith,?_⟩
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hq]
  constructor <;> intro e <;> linarith

theorem solution_inverse (q r S C : ℝ) (hq : 0 < q) (hs : 0 < S) :
    (S = 3/q ∧ C = cycle q r) ↔ q = 3/S ∧ r = (C-14)/S := by
  rw [eq_div_iff hq.ne',eq_div_iff hs.ne',eq_div_iff hs.ne']
  unfold cycle
  constructor
  · rintro ⟨e,f⟩
    rw [← (eq_div_iff hq.ne').mpr e] at f
    constructor <;> linarith
  · rintro ⟨e,f⟩
    rw [← (eq_div_iff hq.ne').mpr (show S*q = 3 by linarith)]
    constructor <;> linarith

theorem solution_zero : ¬∃ S : ℝ, (0:ℝ)*S=3 := by norm_num

theorem solution_interval : (20:ℝ)-7.4 < 14 ∧
    (14:ℝ) < 2*20-7.4 ∧ (3:ℝ)/(15/37)=7.4 ∧
    (3/(1/2)+3)/2 ≠ (3:ℝ)/((1/2+1)/2) := by norm_num

end BioProblems.Proofs.MammaryPulseTimes
