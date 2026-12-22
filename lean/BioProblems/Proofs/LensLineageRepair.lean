import BioProblems.Statements.LensLineageRepair
open BioProblems.Statements.LensLineageRepair

namespace BioProblems.Proofs.LensLineageRepair

/- PMC6707595, (1)–(7), lineage model and repair · https://pmc.ncbi.nlm.nih.gov/articles/PMC6707595/ -/
theorem solution_total (s n : ℕ) : progenitors s n+s=s*2^n := by
  induction n with
  | zero => simp [progenitors]
  | succ n ih => rw [progenitors,pow_succ, ← mul_assoc, ← ih]; ring

theorem solution_normalization (m : ℝ) (hm : 0 < m) : -m/(m/5)= -5 := by
  field_simp

theorem solution_tail_floor : (1:ℝ)/(30*3^14)>1/10^23 := by norm_num

theorem solution_mass_counter (p : ℝ) (h : 1/(30*3^14) ≤ p) :
    ¬ (1-1/10^23 < 1-p) := by linarith [solution_tail_floor]

theorem solution_clip (z : ℝ) : max z 0 = 0 ↔ z ≤ 0 := by
  exact max_eq_right_iff

theorem solution_delay (D E H b : ℝ) (hb : 0<b) (hh : 0<H) (h : D<E) :
    H*Real.exp (-E/b) < H*Real.exp (-D/b) := by
  apply mul_lt_mul_of_pos_left _ hh
  rw [Real.exp_lt_exp]
  exact div_lt_div_of_pos_right (by linarith) hb

end BioProblems.Proofs.LensLineageRepair
