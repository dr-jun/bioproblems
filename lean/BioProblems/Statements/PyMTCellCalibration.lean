import Mathlib

namespace BioProblems.Statements.PyMTCellCalibration

noncomputable section

/- PMC8959189 · 10.1371/journal.pcbi.1009953
   Mouse data analysis, displays e018–e020, Tables 1–2, Eqs. (1)–(4). -/
-- Four observations. S is the sum of immune ratios, T the sum of sizes.
def printed (a S : ℝ) := (a/25)*S/(S/4)
def indexed (a S r : ℝ) := (a/25)*r/(S/4)
def total (a T v : ℝ) := a*v/(T/4)
def cancer (n i : ℝ) := (191/192)*(n-i)
def dead (n i : ℝ) := cancer n i / 191

theorem nonvacuous : total 45 4 1 = 45 ∧ indexed 45 4 1 = 9/5 ∧
    cancer 45 (9/5) = 1719/40 := by
  norm_num [total, indexed, cancer]

end

end BioProblems.Statements.PyMTCellCalibration
