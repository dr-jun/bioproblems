import Mathlib

namespace BioProblems.Statements.MammaryRatePair

noncomputable section

/- PMC4632194 · 10.1038/ncomms9487
   Calculation of cell division kinetics, displays FD1–FD2, Table 2. -/
-- a = division rate λ, b = cell loss rate Ω, h = Tpulse + 2 TS.
def fraction (a b : ℝ) := b/(a+b)
def unlabelled (a b t : ℝ) :=
  fraction a b * Real.exp (-a*t) + (1-fraction a b)*Real.exp (-b*t)
def pulse (a b h : ℝ) := 2*h*a*fraction a b
def falling (a b t : ℝ) :=
  fraction a b * a * Real.exp (-a*t) + (1-fraction a b)*b*Real.exp (-b*t)
def initialLoss (a b : ℝ) := 2*a*b/(a+b)

theorem nonvacuous : fraction 1 3 = 3/4 ∧ unlabelled 1 3 0 = 1 ∧
    pulse 1 3 (1/10) = 3/20 := by
  norm_num [fraction, unlabelled, pulse]

end

end BioProblems.Statements.MammaryRatePair
