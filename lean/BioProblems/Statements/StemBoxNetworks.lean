import Mathlib

namespace BioProblems.Statements.StemBoxNetworks

/- arXiv:1107.0900, Modeling framework, S1/S2, General observations, Structural properties, Observations 1–2 and building blocks figure · https://arxiv.org/abs/1107.0900 -/
inductive Edge | inhibit | absent | activate deriving DecidableEq
open Edge
def panelOne (s a b : Edge) : Prop :=
  a ≠ activate ∧ b ≠ activate ∧ (s = activate ∨ a = inhibit ∧ b = inhibit)
def panelTwo (s a b : Edge) : Prop :=
  b ≠ activate ∧ (s = activate ∨ a = activate ∧ b = inhibit)
theorem nonvacuous : panelTwo activate activate absent := by simp [panelTwo]

end BioProblems.Statements.StemBoxNetworks
