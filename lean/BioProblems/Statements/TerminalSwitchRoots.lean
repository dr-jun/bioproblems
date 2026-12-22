import Mathlib

namespace BioProblems.Statements.TerminalSwitchRoots

/- PMC2859749 · Figure 2B, Additional File 2 SBML, R01–R18 · https://pmc.ncbi.nlm.nih.gov/articles/PMC2859749/ -/
noncomputable def basal (x : ℝ) :=
  -9675218197497647702552458717957924794991207*x^3
  +3152875805362167443777244801326941731320011000*x^2
  -75414026238166482260273918860873221033175750000*x
  +72289111400910079975367834591536009200000000000

noncomputable def opposing (x : ℝ) :=
  (127500000*x + 127500000000)/(183227831*x + 242118500)

theorem nonvacuous : 0 < basal 1 ∧ basal (1001/1000) < 0 := by norm_num [basal]

end BioProblems.Statements.TerminalSwitchRoots
