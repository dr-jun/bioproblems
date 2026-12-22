import Mathlib

namespace BioProblems.Statements.AdolescentWeightScenarios

/- PMC10570871 · Economic analysis, Tables 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10570871/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_ten0 (w : ℝ) : Prop :=
      gain w (55160) (777/100) ≤ gain w (48239) (769/100) ∧
      gain w (139809) (157/20) ≤ gain w (48239) (769/100) ∧
      gain w (98137) (31/4) ≤ gain w (48239) (769/100) ∧
      gain w (157847) (389/50) ≤ gain w (48239) (769/100)

def best_ten1 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (55160) (777/100) ∧
      gain w (139809) (157/20) ≤ gain w (55160) (777/100) ∧
      gain w (98137) (31/4) ≤ gain w (55160) (777/100) ∧
      gain w (157847) (389/50) ≤ gain w (55160) (777/100)

def best_ten2 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (139809) (157/20) ∧
      gain w (55160) (777/100) ≤ gain w (139809) (157/20) ∧
      gain w (98137) (31/4) ≤ gain w (139809) (157/20) ∧
      gain w (157847) (389/50) ≤ gain w (139809) (157/20)

def best_ten3 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (98137) (31/4) ∧
      gain w (55160) (777/100) ≤ gain w (98137) (31/4) ∧
      gain w (139809) (157/20) ≤ gain w (98137) (31/4) ∧
      gain w (157847) (389/50) ≤ gain w (98137) (31/4)

def best_ten4 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (157847) (389/50) ∧
      gain w (55160) (777/100) ≤ gain w (157847) (389/50) ∧
      gain w (139809) (157/20) ≤ gain w (157847) (389/50) ∧
      gain w (98137) (31/4) ≤ gain w (157847) (389/50)

def best_long0 (w : ℝ) : Prop :=
      gain w (152115) (1697/100) ≤ gain w (142953) (833/50) ∧
      gain w (289577) (867/50) ≤ gain w (142953) (833/50)

def best_long1 (w : ℝ) : Prop :=
      gain w (142953) (833/50) ≤ gain w (152115) (1697/100) ∧
      gain w (289577) (867/50) ≤ gain w (152115) (1697/100)

def best_long2 (w : ℝ) : Prop :=
      gain w (142953) (833/50) ≤ gain w (289577) (867/50) ∧
      gain w (152115) (1697/100) ≤ gain w (289577) (867/50)

def best_real0 (w : ℝ) : Prop :=
      gain w (55163) (387/50) ≤ gain w (48261) (763/100) ∧
      gain w (139810) (196/25) ≤ gain w (48261) (763/100)

def best_real1 (w : ℝ) : Prop :=
      gain w (48261) (763/100) ≤ gain w (55163) (387/50) ∧
      gain w (139810) (196/25) ≤ gain w (55163) (387/50)

def best_real2 (w : ℝ) : Prop :=
      gain w (48261) (763/100) ≤ gain w (139810) (196/25) ∧
      gain w (55163) (387/50) ≤ gain w (139810) (196/25)

def best_retain0 (w : ℝ) : Prop :=
      gain w (52974) (779/100) ≤ gain w (48239) (769/100) ∧
      gain w (135764) (159/20) ≤ gain w (48239) (769/100)

def best_retain1 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (52974) (779/100) ∧
      gain w (135764) (159/20) ≤ gain w (52974) (779/100)

def best_retain2 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (135764) (159/20) ∧
      gain w (52974) (779/100) ≤ gain w (135764) (159/20)

def best_surgery0 (w : ℝ) : Prop :=
      gain w (55160) (777/100) ≤ gain w (48239) (769/100) ∧
      gain w (139809) (157/20) ≤ gain w (48239) (769/100) ∧
      gain w (77394) (391/50) ≤ gain w (48239) (769/100) ∧
      gain w (87956) (781/100) ≤ gain w (48239) (769/100) ∧
      gain w (98137) (31/4) ≤ gain w (48239) (769/100) ∧
      gain w (157847) (389/50) ≤ gain w (48239) (769/100)

def best_surgery1 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (55160) (777/100) ∧
      gain w (139809) (157/20) ≤ gain w (55160) (777/100) ∧
      gain w (77394) (391/50) ≤ gain w (55160) (777/100) ∧
      gain w (87956) (781/100) ≤ gain w (55160) (777/100) ∧
      gain w (98137) (31/4) ≤ gain w (55160) (777/100) ∧
      gain w (157847) (389/50) ≤ gain w (55160) (777/100)

def best_surgery2 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (139809) (157/20) ∧
      gain w (55160) (777/100) ≤ gain w (139809) (157/20) ∧
      gain w (77394) (391/50) ≤ gain w (139809) (157/20) ∧
      gain w (87956) (781/100) ≤ gain w (139809) (157/20) ∧
      gain w (98137) (31/4) ≤ gain w (139809) (157/20) ∧
      gain w (157847) (389/50) ≤ gain w (139809) (157/20)

def best_surgery3 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (77394) (391/50) ∧
      gain w (55160) (777/100) ≤ gain w (77394) (391/50) ∧
      gain w (139809) (157/20) ≤ gain w (77394) (391/50) ∧
      gain w (87956) (781/100) ≤ gain w (77394) (391/50) ∧
      gain w (98137) (31/4) ≤ gain w (77394) (391/50) ∧
      gain w (157847) (389/50) ≤ gain w (77394) (391/50)

def best_surgery4 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (87956) (781/100) ∧
      gain w (55160) (777/100) ≤ gain w (87956) (781/100) ∧
      gain w (139809) (157/20) ≤ gain w (87956) (781/100) ∧
      gain w (77394) (391/50) ≤ gain w (87956) (781/100) ∧
      gain w (98137) (31/4) ≤ gain w (87956) (781/100) ∧
      gain w (157847) (389/50) ≤ gain w (87956) (781/100)

def best_surgery5 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (98137) (31/4) ∧
      gain w (55160) (777/100) ≤ gain w (98137) (31/4) ∧
      gain w (139809) (157/20) ≤ gain w (98137) (31/4) ∧
      gain w (77394) (391/50) ≤ gain w (98137) (31/4) ∧
      gain w (87956) (781/100) ≤ gain w (98137) (31/4) ∧
      gain w (157847) (389/50) ≤ gain w (98137) (31/4)

def best_surgery6 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (157847) (389/50) ∧
      gain w (55160) (777/100) ≤ gain w (157847) (389/50) ∧
      gain w (139809) (157/20) ≤ gain w (157847) (389/50) ∧
      gain w (77394) (391/50) ≤ gain w (157847) (389/50) ∧
      gain w (87956) (781/100) ≤ gain w (157847) (389/50) ∧
      gain w (98137) (31/4) ≤ gain w (157847) (389/50)

def best_metformin0 (w : ℝ) : Prop :=
      gain w (55160) (777/100) ≤ gain w (48239) (769/100) ∧
      gain w (139809) (157/20) ≤ gain w (48239) (769/100) ∧
      gain w (52254) (194/25) ≤ gain w (48239) (769/100)

def best_metformin1 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (55160) (777/100) ∧
      gain w (139809) (157/20) ≤ gain w (55160) (777/100) ∧
      gain w (52254) (194/25) ≤ gain w (55160) (777/100)

def best_metformin2 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (139809) (157/20) ∧
      gain w (55160) (777/100) ≤ gain w (139809) (157/20) ∧
      gain w (52254) (194/25) ≤ gain w (139809) (157/20)

def best_metformin3 (w : ℝ) : Prop :=
      gain w (48239) (769/100) ≤ gain w (52254) (194/25) ∧
      gain w (55160) (777/100) ≤ gain w (52254) (194/25) ∧
      gain w (139809) (157/20) ≤ gain w (52254) (194/25)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_ten0 w :=
  ⟨(0), by norm_num [best_ten0, gain]⟩

end BioProblems.Statements.AdolescentWeightScenarios
