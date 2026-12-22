import Mathlib

namespace BioProblems.Statements.DiabetesSeverityTreatment

/- PMC8845022 · Cost-effectiveness analysis, Table 2, Supplement eTables 7–8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8845022/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_cohort0x0 (w : ℝ) : Prop :=
      gain w (80254) (91/25) ≤ gain w (61620) (333/100) ∧
      gain w (82253) (377/100) ≤ gain w (61620) (333/100)

def best_cohort0x1 (w : ℝ) : Prop :=
      gain w (61620) (333/100) ≤ gain w (80254) (91/25) ∧
      gain w (82253) (377/100) ≤ gain w (80254) (91/25)

def best_cohort0x2 (w : ℝ) : Prop :=
      gain w (61620) (333/100) ≤ gain w (82253) (377/100) ∧
      gain w (80254) (91/25) ≤ gain w (82253) (377/100)

def best_cohort1x0 (w : ℝ) : Prop :=
      gain w (67244) (389/100) ≤ gain w (58949) (17/5) ∧
      gain w (71059) (399/100) ≤ gain w (58949) (17/5)

def best_cohort1x1 (w : ℝ) : Prop :=
      gain w (58949) (17/5) ≤ gain w (67244) (389/100) ∧
      gain w (71059) (399/100) ≤ gain w (67244) (389/100)

def best_cohort1x2 (w : ℝ) : Prop :=
      gain w (58949) (17/5) ≤ gain w (71059) (399/100) ∧
      gain w (67244) (389/100) ≤ gain w (71059) (399/100)

def best_cohort2x0 (w : ℝ) : Prop :=
      gain w (78550) (92/25) ≤ gain w (61271) (333/100) ∧
      gain w (79841) (383/100) ≤ gain w (61271) (333/100)

def best_cohort2x1 (w : ℝ) : Prop :=
      gain w (61271) (333/100) ≤ gain w (78550) (92/25) ∧
      gain w (79841) (383/100) ≤ gain w (78550) (92/25)

def best_cohort2x2 (w : ℝ) : Prop :=
      gain w (61271) (333/100) ≤ gain w (79841) (383/100) ∧
      gain w (78550) (92/25) ≤ gain w (79841) (383/100)

def best_cohort3x0 (w : ℝ) : Prop :=
      gain w (90848) (349/100) ≤ gain w (63848) (33/10) ∧
      gain w (93773) (18/5) ≤ gain w (63848) (33/10)

def best_cohort3x1 (w : ℝ) : Prop :=
      gain w (63848) (33/10) ≤ gain w (90848) (349/100) ∧
      gain w (93773) (18/5) ≤ gain w (90848) (349/100)

def best_cohort3x2 (w : ℝ) : Prop :=
      gain w (63848) (33/10) ≤ gain w (93773) (18/5) ∧
      gain w (90848) (349/100) ≤ gain w (93773) (18/5)

def best_cohort4x0 (w : ℝ) : Prop :=
      gain w (118907) (161/25) ≤ gain w (104661) (59/10) ∧
      gain w (119018) (168/25) ≤ gain w (104661) (59/10)

def best_cohort4x1 (w : ℝ) : Prop :=
      gain w (104661) (59/10) ≤ gain w (118907) (161/25) ∧
      gain w (119018) (168/25) ≤ gain w (118907) (161/25)

def best_cohort4x2 (w : ℝ) : Prop :=
      gain w (104661) (59/10) ≤ gain w (119018) (168/25) ∧
      gain w (118907) (161/25) ≤ gain w (119018) (168/25)

def best_cohort5x0 (w : ℝ) : Prop :=
      gain w (100393) (139/20) ≤ gain w (101862) (611/100) ∧
      gain w (101969) (36/5) ≤ gain w (101862) (611/100)

def best_cohort5x1 (w : ℝ) : Prop :=
      gain w (101862) (611/100) ≤ gain w (100393) (139/20) ∧
      gain w (101969) (36/5) ≤ gain w (100393) (139/20)

def best_cohort5x2 (w : ℝ) : Prop :=
      gain w (101862) (611/100) ≤ gain w (101969) (36/5) ∧
      gain w (100393) (139/20) ≤ gain w (101969) (36/5)

def best_cohort6x0 (w : ℝ) : Prop :=
      gain w (117023) (131/20) ≤ gain w (104107) (59/10) ∧
      gain w (115659) (687/100) ≤ gain w (104107) (59/10)

def best_cohort6x1 (w : ℝ) : Prop :=
      gain w (104107) (59/10) ≤ gain w (117023) (131/20) ∧
      gain w (115659) (687/100) ≤ gain w (117023) (131/20)

def best_cohort6x2 (w : ℝ) : Prop :=
      gain w (104107) (59/10) ≤ gain w (115659) (687/100) ∧
      gain w (117023) (131/20) ≤ gain w (115659) (687/100)

def best_cohort7x0 (w : ℝ) : Prop :=
      gain w (135333) (619/100) ≤ gain w (107348) (579/100) ∧
      gain w (137440) (643/100) ≤ gain w (107348) (579/100)

def best_cohort7x1 (w : ℝ) : Prop :=
      gain w (107348) (579/100) ≤ gain w (135333) (619/100) ∧
      gain w (137440) (643/100) ≤ gain w (135333) (619/100)

def best_cohort7x2 (w : ℝ) : Prop :=
      gain w (107348) (579/100) ≤ gain w (137440) (643/100) ∧
      gain w (135333) (619/100) ≤ gain w (137440) (643/100)

def best_cohort8x0 (w : ℝ) : Prop :=
      gain w (183045) (1177/100) ≤ gain w (171692) (107/10) ∧
      gain w (181257) (312/25) ≤ gain w (171692) (107/10)

def best_cohort8x1 (w : ℝ) : Prop :=
      gain w (171692) (107/10) ≤ gain w (183045) (1177/100) ∧
      gain w (181257) (312/25) ≤ gain w (183045) (1177/100)

def best_cohort8x2 (w : ℝ) : Prop :=
      gain w (171692) (107/10) ≤ gain w (181257) (312/25) ∧
      gain w (183045) (1177/100) ≤ gain w (181257) (312/25)

def best_cohort9x0 (w : ℝ) : Prop :=
      gain w (166797) (671/50) ≤ gain w (174703) (1173/100) ∧
      gain w (163757) (1413/100) ≤ gain w (174703) (1173/100)

def best_cohort9x1 (w : ℝ) : Prop :=
      gain w (174703) (1173/100) ≤ gain w (166797) (671/50) ∧
      gain w (163757) (1413/100) ≤ gain w (166797) (671/50)

def best_cohort9x2 (w : ℝ) : Prop :=
      gain w (174703) (1173/100) ≤ gain w (163757) (1413/100) ∧
      gain w (166797) (671/50) ≤ gain w (163757) (1413/100)

def best_cohort10x0 (w : ℝ) : Prop :=
      gain w (182437) (301/25) ≤ gain w (170883) (1071/100) ∧
      gain w (178152) (1279/100) ≤ gain w (170883) (1071/100)

def best_cohort10x1 (w : ℝ) : Prop :=
      gain w (170883) (1071/100) ≤ gain w (182437) (301/25) ∧
      gain w (178152) (1279/100) ≤ gain w (182437) (301/25)

def best_cohort10x2 (w : ℝ) : Prop :=
      gain w (170883) (1071/100) ≤ gain w (178152) (1279/100) ∧
      gain w (182437) (301/25) ≤ gain w (178152) (1279/100)

def best_cohort11x0 (w : ℝ) : Prop :=
      gain w (202053) (276/25) ≤ gain w (170467) (252/25) ∧
      gain w (204849) (583/50) ≤ gain w (170467) (252/25)

def best_cohort11x1 (w : ℝ) : Prop :=
      gain w (170467) (252/25) ≤ gain w (202053) (276/25) ∧
      gain w (204849) (583/50) ≤ gain w (202053) (276/25)

def best_cohort11x2 (w : ℝ) : Prop :=
      gain w (170467) (252/25) ≤ gain w (204849) (583/50) ∧
      gain w (202053) (276/25) ≤ gain w (204849) (583/50)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_cohort0x0 w :=
  ⟨(0), by norm_num [best_cohort0x0, gain]⟩

end BioProblems.Statements.DiabetesSeverityTreatment
