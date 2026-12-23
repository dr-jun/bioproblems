import Mathlib

namespace BioProblems.Statements.LiverGradeUtilityShift

/- PMC11585044 · Partitioned survival model and ICER calculation, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC11585044/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_grade0x0 (w : ℝ) : Prop :=
      gain w (21494) (2019/1000) ≤ gain w (13154) (89/50)

def best_grade0x1 (w : ℝ) : Prop :=
      gain w (13154) (89/50) ≤ gain w (21494) (2019/1000)

def best_grade1x0 (w : ℝ) : Prop :=
      gain w (26895) (2511/1000) ≤ gain w (15281) (2161/1000)

def best_grade1x1 (w : ℝ) : Prop :=
      gain w (15281) (2161/1000) ≤ gain w (26895) (2511/1000)

def best_grade2x0 (w : ℝ) : Prop :=
      gain w (24783) (551/250) ≤ gain w (10291) (1151/1000)

def best_grade2x1 (w : ℝ) : Prop :=
      gain w (10291) (1151/1000) ≤ gain w (24783) (551/250)

def best_grade3x0 (w : ℝ) : Prop :=
      gain w (21494) (319/200) ≤ gain w (13154) (1473/1000)

def best_grade3x1 (w : ℝ) : Prop :=
      gain w (13154) (1473/1000) ≤ gain w (21494) (319/200)

def best_grade4x0 (w : ℝ) : Prop :=
      gain w (26895) (993/500) ≤ gain w (15281) (447/250)

def best_grade4x1 (w : ℝ) : Prop :=
      gain w (15281) (447/250) ≤ gain w (26895) (993/500)

def best_grade5x0 (w : ℝ) : Prop :=
      gain w (24783) (218/125) ≤ gain w (10291) (951/1000)

def best_grade5x1 (w : ℝ) : Prop :=
      gain w (10291) (951/1000) ≤ gain w (24783) (218/125)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_grade0x0 w :=
  ⟨(0), by norm_num [best_grade0x0, gain]⟩

def best_year0x0 (w : ℝ) : Prop :=
      gain w (21494) (2323/1000) ≤ gain w (13154) (43/20)

def best_year0x1 (w : ℝ) : Prop :=
      gain w (13154) (43/20) ≤ gain w (21494) (2323/1000)

def best_year1x0 (w : ℝ) : Prop :=
      gain w (26895) (2897/1000) ≤ gain w (15281) (651/250)

def best_year1x1 (w : ℝ) : Prop :=
      gain w (15281) (651/250) ≤ gain w (26895) (2897/1000)

def best_year2x0 (w : ℝ) : Prop :=
      gain w (24783) (2539/1000) ≤ gain w (10291) (1367/1000)

def best_year2x1 (w : ℝ) : Prop :=
      gain w (10291) (1367/1000) ≤ gain w (24783) (2539/1000)

end BioProblems.Statements.LiverGradeUtilityShift
