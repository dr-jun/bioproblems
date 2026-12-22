import Mathlib

namespace BioProblems.Statements.LiverCheckpointSigns

/- PMC9343987 · Cost-effectiveness Analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9343987/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_base0 (w : ℝ) : Prop :=
      gain w (390298) (159/100) ≤ gain w (320536) (127/100)

def best_base1 (w : ℝ) : Prop :=
      gain w (320536) (127/100) ≤ gain w (390298) (159/100)

def best_sub1a0 (w : ℝ) : Prop :=
      gain w (69762) (79/250) ≤ gain w (0) (0)

def best_sub1a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (69762) (79/250)

def best_sub2a0 (w : ℝ) : Prop :=
      gain w (22805) (123/1000) ≤ gain w (0) (0)

def best_sub2a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (22805) (123/1000)

def best_sub4a0 (w : ℝ) : Prop :=
      gain w (-71081) (-327/1000) ≤ gain w (0) (0)

def best_sub4a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-71081) (-327/1000)

def best_sub5a0 (w : ℝ) : Prop :=
      gain w (37651) (93/500) ≤ gain w (0) (0)

def best_sub5a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (37651) (93/500)

def best_sub7a0 (w : ℝ) : Prop :=
      gain w (268861) (1163/1000) ≤ gain w (0) (0)

def best_sub7a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (268861) (1163/1000)

def best_sub8a0 (w : ℝ) : Prop :=
      gain w (-83919) (-41/125) ≤ gain w (0) (0)

def best_sub8a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-83919) (-41/125)

def best_sub9a0 (w : ℝ) : Prop :=
      gain w (80309) (183/500) ≤ gain w (0) (0)

def best_sub9a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (80309) (183/500)

def best_sub11a0 (w : ℝ) : Prop :=
      gain w (33831) (17/100) ≤ gain w (0) (0)

def best_sub11a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (33831) (17/100)

def best_sub12a0 (w : ℝ) : Prop :=
      gain w (75648) (347/1000) ≤ gain w (0) (0)

def best_sub12a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (75648) (347/1000)

def best_sub14a0 (w : ℝ) : Prop :=
      gain w (115754) (129/250) ≤ gain w (0) (0)

def best_sub14a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (115754) (129/250)

def best_sub15a0 (w : ℝ) : Prop :=
      gain w (85065) (193/500) ≤ gain w (0) (0)

def best_sub15a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (85065) (193/500)

def best_sub16a0 (w : ℝ) : Prop :=
      gain w (12396) (79/1000) ≤ gain w (0) (0)

def best_sub16a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (12396) (79/1000)

def best_sub18a0 (w : ℝ) : Prop :=
      gain w (-99934) (-449/1000) ≤ gain w (0) (0)

def best_sub18a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (-99934) (-449/1000)

def best_sub19a0 (w : ℝ) : Prop :=
      gain w (41657) (149/1000) ≤ gain w (0) (0)

def best_sub19a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (41657) (149/1000)

def best_sub21a0 (w : ℝ) : Prop :=
      gain w (2562) (19/500) ≤ gain w (0) (0)

def best_sub21a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (2562) (19/500)

def best_sub22a0 (w : ℝ) : Prop :=
      gain w (138456) (153/250) ≤ gain w (0) (0)

def best_sub22a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (138456) (153/250)

def best_sub24a0 (w : ℝ) : Prop :=
      gain w (71081) (327/1000) ≤ gain w (0) (0)

def best_sub24a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (71081) (327/1000)

def best_sub25a0 (w : ℝ) : Prop :=
      gain w (53703) (127/500) ≤ gain w (0) (0)

def best_sub25a1 (w : ℝ) : Prop :=
      gain w (0) (0) ≤ gain w (53703) (127/500)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_base0 w :=
  ⟨(0), by norm_num [best_base0, gain]⟩

end BioProblems.Statements.LiverCheckpointSigns
