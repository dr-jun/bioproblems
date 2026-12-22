import Mathlib

namespace BioProblems.Statements.BuprenorphineRetention

/- PMC10500382 · Cost-effectiveness analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10500382/ -/
/-- The monetary value of a reported effect at threshold w. -/
noncomputable def gain (w c e : ℝ) : ℝ := w*e-c

def best_ret0x0 (w : ℝ) : Prop :=
      gain w (304700) (231/20) ≤ gain w (241070) (208/25) ∧
      gain w (308700) (288/25) ≤ gain w (241070) (208/25)

def best_ret0x1 (w : ℝ) : Prop :=
      gain w (241070) (208/25) ≤ gain w (304700) (231/20) ∧
      gain w (308700) (288/25) ≤ gain w (304700) (231/20)

def best_ret0x2 (w : ℝ) : Prop :=
      gain w (241070) (208/25) ≤ gain w (308700) (288/25) ∧
      gain w (304700) (231/20) ≤ gain w (308700) (288/25)

def best_ret1x0 (w : ℝ) : Prop :=
      gain w (293730) (231/20) ≤ gain w (241070) (833/100) ∧
      gain w (293040) (288/25) ≤ gain w (241070) (833/100)

def best_ret1x1 (w : ℝ) : Prop :=
      gain w (241070) (833/100) ≤ gain w (293730) (231/20) ∧
      gain w (293040) (288/25) ≤ gain w (293730) (231/20)

def best_ret1x2 (w : ℝ) : Prop :=
      gain w (241070) (833/100) ≤ gain w (293040) (288/25) ∧
      gain w (293730) (231/20) ≤ gain w (293040) (288/25)

def best_ret2x0 (w : ℝ) : Prop :=
      gain w (338480) (1207/100) ≤ gain w (241070) (833/100) ∧
      gain w (358280) (307/25) ≤ gain w (241070) (833/100)

def best_ret2x1 (w : ℝ) : Prop :=
      gain w (241070) (833/100) ≤ gain w (338480) (1207/100) ∧
      gain w (358280) (307/25) ≤ gain w (338480) (1207/100)

def best_ret2x2 (w : ℝ) : Prop :=
      gain w (241070) (833/100) ≤ gain w (358280) (307/25) ∧
      gain w (338480) (1207/100) ≤ gain w (358280) (307/25)

theorem nonvacuous : ∃ w : ℝ, 0 ≤ w ∧ best_ret0x0 w :=
  ⟨(0), by norm_num [best_ret0x0, gain]⟩

end BioProblems.Statements.BuprenorphineRetention
