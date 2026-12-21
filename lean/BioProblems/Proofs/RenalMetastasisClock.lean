import BioProblems.Statements.RenalMetastasisClock
open BioProblems.Statements.RenalMetastasisClock

namespace BioProblems.Proofs.RenalMetastasisClock

/- PMC4658171, Eqs. 1–3, Fig. 3 and Table 1, Gomp-Exp growth · https://doi.org/10.1371/journal.pcbi.1004626 -/
theorem solution_growth_cap (x : ℝ → ℝ) (a b l t : ℝ) (hx : 0 < x t)
    (hd : HasDerivAt x (rate (x t) a b l) t) :
    ∃ q ≤ l, HasDerivAt (fun s => Real.log (x s)) q t := by
  refine ⟨_,?_,hd.log hx.ne'⟩
  exact (div_le_iff₀ hx).mpr (min_le_left _ _)

theorem solution_five_day (u m v : ℝ) (hu : u ≤ 10^(-6 : ℤ)*30*m)
    (hv : 22/1000 ≤ v) (h : v ≤ u) : 733 < m := by
  norm_num at hu
  linarith

theorem solution_switch (a b l t v : ℝ) (hb : b ≠ 0)
    (h : v = (a-l*Real.exp (-b*t))/b) :
    a-b*v = l*Real.exp (-b*t) := by rw [h]; field_simp; ring

end BioProblems.Proofs.RenalMetastasisClock
