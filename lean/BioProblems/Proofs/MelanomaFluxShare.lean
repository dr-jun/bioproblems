import BioProblems.Statements.MelanomaFluxShare
open BioProblems.Statements.MelanomaFluxShare

namespace BioProblems.Proofs.MelanomaFluxShare

/- PMC9046868, equation (1), Figs. 1–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC9046868/ -/
theorem solution_total (g h a b f j : ℝ) :
    netGrowth g a f j + netGrowth h b j f = g*a+h*b := by unfold netGrowth; ring

theorem solution_share (g h a b f j : ℝ) :
    netGrowth g a f j*(a+b)-a*(netGrowth g a f j+netGrowth h b j f) =
    (f-j)*(a+b)+(g-h)*a*b := by unfold netGrowth; ring

theorem solution_flux_confounding (g h a b f j p : ℝ) (hb : 0<b) :
    netGrowth (g-p) a (f+p*a) j=netGrowth g a f j ∧
    netGrowth (h+p*a/b) b j (f+p*a)=netGrowth h b j f := by
  unfold netGrowth
  constructor
  · ring
  · field_simp; ring

theorem solution_reversal (g h a b f j : ℝ) (ha : 0<a) (hb : 0<b) :
    0 < (f-j)*(a+b)+(g-h)*a*b ↔ (h-g)*a*b/(a+b) < f-j := by
  rw [div_lt_iff₀ (add_pos ha hb)]
  constructor <;> intro he <;> linarith

end BioProblems.Proofs.MelanomaFluxShare
