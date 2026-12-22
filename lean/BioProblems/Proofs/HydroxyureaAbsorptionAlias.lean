import BioProblems.Statements.HydroxyureaAbsorptionAlias
open BioProblems.Statements.HydroxyureaAbsorptionAlias

namespace BioProblems.Proofs.HydroxyureaAbsorptionAlias

/- PMC13305921 · Eqs. (1)–(4), Table 2, noncompartmental method and Discussion · https://pmc.ncbi.nlm.nih.gov/articles/PMC13305921/ -/
theorem solution_alias (a b V D u v : ℝ) (ha : 0 < a) (hb : 0<b) (hv : 0<V) :
    curve a b V D u v = curve b a (b*V/a) D v u := by
  by_cases e : a=b
  · subst b
    simp [curve]
  unfold curve
  have h := sub_ne_zero.mpr e
  have g := sub_ne_zero.mpr (Ne.symm e)
  field_simp
  ring
theorem solution_clearance (a b V : ℝ) (ha : 0 < a) : a*(b*V/a)=b*V := by field_simp
theorem solution_area (a b V D : ℝ) (ha : 0 < a) (hb : 0<b) (hv : 0<V) (e : a≠b) :
    D*a*(1/b-1/a)/(V*(a-b))=D/(V*b) := by
  have h := sub_ne_zero.mpr e
  field_simp
theorem solution_peak (a b : ℝ) (ha : 0 < a) (hb : 0<b) (e : a≠b) :
    Real.exp ((a-b)*(Real.log (a/b)/(a-b)))=a/b := by
  rw [mul_div_cancel₀ _ (sub_ne_zero.mpr e), Real.exp_log (div_pos ha hb)]
theorem solution_double (a V D t : ℝ) (ha : 0 < a) (hv : 0<V)
    (ht : 0<t) (hd : 0<D) : 0<D*a*t*Real.exp (-a*t)/V := by positivity

end BioProblems.Proofs.HydroxyureaAbsorptionAlias
