import BioProblems.Statements.DialysisReleaseSpectrum
open BioProblems.Statements.DialysisReleaseSpectrum

namespace BioProblems.Proofs.DialysisReleaseSpectrum

/- Eqs. (2)–(11), (13)–(21), Fig. 2b, Tables 2–3
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8511114.1/PMC8511114.1.xml -/

theorem solution_bracketing (a b c d : ℝ) :
    modePoly a b c d (a+b)= -a*c ∧ modePoly a b c d (c+d)= -a*c := by
  unfold modePoly
  constructor <;> ring

theorem solution_between (l h z a c : ℝ) (hac : 0<a*c) (ho : l≤h)
    (he : (z-l)*(z-h)= -a*c) : l<z ∧ z<h := by
  constructor
  · by_contra! hn
    have hp := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hn)
      (sub_nonpos.mpr (hn.trans ho))
    linarith
  · by_contra! hn
    have hp := mul_nonneg (sub_nonneg.mpr (ho.trans hn)) (sub_nonneg.mpr hn)
    linarith

theorem solution_recovery (a b c d : ℝ) (hc : 0<c) :
    (b*(c+d)+a*d-d*((a+b+c+d)-c-d))/c=b := by
  rw [div_eq_iff hc.ne']
  ring

theorem solution_slow_error (l h z a c : ℝ) (hz : z<h)
    (he : (z-l)*(z-h)= -a*c) : z-l=a*c/(h-z) := by
  rw [eq_div_iff (sub_pos.mpr hz).ne']
  linarith

theorem solution_gap (a b c d : ℝ) :
    (a+b+c+d)^2-4*(b*(c+d)+a*d) = (a+b-(c+d))^2+4*a*c := by ring

theorem solution_predicted_error (l h a b c ε : ℝ)
    (h0 : 0<a+b) (hh : a+b<h)
    (he : (a+b-l)*(a+b-h)= -a*c) :
    (a+b-l)/(a+b)≤ε ↔ a*c≤ε*(a+b)*(h-(a+b)) := by
  rw [div_le_iff₀ h0, solution_slow_error l h (a+b) a c hh he,
    div_le_iff₀ (sub_pos.mpr hh)]

theorem solution_modes_identify (a b A B c d : ℝ) (hc : 0<c)
    (hs : a+b+c+d=A+B+c+d)
    (hp : b*(c+d)+a*d=B*(c+d)+A*d) : a=A ∧ b=B := by
  have he : b=B := by
    rw [← solution_recovery a b c d hc, ← solution_recovery A B c d hc, hs,hp]
  exact ⟨by linarith,he⟩

theorem solution_percent :
    shortfall 87 77=10/87 ∧ shortfall 87 76=11/87 ∧
    shortfall 87 77<88/100 ∧ shortfall 87 76<88/100 := by norm_num [shortfall]

end BioProblems.Proofs.DialysisReleaseSpectrum
