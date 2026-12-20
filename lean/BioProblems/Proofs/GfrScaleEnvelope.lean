import BioProblems.Statements.GfrScaleEnvelope
open BioProblems.Statements.GfrScaleEnvelope

namespace BioProblems.Proofs.GfrScaleEnvelope

/- PMC11706418, (1)–(4), Fig. 1 and S2
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11706418.1/PMC11706418.1.xml -/

theorem solution_cancel (G M f a : ℝ) (h : 0 < G) :
    M / G * scale G f a = scale M f a := by
  unfold scale
  field_simp

theorem solution_interval (P C r : ℝ) (hc : 0 < C) (hr : r < 1) :
    (1/2 ≤ P / (C * (1-r)) ∧ P / (C * (1-r)) ≤ 2) ↔
    (1 - 2*P/C ≤ r ∧ r ≤ 1 - P/(2*C)) := by
  have h := mul_pos hc (sub_pos.mpr hr)
  rw [le_div_iff₀ h, div_le_iff₀ h, sub_le_comm, le_sub_comm,
      le_div_iff₀ hc, div_le_iff₀ (by positivity : 0 < 2*C)]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

theorem solution_zero (P C : ℝ) :
    (C*(1-(1:ℝ))/2 ≤ P ∧ P ≤ 2*(C*(1-(1:ℝ)))) ↔ P = 0 := by
  simp only [sub_self, mul_zero, zero_div]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

end BioProblems.Proofs.GfrScaleEnvelope
