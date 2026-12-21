import BioProblems.Statements.NecrosisWave
open BioProblems.Statements.NecrosisWave

namespace BioProblems.Proofs.NecrosisWave

/- Sections 3–4, thm:3.1, thm:3.2, eq:46, dRdt, invitrothm and invivothm · https://arxiv.org/abs/2309.00065 -/
theorem solution_edge (a L : ℝ) (ha : 0 < a) (hb : a < 1) (hL : 0 < L) :
    rimPressure a L L = 0 ∧ 0 < (L-(1-a)*L)-a^2*L := by
  constructor
  · unfold rimPressure
    ring
  · have h := mul_pos (mul_pos ha (sub_pos.mpr hb)) hL
    linarith

theorem solution_impedance :
    (1/2:ℝ)*(15/17) ≠ (1/2)*(3/5) ∧ (1/2:ℝ)*(3/5) = 3/10 := by norm_num

theorem solution_monotone (U V w n b : ℝ) (hv : 0<V) (hu : V<U)
    (hw : w<1) (hn : n<1) (hb : b^2<1) :
    0 < (U-w*V)*(1-b^2)-(U-V)*(n-b^2) := by
  have h := add_pos (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hu))
    (mul_pos (mul_pos (sub_pos.mpr hw) hv) (sub_pos.mpr hb))
  linarith

theorem solution_robin (Q q a B : ℝ) (hQ : 0<Q) (_hq : 0<q)
    (ha : 0≤a) (hb : a≤q) (hB : 0<B) :
    B/(Q*(Q+q)) ≤ B/(Q*(Q+a)) := by
  apply div_le_div_of_nonneg_left hB.le (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith) hQ.le

end BioProblems.Proofs.NecrosisWave
