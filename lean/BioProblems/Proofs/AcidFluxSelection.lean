import BioProblems.Statements.AcidFluxSelection
open BioProblems.Statements.AcidFluxSelection

namespace BioProblems.Proofs.AcidFluxSelection

/- Metabolism, Eqs. (0.1)–(0.5), Fig. 1 and treatment simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4421891.1/PMC4421891.1.xml -/

theorem solution_switch (p A o g k a : ℝ) (hg : 0 ≤ g) (hk : 0 < k) :
    (a ≤ supply p A o g k ↔ (a-27*o/5)*k ≤ (p*A-a)*g) := by
  unfold supply
  rw [le_div_iff₀ (by linarith : 0 < g+k)]
  constructor <;> intro h <;> linarith

theorem solution_heterogeneity (a b A o g k V h : ℝ) (hab : a < b)
    (ha : 0 < A) (hg : 0 ≤ g) (hk : 0 < k) (hv : 0 < V) (hh : 0 < h) :
    (supply a A o g k < supply b A o g k ↔ 0 < g) ∧ proton a V o h < proton b V o h := by
  unfold supply proton
  have hgap : 0 < g+k := by linarith
  rw [div_lt_div_iff_of_pos_right hgap]
  constructor
  · constructor
    · intro hl
      by_contra! hn
      have : g = 0 := by linarith
      simp [this] at hl
    · intro hpos
      have hx := mul_pos (mul_pos (sub_pos.mpr hab) ha) hpos
      linarith
  · have hpos := mul_pos (mul_pos hh (show (0:ℝ) < 29 by norm_num)) (mul_pos (sub_pos.mpr hab) hv)
    linarith

end BioProblems.Proofs.AcidFluxSelection
