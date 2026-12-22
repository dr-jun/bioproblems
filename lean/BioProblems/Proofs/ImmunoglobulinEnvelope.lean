import BioProblems.Statements.ImmunoglobulinEnvelope
open BioProblems.Statements.ImmunoglobulinEnvelope

namespace BioProblems.Proofs.ImmunoglobulinEnvelope

/- PMC8478771, equations (1)–(5), Figs. 5, 7 and 8 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8478771/ -/
theorem solution_crossing (b m q L : ℝ) (hb : 0 < b) (hm : 0 < m) :
    g b m q < L ↔ q < (L-b*(1-m))/(b*m) := by
  rw [lt_div_iff₀ (mul_pos hb hm)]
  unfold g
  constructor <;> intro h <;> linarith
theorem solution_exposure_bound (b m q w : ℝ) (hb : 0 < b) (hw : w ≤ m*(1-q)) :
    g b m q ≤ b*(1-w) := by
  unfold g
  exact mul_le_mul_of_nonneg_left (by linarith) hb.le
theorem solution_barrier (b m q L : ℝ) (hb : 0 < b) (hm : 0 < m) (hq : 0 < q)
    (hl : L ≤ b*(1-m)) : L < g b m q := by
  unfold g
  linarith [mul_pos hb (mul_pos hm hq)]
theorem solution_same_plateau (b s : ℝ) (hs : 0 ≤ s) :
    b*(1-s/(1+s)) = b/(1+s) := by field_simp; ring
theorem solution_transient (b s q : ℝ) (hb : 0 < b) (hs : 0 < s) (hq : 0 < q) (hl : q < 1) :
    b*(1+s*q^2)/(1+s) < g b (s/(1+s)) q := by
  unfold g
  field_simp
  nlinarith [mul_pos (mul_pos hs hq) (sub_pos.mpr hl)]
theorem solution_filter_step (b m q₁ q₂ u : ℝ) :
    (u*q₁+b*(1-m)*(1-q₁))*q₂+b*(1-m)*(1-q₂) =
    u*(q₁*q₂)+b*(1-m)*(1-q₁*q₂) := by ring

end BioProblems.Proofs.ImmunoglobulinEnvelope
