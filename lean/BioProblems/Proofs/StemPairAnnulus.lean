import BioProblems.Statements.StemPairAnnulus
open BioProblems.Statements.StemPairAnnulus

namespace BioProblems.Proofs.StemPairAnnulus

/- Stem cell interaction, Fig. TwoSCRDF and TwoSCbetaV0 · https://arxiv.org/abs/2310.04272 -/
theorem solution_counter : ¬printedBin 1 2 2 ∧ shell 1 2 2 := by norm_num [printedBin,shell]
theorem solution_empty (r d w : ℝ) (hw : 0<w) : ¬printedBin r d w := by
  rintro ⟨h,k⟩
  linarith
theorem solution_bin (r d w : ℝ) : shell r d w ↔ r ≤ d ∧ d < r+w := by
  unfold shell
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
theorem solution_recovery (x A q : ℝ) (hA : 0<A) (hq : q<1) :
    ((x-A*q^2)-(x-A*q))/((x-A*q)-(x-A)) = q := by
  apply (div_eq_iff (by nlinarith : (x-A*q)-(x-A) ≠ 0)).mpr
  ring

end BioProblems.Proofs.StemPairAnnulus
