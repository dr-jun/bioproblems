import BioProblems.Statements.NecroticAnnulusTransfer

open BioProblems.Statements.NecroticAnnulusTransfer

/- linpde, bifurcation, bifurcation_point, lemma:L2 and the final kernel and range check
   https://arxiv.org/src/2212.06389 -/
namespace BioProblems.Proofs.NecroticAnnulusTransfer
noncomputable section

theorem solution_reverse (d f g gap : ℝ) (hd : d < 0) (hf : g < f) :
    transfer d g gap < transfer d f gap := by
  unfold transfer
  nlinarith [mul_neg_of_neg_of_pos hd (sub_pos.mpr hf)]
theorem solution_positive (d f gap : ℝ) (hd : d < 0) (hf : 0 < f) (a : 0 < gap) :
    0 < transfer d f gap := by unfold transfer; nlinarith
theorem solution_condition (d f g gap : ℝ) (hd : 0 < d) (hf : g < f) :
    transfer d f gap < transfer d g gap := by
  unfold transfer
  nlinarith [mul_pos hd (sub_pos.mpr hf)]
theorem solution_mode (a b p : ℝ) (hb : b ≠ 0) : a-p*b=0 ↔ p=a/b := by
  rw [eq_div_iff hb]; constructor <;> intro h <;> linarith

end
end BioProblems.Proofs.NecroticAnnulusTransfer
