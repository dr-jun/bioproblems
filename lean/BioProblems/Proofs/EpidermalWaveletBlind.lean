import BioProblems.Statements.EpidermalWaveletBlind
open BioProblems.Statements.EpidermalWaveletBlind

namespace BioProblems.Proofs.EpidermalWaveletBlind

/- PMC10140546, Fig. 1K, Step 1 degree matrix and Steps 2–4, Eqs. 1–7 · https://doi.org/10.1083/jcb.202302095 -/
theorem solution_degree_correction (a b c d : ℝ) (haa : a = 0) (hab : b = 1)
    (hba : c = 1) (hbb : d = 0) :
    a = 0 ∧ a+b = 1 ∧ c+d = 1 ∧ smooth (a+b) (c+d) = 1 := by
  norm_num [haa,hab,hba,hbb,smooth]

theorem solution_unsigned_alias (x y : ℝ) :
    smooth x y = smooth y x ∧
    |x-smooth x y| = |y-smooth y x| ∧ smooth (smooth x y) (smooth y x) = smooth x y := by
  unfold smooth
  refine ⟨by ring, ?_, by ring⟩
  rw [show x-(x+y)/2 = -(y-(y+x)/2) by ring, abs_neg]

theorem solution_null_mode {E : Type} [AddCommGroup E] [Module ℝ E] (T : E →ₗ[ℝ] E) (x u : E) (h : T u = 0) :
    T (x+u) = T (x-u) := by simp [h]

end BioProblems.Proofs.EpidermalWaveletBlind
