import BioProblems.Statements.FamilyFrailtyPosterior
open BioProblems.Statements.FamilyFrailtyPosterior

namespace BioProblems.Proofs.FamilyFrailtyPosterior

/- PMC3963469 · §§3.1–3.2, Models 1–2, posterior formulas before and after Eqs. 3–6 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3963469/ -/
theorem solution_sum_counter :
    ((1:ℝ)/2*(1/2+1/2))/(1/4)>1 ∧ post (1/2*(1/2*1/2)) (1/8)=1/2 := by
  norm_num [post]

theorem solution_bayes (u v z r : ℝ) (h : u+v ≠ 0) (e : z=u+v) (f : r*z=u) :
    r=post u v ∧ r+post v u=1 := by
  subst z
  unfold post
  rw [add_comm v u]
  exact ⟨(eq_div_iff h).mpr f,by field_simp; linarith⟩

theorem solution_time (u v w : ℝ) (hu : 0 < u) (hv : 0 < v) (hw : w < 1) :
    u*w/(u+v)<post u v := by
  unfold post
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < u+v)).mpr (by nlinarith)

theorem solution_stratum (t a b : ℝ) (ht : t ≠ 0) (h : a ≠ b) :
    a*t ≠ b*t := fun e => h (mul_right_cancel₀ ht e)

theorem solution_normalized (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < a+b) :
    0 ≤ post a b ∧ post a b ≤ 1 := by
  unfold post
  exact ⟨div_nonneg ha h.le,(div_le_iff₀ h).mpr (by linarith)⟩

end BioProblems.Proofs.FamilyFrailtyPosterior
