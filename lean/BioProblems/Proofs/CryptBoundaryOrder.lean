import BioProblems.Statements.CryptBoundaryOrder
open BioProblems.Statements.CryptBoundaryOrder

namespace BioProblems.Proofs.CryptBoundaryOrder

/- PMC3771985 · Eqs. (1)–(3), (9), Figs. 4–5 and sensitivity analysis · https://pmc.ncbi.nlm.nih.gov/articles/PMC3771985/ -/
theorem solution_boundary {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) :
    1 - order n p = (∑ i, (1-p i))/(n:ℝ) := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  simp only [order,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,mul_one]
  field_simp
theorem solution_contacts {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ)
    (hp : ∀ i, p i ≤ 1) (j : Fin n) (h : p j < 1) : order n p < 1 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  rw [← sub_pos,solution_boundary hn]
  exact div_pos (Finset.sum_pos' (fun i _ => sub_nonneg.mpr (hp i))
    ⟨j,Finset.mem_univ _,sub_pos.mpr h⟩) hn'
theorem solution_pooling : (1/2+1)/2 ≠ (2:ℝ)/3 := by norm_num
theorem solution_sensitivity (a h : ℝ) (ha : 0 < a) (hh : 0 < h) :
    (((a+h)^2-a^2)/a^2)/(h/a)=2+h/a := by field_simp; ring

end BioProblems.Proofs.CryptBoundaryOrder
