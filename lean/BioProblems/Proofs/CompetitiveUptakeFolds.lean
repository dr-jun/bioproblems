import BioProblems.Statements.CompetitiveUptakeFolds

noncomputable section
namespace BioProblems.Proofs.CompetitiveUptakeFolds
open BioProblems.Statements.CompetitiveUptakeFolds

theorem solution_direction {B s : ℝ} (h : 0 < B) (hs : 0 < s) :
    StrictMono (selectivity B s) := by
  intro x y hxy
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr
    (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hs))) h) 1

theorem solution_printed_decrease :
    ¬ Antitone (selectivity (4/5) 1) := by
  intro h
  exact (solution_direction (B := 4/5) (s := 1) (by norm_num) (by norm_num)
    (show (0:ℝ) < 1 by norm_num)).not_ge (h (by norm_num : (0:ℝ) ≤ 1))

theorem solution_balance (p c B a z : ℝ) :
    balance p c (B*Real.exp (-(a*z))) z = 0 ↔
      Real.exp (a*z)*p*(1-z) = B*(p+(c-p)*z) := by
  unfold balance
  rw [Real.exp_neg]
  have h := (Real.exp_pos (a*z)).ne'
  field_simp
  constructor <;> intro he <;> linarith

theorem solution_cusp (p c z : ℝ) :
    4*(c-p)*fold p c z = c^2-(2*(c-p)*z-(c-2*p))^2 := by
  unfold fold
  ring

theorem solution_three_compositions :
    ∃ x y z : ℝ, 0 < x ∧ x < y ∧ y < z ∧ z < 1 ∧
      uptakeResidual x = 0 ∧ uptakeResidual y = 0 ∧ uptakeResidual z = 0 := by
  have h0 : 0 < uptakeResidual 0 := by norm_num [uptakeResidual]
  have h1 : uptakeResidual (1/5) < 0 := by
    norm_num [uptakeResidual]
    linarith [Real.exp_one_lt_d9]
  have h2 : 0 < uptakeResidual (3/5) := by
    have he : (27/10:ℝ)^3 < Real.exp 3 := by
      rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    norm_num [uptakeResidual]
    linarith
  have h3 : uptakeResidual 1 < 0 := by norm_num [uptakeResidual]
  have hc : Continuous uptakeResidual := by unfold uptakeResidual; fun_prop
  obtain ⟨x,⟨xl,xu⟩,hx⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ) ≤ 1/5)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h1.le,h0.le⟩)
  obtain ⟨y,⟨yl,yu⟩,hy⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)/5 ≤ 3/5)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h1.le,h2.le⟩)
  obtain ⟨z,⟨zl,zu⟩,hz⟩ := intermediate_value_Icc' (by norm_num : (3:ℝ)/5 ≤ 1)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨h3.le,h2.le⟩)
  refine ⟨x,y,z,lt_of_le_of_ne xl ?_,lt_of_lt_of_le (lt_of_le_of_ne xu ?_) yl,
    lt_of_lt_of_le (lt_of_le_of_ne yu ?_) zl,lt_of_le_of_ne zu ?_,hx,hy,hz⟩
  all_goals intro he; subst_vars; linarith

end BioProblems.Proofs.CompetitiveUptakeFolds
