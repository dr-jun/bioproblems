import BioProblems.Statements.TransporterIdentifiability

noncomputable section
namespace BioProblems.Proofs.TransporterIdentifiability
open BioProblems.Statements.TransporterIdentifiability

theorem solution_cutoff {q k : ℝ} (hq : 0 < q) (hk : 0 < k) (f c g d : ℝ) :
    11/10 ≤ risk f c g d q k ↔ k*q ≤ 10*f*(c*q+g*d) := by
  unfold risk
  field_simp
  constructor <;> intro he <;> linarith

theorem solution_identifiability {a : ℝ} (ha : 0 < a) (u v : ℝ) :
    fraction (a*u) (a*v) = fraction u v := by
  unfold fraction
  rw [← mul_add,mul_div_mul_left _ _ ha.ne']

theorem solution_inverse {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    fraction u v / (1-fraction u v) = u/v := by
  have h : 1-fraction u v = v/(u+v) := by unfold fraction; field_simp; ring
  rw [h]
  unfold fraction
  field_simp

theorem solution_table_disagreement :
    (1.07:ℝ) < 1.1 ∧ (1.1:ℝ) < 119/49 ∧ (2.35:ℝ) < 119/49 ∧
    (119:ℝ)/49 < 2.45 ∧ (47.8:ℝ)/23.1 > 2 := by norm_num

theorem solution_tabulated_time :
    (0.97:ℝ) ∉ Set.Icc (0.82:ℝ) 0.95 ∧
    ∀ u : ℝ, (0.97:ℝ) ∈ Set.Icc (0.82:ℝ) u ↔ 0.97 ≤ u := by
  norm_num [Set.mem_Icc]

end BioProblems.Proofs.TransporterIdentifiability
