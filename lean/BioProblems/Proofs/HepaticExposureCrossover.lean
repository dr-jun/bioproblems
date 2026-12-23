import BioProblems.Statements.HepaticExposureCrossover
open BioProblems.Statements.HepaticExposureCrossover

namespace BioProblems.Proofs.HepaticExposureCrossover

/- PMC6182466 · Mechanistic Information (1)–(6), (9), Table 3, Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6182466/ -/
theorem solution_exposure (D Q K f : ℝ) (hq : 0 < Q) (hk : 0 < K) (hf : 0 < f) :
    auc D Q K f = D/Q+D/(K*f) ∧ f*auc D Q K f = D*f/Q+D/K := by
  have hp : 0 < Q+K*f := by positivity
  unfold auc
  constructor <;> field_simp <;> ring

theorem solution_flip (D Q R K f g : ℝ) (hd : 0 < D) (hq : 0 < Q) (hr : 0 < R)
    (hk : 0 < K) (hf : 0 < f) (hg : 0 < g) :
    (f*auc D Q K f < g*auc D R K g ↔ f*R < g*Q) := by
  rw [(solution_exposure D Q K f hq hk hf).2, (solution_exposure D R K g hr hk hg).2,
      add_lt_add_iff_right, div_lt_div_iff₀ hq hr, mul_assoc, mul_assoc, mul_lt_mul_iff_right₀ hd]

theorem solution_gestation (x y : ℝ) (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 40) :
    0 < plasma x ∧ plasma x < plasma y ∧ plasma y < 1 ∧
    0 < protein y ∧ protein y < protein x := by
  have hs : x^2 ≤ y^2 := by nlinarith
  have hm : y^2 ≤ 1600 := by nlinarith
  unfold plasma protein
  refine ⟨?_,?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg x]

theorem solution_joint_example :
    auc 1 2 1 (1/2) < auc 1 1 1 (1/5) ∧
    1/5*auc 1 1 1 (1/5) < 1/2*auc 1 2 1 (1/2) := by norm_num [auc]

end BioProblems.Proofs.HepaticExposureCrossover
