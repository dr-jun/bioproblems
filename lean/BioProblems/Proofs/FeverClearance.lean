import BioProblems.Statements.FeverClearance

namespace BioProblems.Proofs.FeverClearance
open BioProblems.Statements.FeverClearance

theorem solution_exposure (c D t u : ℝ) (hc : 0 < c) (hd : 0 < D)
    (ht : t < 38) (hu : 38 ≤ u) :
    (D/feverCL c u)/(D/feverCL c t)=100/127 := by
  simp only [feverCL,if_pos ht,if_neg (not_lt.mpr hu)]
  field_simp
  ring

theorem solution_mass (d c x y : ℝ) (hc : 0 < c)
    (h : d-c*x-y=0) (g : y=0) : x=d/c := by
  rw [eq_div_iff hc.ne']
  linarith

theorem solution_turnover (x y : ℝ) (hy : y < 1)
    (h : x ≤ y) : 0 < 2.17*(1-x) - 0.423*3.4*(1-y) := by linarith

theorem solution_maturation_low (x y : ℝ) (hy : 0 ≤ y)
    (hx : x ≤ 1/3) : 0 < 2.17*(1-x)-0.423*3.4*(1-y) := by linarith

theorem solution_ofv :
    (888.302:ℝ)-883.442=4.860 ∧ (888.302:ℝ)-883.442 ≠ -15.962 ∧
    (∀ z : ℝ, z-883.442= -15.962 ↔ z=867.480) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro z
  constructor <;> intro h <;> linarith

theorem solution_ranking (x y : ℝ) (t : ℝ) (ht : 38 ≤ t) :
    feverCL x t < y ↔ x < y/1.27 := by
  rw [feverCL,if_neg (not_lt.mpr ht),lt_div_iff₀ (by norm_num : (0:ℝ)<1.27),mul_comm]

theorem solution_maturation_mid (x y : ℝ) (hx : x ≤ 0.5) (hy : 0.25 ≤ y) :
    0 < 2.17*(1-x)-0.423*3.4*(1-y) := by linarith

theorem solution_cutoff :
    (2:ℕ)^100 * 350^217 < 491^217 ∧ (477:ℕ)^17 < 3^5 * 350^17 := by norm_num

end BioProblems.Proofs.FeverClearance
