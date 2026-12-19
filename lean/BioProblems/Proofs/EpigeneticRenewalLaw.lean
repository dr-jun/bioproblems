import BioProblems.Statements.EpigeneticRenewalLaw

open BioProblems.Statements.EpigeneticRenewalLaw

/- G0 cell cycle, epiphi, numerical scheme, kinetic and parameter tables
   https://arxiv.org/src/2309.07356 -/
namespace BioProblems.Proofs.EpigeneticRenewalLaw
noncomputable section

theorem solution_domain (a b v : ℝ) (ha : 0<a) (hb : 0≤b) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (h : a+4*b/5<1) : 0 < phi a b v ∧ phi a b v < 1 := by
  have hq : 0 < 1+4*v^2 := by positivity
  have h1 : v^2 ≤ 1 := by nlinarith [hv.1,hv.2]
  unfold phi
  refine ⟨by positivity,?_⟩
  have h2 : b*(4*v^2)/(1+4*v^2) ≤ 4*b/5 := by
    rw [div_le_iff₀ hq]
    nlinarith [mul_le_mul_of_nonneg_left h1 hb]
  linarith

theorem solution_boundary (a b : ℝ) : phi a b 1 = a+4*b/5 := by
  unfold phi
  ring

theorem solution_replacement (p q s : ℝ) (hp : 0 < p) (hq : 0 ≤ q) :
    1 < offspring p q s ↔ q < (2*s-1)*p := by
  have ht : 0 < p+q := by positivity
  unfold offspring
  rw [lt_div_iff₀ ht]
  constructor <;> intro h <;> linarith

theorem solution_pool (N s : ℝ) (h : 0 ≤ N) :
    0.01 < (2*s-1)*(0.04*200/(200+N)) ↔ N < 1600*s-1000 := by
  have hd : 0 < 200+N := by linarith
  rw [← mul_div_assoc, lt_div_iff₀ hd]
  constructor <;> intro he <;> linarith

theorem solution_cap : (15:ℕ) ≥ 15 ∧ ¬ (15:ℕ)>15 ∧
    (2:ℕ)^15 = 32768 ∧ (2:ℕ)^16 = 65536 := by norm_num

end
end BioProblems.Proofs.EpigeneticRenewalLaw
