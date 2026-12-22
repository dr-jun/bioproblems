import BioProblems.Statements.ProstateInstrumentStrata
open BioProblems.Statements.ProstateInstrumentStrata

namespace BioProblems.Proofs.ProstateInstrumentStrata

/- PMC3361681 · Statistical Analyses, latent probit equations, Tables 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3361681/ -/
theorem solution_local (a c n u v x y : ℝ) (hc : 0 < c) :
    ((a*u+c*y+n*v) - (a*u+c*x+n*v)) / ((a+c)-a) = y-x := by
  rw [show a+c-a=c by ring, div_eq_iff hc.ne']
  ring

theorem solution_sharp (a n d u v z : ℝ) (ha : 0 ≤ a) (hn : 0 ≤ n) :
    (∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ pop a n d u v x y = z) ↔
    d+a*(u-1)-n*v ≤ z ∧ z ≤ d+a*u+n*(1-v) := by
  constructor
  · rintro ⟨x,y,hx,hx',hy,hy',rfl⟩
    unfold pop
    constructor <;> nlinarith [mul_nonneg ha hx, mul_nonneg hn hy,
      mul_le_mul_of_nonneg_left hx' ha, mul_le_mul_of_nonneg_left hy' hn]
  · rintro ⟨l,h⟩
    by_cases e : a+n=0
    · refine ⟨1,0,by norm_num,by norm_num,le_rfl,by norm_num,?_⟩
      unfold pop
      linarith
    · have pos : 0 < a+n := lt_of_le_of_ne (add_nonneg ha hn) (Ne.symm e)
      let t := (z-(d+a*(u-1)-n*v))/(a+n)
      have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr l) pos.le
      have ht' : t ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
      refine ⟨1-t,t,by linarith,by linarith,ht,ht',?_⟩
      unfold pop
      dsimp [t]
      field_simp
      ring

theorem solution_nonidentification :
    pop (1/4) (1/4) 0 (1/2) (1/2) 1 0 = -(1/4) ∧
    pop (1/4) (1/4) 0 (1/2) (1/2) 0 1 = 1/4 := by
  norm_num [pop]

theorem solution_interval :
    ¬ ((1.08:ℝ) ≤ 1.11 ∧ (1.11:ℝ) ≤ 0.13) ∧
    ((1.08:ℝ) ≤ 1.11 ∧ (1.11:ℝ) ≤ 1.13) := by norm_num

end BioProblems.Proofs.ProstateInstrumentStrata
