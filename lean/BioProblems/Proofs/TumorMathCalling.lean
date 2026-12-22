import BioProblems.Statements.TumorMathCalling

namespace BioProblems.Proofs.TumorMathCalling

/- PMC6065409 · Methods Eqs. (1)–(3),(8)–(10), Figs. 3 and 5 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6065409/ -/
open BioProblems.Statements.TumorMathCalling

theorem solution_median (v u : ℝ) (hu : 0 < u) (hv : u < v) :
    cdfPart v u (v*u/(v-u)) = 1/2 := by
  have hp : 0 < v := by linarith
  have hd : 0 < v-u := by linarith
  unfold cdfPart
  field_simp
  ring

theorem solution_interval (v u c d : ℝ) (hd : 0 ≤ d) (hc : d < c) :
    cdfPart v u (c+d)-cdfPart v u (c-d)=v*d/(c^2-d^2) := by
  have hp : 0 < c+d := by linarith
  have hm : 0 < c-d := by linarith
  unfold cdfPart
  rw [sq_sub_sq]
  field_simp
  ring

theorem solution_switch (j u : ℝ) (hj : 0 < j) (hu : 0 < u) (hl : u < 1/2) :
    let c := (j+1/2)*u/(j+u)
    let v := 2*(j+1/2)*u/(1-2*u)
    c-1/4-v*(1-2*c) = -(8*u*j^2+j-u)/(4*(j+u)) := by
  have hh : 0 < 1-2*u := by linarith
  dsimp
  field_simp
  ring

theorem solution_emd_counter : printed 1 (-1) = 3 ∧ transport 1 (-1) = 1 := by
  norm_num [printed, transport]

theorem solution_cut_minimum (x y u v : ℝ) (h : u=x) (k : v-u=y) :
    |u|+|v|=transport x y := by
  rw [h, show v=x+y by linarith]
  rfl

theorem solution_significance : ¬ ((7:ℝ)/100 < 5/100) := by norm_num

theorem solution_upper_mad (c d v : ℝ) (hc : 0 < c) (hv : 0 < v) (hd : 0 ≤ d)
    (hu : d < c) : v*d/(c^2-d^2)=1/2 ↔ d=Real.sqrt (v^2+c^2)-v := by
  have hp : 0 < c^2-d^2 := by nlinarith
  have hh : 0 ≤ v^2+c^2 := by positivity
  rw [div_eq_iff hp.ne', eq_sub_iff_add_eq]
  have hs := Real.sq_sqrt hh
  have hn := Real.sqrt_nonneg (v^2+c^2)
  constructor
  · intro h
    nlinarith [sq_nonneg (d+v-Real.sqrt (v^2+c^2))]
  · intro h
    rw [← h] at hs
    nlinarith

end BioProblems.Proofs.TumorMathCalling
