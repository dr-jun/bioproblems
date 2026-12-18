import BioProblems.Statements.MonocyteDoubleZero

open BioProblems.Statements.MonocyteDoubleZero

namespace BioProblems.Proofs.MonocyteDoubleZero

noncomputable section

open Matrix

theorem solution_elimination : TargetElimination := by
  intro r b g a L β v ρ η w C T M hc hh hd
  have em : ρ-η*M-w*C*M = 0 ↔ M = ρ/(η+w*C) := by
    rw [eq_div_iff hh.ne']
    constructor <;> intro h <;> linarith
  rw [steady, em]
  have et (hm : M = ρ/(η+w*C)) :
      L*C+β*M*T-v*T = 0 ↔ T = L*(η+w*C)*C/(v*(η+w*C)-β*ρ) := by
    have e : M*(η+w*C) = ρ := (eq_div_iff hh.ne').mp hm
    rw [eq_div_iff hd.ne', ← mul_eq_zero_iff_right hh.ne']
    have e' : β*T*(M*(η+w*C)) = β*T*ρ := by rw [e]
    constructor <;> intro h <;> linarith only [h,e']
  have eq (ht : T = L*(η+w*C)*C/(v*(η+w*C)-β*ρ)) :
      r*C*(1-b*C)*(C-g)-a*C*T = 0 ↔ Q r b g a L β v ρ η w C = 0 := by
    have e := (eq_div_iff hd.ne').mp ht
    have k : (r*C*(1-b*C)*(C-g)-a*C*T)*(v*(η+w*C)-β*ρ) = C*Q r b g a L β v ρ η w C := by
      unfold Q
      linear_combination -a*C*e
    rw [← mul_eq_zero_iff_right hd.ne', k, mul_eq_zero_iff_left hc.ne']
  constructor
  · rintro ⟨h₁,h₂,hm⟩
    have ht := (et hm).mp h₂
    exact ⟨hm,ht,(eq ht).mp h₁⟩
  · rintro ⟨hm,ht,hq⟩
    exact ⟨(eq ht).mpr hq,(et hm).mpr ht,hm⟩

theorem solution_double : TargetDouble := by
  intro d m t
  unfold cubic
  constructor
  · rintro ⟨c,h⟩
    constructor <;> linarith [h 0,h 1,h (-1)]
  · rintro ⟨rfl,rfl⟩
    exact ⟨t,fun s => by ring⟩

theorem solution_trace_witness :
    exampleJ.trace = -1 ∧ exampleJ.det = 0 ∧
    (∀ s : ℝ, (s • (1 : Matrix (Fin 3) (Fin 3) ℝ) - exampleJ).det = s^2*(s+1)) := by
  refine ⟨?_,?_,?_⟩
  · norm_num [exampleJ,monoJac,Matrix.trace,Matrix.diag,Fin.sum_univ_succ]
  · simp [exampleJ,monoJac,Matrix.det_fin_three]
    norm_num
  · intro s
    simp [exampleJ,monoJac,Matrix.det_fin_three]
    norm_num
    ring

end

end BioProblems.Proofs.MonocyteDoubleZero
