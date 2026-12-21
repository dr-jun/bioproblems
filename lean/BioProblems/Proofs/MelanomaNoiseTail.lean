import BioProblems.Statements.MelanomaNoiseTail
open BioProblems.Statements.MelanomaNoiseTail

namespace BioProblems.Proofs.MelanomaNoiseTail

/- eqn: rhat, eqn: phat, eqn: pi, eqn: <r^2>, eqn: L1, phenotype effective and gaussian · https://arxiv.org/abs/2607.11820 -/
theorem solution_zero_counter : drift 1 2 1 0 ≠ (1:ℝ)*(2-1) := by norm_num [drift]
theorem solution_linear (g p x u v : ℝ) :
    drift g p x (u+v)=drift g p x u+drift g p x v := by unfold drift; ring
theorem solution_tail_counter : (2:ℝ)<5/2 ∧ ¬ ((2:ℝ)-5/2 < -1) := by norm_num
theorem solution_tail (q : ℝ) : 2-q < -1 ↔ 3<q := by
  constructor <;> intro h <;> linarith
theorem solution_second (a b v : ℝ) (ha : 0<a) (hb : 0<b) :
    b*v/(a+b)*(1/a+1/b)=v/a := by
  field_simp
  ring
theorem solution_variance (b a x : ℝ) (ha : 0<a) (hb : 0<b)
    (hx : 0≤x) (h : (b-1)*x=b*a^2) : 1<b := by
  by_contra! hn
  have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) hx
  linarith [mul_pos hb (sq_pos_of_pos ha)]

end BioProblems.Proofs.MelanomaNoiseTail
