import BioProblems.Statements.WipSilencingSwitch
open BioProblems.Statements.WipSilencingSwitch

namespace BioProblems.Proofs.WipSilencingSwitch

/- PMC4986247, Additional file 1 (9),(10),(25)–(28), cell fate decision · https://pmc.ncbi.nlm.nih.gov/articles/PMC4986247/ -/
theorem solution_Wip_inhibits (a c n w v : ℝ) (hc : 0 < c) (hn : 0 < n)
    (hw : 0 ≤ w) (hv : w < v) : rate a c n v < rate a c n w := by
  have : 0 < v := hw.trans_lt hv
  unfold rate
  gcongr

theorem solution_switch (a b : ℝ) :
    -2*a*b^2+b*(2*a*b)=0 ∧ 2*a*b^2-(a+b)*(2*a*b)+2*b*a^2=0 ∧
    a*(2*a*b)-2*b*a^2=0 ∧ b^2+2*a*b+a^2=(a+b)^2 := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem solution_filtered_mean (a b d s y g : ℝ) (ha : 0 < a+b) (hd : 0 < d)
    (hg : (a+b)*g = 2*a) (hy : d*y=s*g) : y=2*s*a/((a+b)*d) := by
  rw [eq_div_iff (mul_pos ha hd).ne']
  linear_combination (a+b)*hy+s*hg

theorem solution_decay (d b y : ℝ) (hb : 0 < b) (hy : 0 < y) : d*y < (d+b)*y :=
  mul_lt_mul_of_pos_right (by linarith) hy

theorem solution_chK2_counter : (1:ℝ)/(1+1) ≠ 1/(1+2) ∧
    (1:ℝ)/(1+2) < 1/(1+1) := by norm_num

theorem solution_chK2_corrected (h p q : ℝ) (hh : 0 < h) (hp : 0 ≤ p) (hq : p < q) :
    h/(h+q) < h/(h+p) := by
  have : 0 < q := hp.trans_lt hq
  gcongr

end BioProblems.Proofs.WipSilencingSwitch
