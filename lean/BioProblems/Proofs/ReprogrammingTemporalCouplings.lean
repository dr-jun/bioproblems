import BioProblems.Statements.ReprogrammingTemporalCouplings
open BioProblems.Statements.ReprogrammingTemporalCouplings

namespace BioProblems.Proofs.ReprogrammingTemporalCouplings

/- PMC6402800, STAR Methods, Estimating growth and death rates and computing transport maps, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6402800/ -/
theorem solution_rate (b d : ℝ) (hb : b ≤ 17/10) (hd : 3/10 ≤ d) :
    b-d ≤ 7/5 := by linarith

theorem solution_counter (t : ℝ) :
    cellMean 1 (17/10) (17/10) t=1 ∧ cellMean 1 (17/10) (17/10) t ≠ 2 := by
  norm_num [cellMean]

theorem solution_double (n b d : ℝ) (h : d<b) :
    cellMean n b d (Real.log 2/(b-d))=2*n := by
  unfold cellMean
  rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne',Real.exp_log (by norm_num : (0:ℝ)<2),mul_comm]

theorem solution_no_doubling (n b d t : ℝ) (hn : 0<n) (h : b ≤ d) (ht : 0 ≤ t) :
    cellMean n b d t < 2*n := by
  have h1 : Real.exp ((b-d)*t)  ≤  1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht)
  unfold cellMean
  nlinarith [mul_le_mul_of_nonneg_left h1 hn.le]

theorem solution_same_net (n b d t s : ℝ) :
    cellMean n (b+s) (d+s) t=cellMean n b d t := by
  unfold cellMean
  rw [add_sub_add_right_eq_sub]

theorem solution_all_couplings (p q z : ℝ) :
    0 ≤ z ∧ 0 ≤ p-z ∧ 0 ≤ q-z ∧ 0 ≤ 1-p-q+z ↔ max 0 (p+q-1) ≤ z ∧ z ≤ min p q := by
  rw [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨hz,hp,hq,h1⟩
    exact ⟨⟨hz,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨hz,h⟩,hp,hq⟩
    exact ⟨hz,by linarith,by linarith,by linarith⟩

theorem solution_coupling_cost (p q z a b c d : ℝ) :
    z*a+(p-z)*b+(q-z)*c+(1-p-q+z)*d=p*b+q*c+(1-p-q)*d+z*(a-b-c+d) := by ring

theorem solution_composition (a b c d : ℝ) :
    (a*c+(1-a)*d)-(b*c+(1-b)*d)=(a-b)*(c-d) := by ring

theorem solution_growth_clock (b d z : ℝ) (hb : b ≤ 17/10) (hd : 3/10 ≤ d)
    (hg : d<b) (hz : 6931/10000 < z) : 11.88 < 24*z/(b-d) := by
  rw [lt_div_iff₀ (sub_pos.mpr hg)]
  linarith

theorem solution_null_couplings :
    (0:ℝ)≤1/2 ∧ 0+1/2=1/2 ∧ (1/2:ℝ)+0=1/2 ∧
    (0:ℝ)*2+(1/2)*2+(1/2)*2+0*2=1/2*2+0*2+0*2+1/2*2 := by norm_num

end BioProblems.Proofs.ReprogrammingTemporalCouplings
