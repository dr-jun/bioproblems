import BioProblems.Statements.PhenotypeLimitSupport

open BioProblems.Statements.PhenotypeLimitSupport

/- Asymptotic analysis, H4, H3, H2 and H2-tilde, thm_pricnipal, thm_secondary, conclusions
   https://arxiv.org/src/2301.05473 -/
namespace BioProblems.Proofs.PhenotypeLimitSupport
noncomputable section

theorem solution_balance (k w R p : ℝ) (hk : 0<k) (hp : 0<p) :
    p*(w*R-k*p)=0 ↔ p=w*R/k := by
  rw [mul_eq_zero,or_iff_right hp.ne',eq_div_iff hk.ne']
  constructor <;> intro h <;> linarith

theorem solution_gap (r d m R L : ℝ) (hd : 0<d) :
    fitness r d m R L ≤ 0 ↔ (r-m*L)/d ≤ R := by
  unfold fitness
  rw [div_le_iff₀ hd]
  constructor <;> intro h <;> linarith

theorem solution_peak (t c R L x : ℝ) (hc : 0<c) (hx : 0<x) :
    fitness (1+t-c*x) 1 t R L < fitness (1+t) 1 t R L := by
  unfold fitness
  nlinarith [mul_pos hc hx]

theorem solution_zero_impossible (r d m R L : ℝ) (_hr : 0<r)
    (hd : d*R<r/4) (hm : m*L<r/4) : r/2 < fitness r d m R L := by
  unfold fitness
  linarith

theorem solution_hopf (m z : ℝ) :
    cubic 4 z=(z+3)*(z^2+1) ∧ 3*(3-m/2)-(1+m/2)=8-2*m ∧
    ((1:ℝ)/10)>0 ∧ ((-9:ℝ)/52)<0 := by
  exact ⟨by unfold cubic; ring,by ring,by norm_num,by norm_num⟩

theorem solution_concentration (e x t : ℝ) (he : 0<e) (hx : 0<x) (ht : 0<t) :
    Real.exp (-e*x*t) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos he) hx) ht

end
end BioProblems.Proofs.PhenotypeLimitSupport
