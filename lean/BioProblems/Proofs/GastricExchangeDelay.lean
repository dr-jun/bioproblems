import BioProblems.Statements.GastricExchangeDelay

open BioProblems.Statements.GastricExchangeDelay

/- Fig. 2, Eqs. (1)–(9), fitted rates and response profile
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4709389.1/PMC4709389.1.xml -/
namespace BioProblems.Proofs.GastricExchangeDelay
noncomputable section

theorem solution_balance (k l X Y : ℝ) :
    raw k l X Y=(l-k)*Y ∧ corrected k l X Y=0 := by
  unfold raw corrected exchange
  constructor <;> ring
theorem solution_fitted : raw (32/1000000) (485/100000000) 1 1 = -(2715/100000000) := by
  norm_num [raw,exchange]
theorem solution_storage (k l X Y : ℝ) (hl : 0<l) (h : k*X=l*Y) : Y=k*X/l := by
  rw [eq_div_iff hl.ne']
  nlinarith
theorem solution_invert (b k l B K L q : ℝ) (hb : 0<b) (hk : 0<k)
    (h : b=B) (h₂ : q*b-b*k=q*B-B*K)
    (h₃ : b*k*(k+l-q)=B*K*(K+L-q)) : b=B ∧ k=K ∧ l=L := by
  subst B
  have e : k=K := mul_left_cancel₀ hb.ne' (by linarith : b*k=b*K)
  subst K
  have j := mul_left_cancel₀ (mul_pos hb hk).ne' h₃
  exact ⟨rfl,rfl,by linarith⟩
theorem solution_mean (q b k l : ℝ) : (q+b)*(k+l)+l*b-(l*b+q*(k+l))=b*(k+l) := by
  ring
theorem solution_response (R I C a : ℝ) (hI : 0<I) (hC : 0<C) (ha : 0<a) (hR : 0<R) :
    0 < a*R-a*(I/(I+C))*R := by
  have h : I/(I+C)<1 := (div_lt_one (by positivity : 0<I+C)).mpr (by linarith)
  exact sub_pos.mpr (mul_lt_mul_of_pos_right (mul_lt_of_lt_one_right ha h) hR)

end
end BioProblems.Proofs.GastricExchangeDelay
