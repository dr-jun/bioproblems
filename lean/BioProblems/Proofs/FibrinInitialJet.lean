import BioProblems.Statements.FibrinInitialJet
open BioProblems.Statements.FibrinInitialJet

namespace BioProblems.Proofs.FibrinInitialJet

/- PMC8237246, (1)–(20), parameter subset selection · https://pmc.ncbi.nlm.nih.gov/articles/PMC8237246/ -/
theorem solution_balance (u k a b c d : ℝ) :
    balances (k-a-c) (b+d) (-a+b-u+k) (-u) (u-k) (a-b-c+d) (c-d) := by
  constructor <;> ring

theorem solution_initial_loss (e t m : ℝ) (ht : 0 < t) (hm : 0 < m) :
    -(-e*t*m)/(t*m) = e := by field_simp

theorem solution_fourth_order (o a p m i t k b u d : ℝ)
    (ho : o=u*i*t) (ha : 2*a=k*o) (hp : 3*p=b*a*t) (hm : 4*m=d*p) :
    24*m=u*k*b*d*i*t^2 := by
  linear_combination 6*hm+2*d*hp+d*b*t*ha+d*b*t*k*ho

theorem solution_residual (r j c x : ℝ) :
    (r+j*x+c*x^2)^2 = r^2+2*r*j*x+(j^2+2*r*c)*x^2+2*j*c*x^3+c^2*x^4 := by ring

theorem solution_residual_counter : (1+(1:ℝ)^2)^2-1 ≠ (0:ℝ)^2*1^2 := by norm_num

end BioProblems.Proofs.FibrinInitialJet
