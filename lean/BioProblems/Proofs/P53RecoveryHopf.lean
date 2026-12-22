import BioProblems.Statements.P53RecoveryHopf

namespace BioProblems.Proofs.P53RecoveryHopf

/- PMC8687347 · Table 1, Eqs. (1)–(15), Figs. 11–13, Hopf bifurcation · https://pmc.ncbi.nlm.nih.gov/articles/PMC8687347/ -/
open BioProblems.Statements.P53RecoveryHopf

theorem solution_balances (p r m c g : ℝ) :
    (1000-p/10-5000*p*m+(7200+g)*c)+(5000*p*m-(7211+g)*c)
        =1000-p/10-11*c ∧
    (7*r/5-5000*p*m+7211*c-g*m)+(5000*p*m-(7211+g)*c)
        =7*r/5-g*(m+c) := by constructor <;> ring

theorem solution_wrong_point : 0 < steady (19648/1000) (25815/100000) ∧
    (5000:ℝ)*(19649/1000)*(6476/1000) < 7211*(9072/100) := by norm_num [steady]

theorem solution_transcription :
    (3:ℝ)/100*(64017/1000)^2 < 3/5*(211359/1000) := by norm_num

theorem solution_factor (a b c d x : ℝ) (ha : 0 < a) (h : delta3 a b c d = 0) :
    x^4+a*x^3+b*x^2+c*x+d =
    (x^2+c/a)*(x^2+a*x+(b-c/a)) := by
  unfold delta3 at h
  field_simp
  linear_combination -h

theorem solution_positive_rest (a b c d : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hd : 0 < d) (h : delta3 a b c d = 0) : 0 < b-c/a := by
  unfold delta3 at h
  rw [sub_pos, div_lt_iff₀ ha]
  nlinarith [mul_pos (sq_pos_of_pos ha) hd,
    show a*b*c-c^2=(a*b-c)*c by ring]

theorem solution_error_sign (A B n : ℝ) :
    change A B n = -(A-B*n) := by unfold change; ring

theorem solution_regularized (A B e : ℝ) (h : B+e ≠ 0) :
    change A B (A/(B+e)) = -e*A/(B+e) := by
  unfold change; field_simp; ring

theorem solution_sign_counter : change (-1) 1 ((-1)/(1+1)) = 1/2 ∧
    change 0 2 (0/(2+1)) = 0 := by norm_num [change]

theorem solution_decrease (A B e : ℝ) (h : B ≠ 0) :
    change A B ((A-e)/B) = -e := by unfold change; field_simp; ring

theorem solution_sink_balance (f c p m : ℝ) :
    (f-5000*p*m+7211*c)+(5000*p*m-7211*c)=f := by ring

theorem solution_missing_complex : (7211:ℝ)*1 ≠ 7211*2*1 := by norm_num

theorem solution_only_one (p q g : ℝ) (hg : 0 < g) (hp : 0 < p) (hq : p < q)
    (he : steady p g = 0) :
    0 < steady q g := by
  let C : ℝ := 7211+g
  have hc : 0 < C := by unfold C; positivity
  have hl : 0 < q^2*(C+5000*p)-p^2*(C+5000*q) := by
    rw [show q^2*(C+5000*p)-p^2*(C+5000*q) =
        (q-p)*(C*(q+p)+5000*p*q) by ring]
    have hh : 0 < q-p := by linarith
    have hn := hp.trans hq
    positivity
  have hh : 0 < q^3*(C+5000*p)-p^3*(C+5000*q) := by
    nlinarith [mul_pos hp hl, mul_pos (show 0 < q-p by linarith)
      (mul_pos (sq_pos_of_pos (hp.trans hq)) (by positivity : 0 < C+5000*p))]
  have hz : 0 < steady q g*(C+5000*p)-steady p g*(C+5000*q) := by
    have hi : 0 < (q-p)*g*(C+5000*p)*(C+5000*q) := by
      have hn := hp.trans hq
      have hqp : 0 < q-p := by linarith
      positivity
    unfold steady
    unfold C at *
    linarith only [hh,hi]
  rw [he,zero_mul,sub_zero] at hz
  exact pos_of_mul_pos_left hz (by positivity)

end BioProblems.Proofs.P53RecoveryHopf
