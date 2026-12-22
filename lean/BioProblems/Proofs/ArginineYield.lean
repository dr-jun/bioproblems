import BioProblems.Statements.ArginineYield

namespace BioProblems.Proofs.ArginineYield
open BioProblems.Statements.ArginineYield

theorem solution_baseline (a b c d f g : ℝ) :
    g+f*d*b-c*a=0 ↔ g=restored a c (d*b) f := by
  unfold restored
  constructor <;> intro h <;> linarith

theorem solution_balances (a b c d f x y u v : ℝ)
    (h : a-c*x-u=0) (hg : u=0) (i : b+f*c*x-d*y-v=0) (ig : v=0)
    (hc : 0 < c) (hd : 0 < d) :
    x=a/c ∧ y=(b+f*a)/d := by
  have h0 : c*x=a := by linarith
  rw [eq_div_iff hc.ne',eq_div_iff hd.ne']
  exact ⟨by linarith,by linarith [congrArg (fun z => f*z) h0]⟩

theorem solution_iv (a b c f : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (f*a/c)/(b/c)*(b/a)=f := by field_simp

theorem solution_equivalence (u k a b : ℝ) (hk : 0 < k) :
    (a*k)*(b/k)*u = a*b*u := by field_simp

theorem solution_interval (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hb' : 0 ≤ b) :
    0 ≤ a*b ∧ a*b ≤ a := ⟨mul_nonneg ha hb',mul_le_of_le_one_right ha hb⟩

theorem solution_threshold :
    ∀ f : ℝ, 0.809 ≤ f → 0.526 < f*0.822 := by intro f hf; linarith

end BioProblems.Proofs.ArginineYield
