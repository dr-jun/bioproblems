import Mathlib

/- TrackBNine · Eqs. (9)–(12), (18)–(19), (23), Theorems 4 and 8, conjectures after Figs. 6–8
   https://pmc-oa-opendata.s3.amazonaws.com/PMC4871966.1/PMC4871966.1.xml -/
namespace BioProblems.Statements.DelayedTumourPeriod
noncomputable section

def law (F : ℝ → ℝ) (a : ℝ) : Prop :=
  F 0 = 0 ∧ StrictMonoOn F (Set.Ici 0) ∧
  (∀ x : ℝ, 0 < x → F x < a*x) ∧
  (∀ x c : ℝ, 0 < x → 1 < c → F (c*x) < c*F x)

def rhs (F : ℝ → ℝ) (g x y : ℝ) := F y-g*x

def sample (x : ℝ) := x/(1+x)

theorem nonvacuous : law sample 1 ∧ rhs sample 2 0 1 = 1/2 := by
  refine ⟨⟨by norm_num [sample],?_,?_,?_⟩,by norm_num [rhs,sample]⟩
  · intro x hx y hy h
    change 0 ≤ x at hx
    change 0 ≤ y at hy
    unfold sample
    rw [div_lt_div_iff₀ (by linarith : 0 < 1+x) (by linarith : 0 < 1+y)]
    linarith
  · intro x hx
    unfold sample
    rw [div_lt_iff₀ (by positivity : 0 < 1+x)]
    nlinarith
  · intro x c hx hc
    have hp : 0 < c := by linarith
    unfold sample
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_left (by positivity) (by positivity) (by nlinarith)

end
end BioProblems.Statements.DelayedTumourPeriod
