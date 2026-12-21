import BioProblems.Statements.LogisticBinUncertainty
open BioProblems.Statements.LogisticBinUncertainty

namespace BioProblems.Proofs.LogisticBinUncertainty

/- arXiv:2205.05189 · Direct estimation, tau-leaping-step, Error Analysis of the Direct Estimation Method, lines 891–1063 · https://arxiv.org/abs/2205.05189 -/
theorem solution_branches (p q u v : ℝ) (h : p-q=u-v) :
    noise p q=noise u v ↔ (p=u ∧ q=v) ∨ (p=1-v ∧ q=1-u) := by
  unfold noise
  constructor
  · intro e
    have f : (p-u)*(1-p-v)=0 := by
      linear_combination e/2 + ((1-p-q+u-v)/2)*h
    rcases mul_eq_zero.mp f with a|a
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> ring

theorem solution_small (p q u v : ℝ) (h : p-q=u-v)
    (e : noise p q=noise u v) (a : p+q ≤ 1) (b : u+v ≤ 1) : p=u ∧ q=v := by
  rcases (solution_branches p q u v h).mp e with z|⟨j,k⟩
  · exact z
  · constructor <;> linarith

theorem solution_covariance (a b c t : ℝ) (ht : t ≠ 0) :
    (a+b+2*c)/(4*t^2)-(a+b-2*c)/(4*t^2)=c/t^2 := by
  field_simp
  ring

theorem solution_unequal :
    ((1:ℝ)/4*(1-1/4)*(1-2*(1/4))/2)=3/64 ∧ (3:ℝ)/64 ≠ 0 := by norm_num

theorem solution_half_sum (b d t : ℝ) (ht : t ≠ 0) :
    ((b+d)*t+(b-d)*t)/(2*t)=b ∧ ((b+d)*t-(b-d)*t)/(2*t)=d := by
  constructor <;> field_simp <;> ring

theorem solution_third_moment (a b d : ℝ) :
    ((a+d)^3+3*(a+d)*(b+d) + ((a-d)^3+3*(a-d)*(b-d)))/2
    -3*a*((a+d)^2+b+d+((a-d)^2+b-d))/2+2*a^3=3*d^2 := by ring

theorem solution_sample_moments (n m₂ m₃ m₄ : ℝ) (hn : 1 < n) :
    let W₂ := n*m₄+n*(n-1)*m₂^2
    let U₄ := n*m₄+3*n*(n-1)*m₂^2
    let UW := n*m₃
    (W₂-2*W₂/n+U₄/n^2)/(n-1)^2-m₂^2 =
      (m₄-(n-3)/(n-1)*m₂^2)/n ∧
    (UW-UW/n)/(n*(n-1))=m₃/n := by
  have hp : 0 < n := by linarith
  have hg : 0 < n-1 := by linarith
  dsimp
  constructor <;> field_simp
  ring

theorem solution_variance_counter (m₂ m₄ : ℝ) :
    (m₄+m₂^2+m₂+2*(3/32))/8 ≠ (m₄+m₂^2+m₂-2*(3/32))/8 := by
  intro h
  linarith

end BioProblems.Proofs.LogisticBinUncertainty
