import BioProblems.Statements.EpithelialStateRecovery
open BioProblems.Statements.EpithelialStateRecovery

namespace BioProblems.Proofs.EpithelialStateRecovery

/- PMC6545815 · Eqs. (1)–(12), resting and migrating populations, viscoelastic response · https://pmc.ncbi.nlm.nih.gov/articles/PMC6545815/ -/
theorem solution_boundary (a b c d : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ discrimin a b c d ∧
    (discrimin a b c d = 0 ↔ a+b=c+d ∧ b*c=0) := by
  have h : discrimin a b c d = (a+b-c-d)^2+4*(b*c) := by unfold discrimin prodRate; ring
  rw [h]
  have hp := mul_nonneg hb hc
  refine ⟨by positivity,?_⟩
  constructor
  · intro hh
    have he : b*c=0 := by nlinarith [sq_nonneg (a+b-c-d)]
    exact ⟨by nlinarith [sq_nonneg (a+b-c-d)],he⟩
  · rintro ⟨hh, he⟩
    rw [show a+b-c-d=0 by linarith,he]; norm_num
theorem solution_printed :
    prodRate 1 1 1 1 ^ 2 - 4*(1+1+1+1) < 0 ∧
    discrimin 1 1 1 1 = 4 ∧
    1-2*(2+1)/prodRate 2 1 1 1 + 2*(1+1)/prodRate 2 1 1 1 = 3/5 := by
  norm_num [prodRate,discrimin]
theorem solution_stationary (a b c d r s p : ℝ)
    (hm : r+s+p=1) (h1 : a*r=b*s) (h2 : c*s=d*p) :
    prodRate a b c d*r=b*d ∧ prodRate a b c d*s=a*d ∧ prodRate a b c d*p=a*c := by
  unfold prodRate
  refine ⟨?_,?_,?_⟩
  · linear_combination b*d*hm + (c+d)*h1 + b*h2
  · linear_combination a*d*hm - d*h1 + a*h2
  · linear_combination a*c*hm - c*h1 - (a+b)*h2
theorem solution_partition (a b c d : ℝ) (h : 0 < prodRate a b c d) :
    1 - a*(c+d)/prodRate a b c d = b*d/prodRate a b c d := by
  field_simp
  unfold prodRate
  ring
theorem solution_ratio (c d s p : ℝ) (hd : 0 < d) (hs : 0 < s) (h : c*s=d*p) :
    p/s = c/d := by
  rw [div_eq_div_iff hs.ne' hd.ne']
  linarith
theorem solution_ratio_mismatch : (1:ℝ)/2 ≠ 1 := by norm_num
theorem solution_constant_offset (a b c d m n : ℝ)
    (hp : 0 < prodRate a b c d)
    (h : m+n = a*(c+d)/prodRate a b c d) :
    (1-a*(a+c)/prodRate a b c d)+m+n-1=a*(d-a)/prodRate a b c d := by
  rw [add_assoc _ m n,h]
  field_simp; ring
theorem solution_unique_modes (s p x y : ℝ) (hs : x+y=s) (hp : x*y=p)
    (hd : 0 < s^2-4*p) : x ≠ y := by
  rintro rfl
  rw [← hs,← hp] at hd
  nlinarith

end BioProblems.Proofs.EpithelialStateRecovery
