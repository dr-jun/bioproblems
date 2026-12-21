import BioProblems.Statements.FateBarcodeBias
open BioProblems.Statements.FateBarcodeBias

namespace BioProblems.Proofs.FateBarcodeBias

/- PMC9708097, STAR Methods, count graph process 2, split, stochastic coal and stochastic asymm coal · https://doi.org/10.1016/j.cell.2022.10.028 -/
theorem solution_bias (a b c : ℝ) (h : a+b+c=1) :
    (2*a+c)+(2*b+c) ≠ 1 ∧ (2*a+c)/2+(2*b+c)/2=1 := by
  constructor <;> linarith

theorem solution_fiber (a b c x y z : ℕ) : marg a b c = marg x y z ↔
    a+b+c=x+y+z ∧ 2*a+c=2*x+z := by
  simp [marg]
  omega

theorem solution_asym_range (n j c : ℕ) :
    (∃ a b : ℕ, a ≥ 4 ∧ b ≥ 4 ∧ a+b+c=n ∧ 2*a+c=j) ↔
    8+c ≤ j ∧ j+c+8 ≤ 2*n ∧ j%2=c%2 := by
  constructor
  · rintro ⟨a,b,h,k,l,m⟩; omega
  rintro ⟨h,k,l⟩
  exact ⟨(j-c)/2,n-(j-c)/2-c,by omega,by omega,by omega,by omega⟩

/-- A remainder allocation can miss the first minimum, even if their sum fits. -/
theorem solution_split_counter : 12 - (4+6 : ℕ) < 4 ∧ (4+4+4 : ℕ)=12 := by decide

theorem solution_split_repair (a b c n i j k : ℕ) (h : a+b+c ≤ n)
    (e : i+j+k=n-(a+b+c)) :
    a+i ≥ a ∧ b+j ≥ b ∧ c+k ≥ c ∧ (a+i)+(b+j)+(c+k)=n := by omega

theorem solution_sister_pair (n k z : ℕ) :
    (∃ one none : ℕ, z+one+none=n ∧ 2*z+one=k) ↔
    k ≤ n+z ∧ 2*z ≤ k := by
  constructor
  · rintro ⟨one,none,h,g⟩; omega
  rintro ⟨h,g⟩
  exact ⟨k-2*z,n+z-k,by omega,by omega⟩

end BioProblems.Proofs.FateBarcodeBias
