import BioProblems.Statements.TumourPassageAmbiguity
open BioProblems.Statements.TumourPassageAmbiguity

namespace BioProblems.Proofs.TumourPassageAmbiguity

/- Computing first passage time statistics, Methods, Eqs. (1)–(5), spatial sub-clonal growth simulations
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10035892.1/PMC10035892.1.xml -/

theorem solution_unidentifiable :
    binFraction 1 0 0 1 = binFraction 1 0 1 0 ∧
    interfaces 1 0 0 1 = 4 ∧ interfaces 1 0 1 0 = 2 := by
  norm_num [binFraction,interfaces]

theorem solution_no_decoder :
    ¬ ∃ D : ℝ → ℝ, ∀ a b c d : ℝ,
      (a=0 ∨ a=1) → (b=0 ∨ b=1) → (c=0 ∨ c=1) → (d=0 ∨ d=1) →
      D (binFraction a b c d) = interfaces a b c d := by
  rintro ⟨D,h⟩
  have u := h 1 0 0 1 (by simp) (by simp) (by simp) (by simp)
  have v := h 1 0 1 0 (by simp) (by simp) (by simp) (by simp)
  norm_num [binFraction,interfaces] at u v
  linarith

theorem solution_resolvent (p h : ℝ) (hp : 0 < p) (he : h=1+(1-p)*h) : h=1/p := by
  rw [eq_div_iff hp.ne']
  linarith

theorem solution_before_coarsening (a b : ℝ) (ha : a=1+b/2) (hb : b=1+a/2) :
    a=2 ∧ b=2 := by constructor <;> linarith

end BioProblems.Proofs.TumourPassageAmbiguity
