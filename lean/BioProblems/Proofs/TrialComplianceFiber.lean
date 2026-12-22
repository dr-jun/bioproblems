import BioProblems.Statements.TrialComplianceFiber

namespace BioProblems.Proofs.TrialComplianceFiber

/- PMC3631588 · §§2–3 Assumptions 1–8, Eqs. (1)–(2), Thms. 1–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC3631588/ -/
open BioProblems.Statements.TrialComplianceFiber

theorem solution_inverse (p q r s : ℝ) (hp : p ≠ q) (hr : 0 < r) (hs : 0 < s) :
    let a := p*r
    let b := (1-p)*s
    let c := q*r
    let d := (1-q)*s
    (a*d-c*b)/(d-b)=r ∧ (a*d-c*b)/(a-c)=s := by
  dsimp
  have h := sub_ne_zero.mpr hp
  rw [show (1-q)*s-(1-p)*s=(p-q)*s by ring, ← sub_mul]
  constructor <;> field_simp <;> ring

theorem solution_subtraction (x y w v : ℝ) (hv : 0 < v) :
    ((w*x+v*y)-w*x)/v=y := by field_simp; ring

theorem solution_shift (p q d r s : ℝ) :
    mixed (p+d) (q-d) r s = mixed p q r s ∧
    (p+d)+(q-d)=p+q := by
  unfold mixed
  rw [show p+d+(q-d)=p+q by ring]
  exact ⟨rfl,rfl⟩

theorem solution_conditional_failure :
    mixed (1/4) (1/3) (3/4) (1/2) = mixed (1/3) (1/4) (3/4) (1/2) ∧
    mixed (3/4) (2/3) (3/4) (1/2) = mixed (2/3) (3/4) (3/4) (1/2) ∧
    (1/4:ℝ)+3/4=1/3+2/3 ∧ (1/3:ℝ) ≠ 1/4 ∧ (1/3:ℝ) ≠ 2/3 := by
  norm_num [mixed,cells]

theorem solution_boundary :
    cells (1/4) 1 0 = cells (1/2) (1/2) 0 ∧
    cells (1/3) 1 0 = cells (2/3) (1/2) 0 ∧
    (1/3:ℝ)-1/4 ≠ 2/3-1/2 := by norm_num [cells]

theorem solution_cace (p q r s t u : ℝ) (h : p+q=r+s) :
    (t-p)+(u-q)=(t-r)+(u-s) := by linarith

end BioProblems.Proofs.TrialComplianceFiber
