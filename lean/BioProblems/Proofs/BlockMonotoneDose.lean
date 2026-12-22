import BioProblems.Statements.BlockMonotoneDose
open BioProblems.Statements.BlockMonotoneDose

namespace BioProblems.Proofs.BlockMonotoneDose

/- PMC13493499 · Primary outcome, Statistical analysis, Tables 2–3 · https://pmc.ncbi.nlm.nih.gov/articles/PMC13493499/ -/
theorem solution_loss (a b c d e : ℝ) :
    loss a b c d e - loss 0 0 (17/19) (24/25) 1 =
    a^2+3*b^2+19*(c-17/19)^2+25*(d-24/25)^2+4*(e-1)^2 := by
  unfold loss
  ring

theorem solution_isotonic (a b c d e : ℝ) :
    loss a b c d e ≤ loss 0 0 (17/19) (24/25) 1 ↔
    a=0 ∧ b=0 ∧ c=17/19 ∧ d=24/25 ∧ e=1 := by
  rw [← sub_nonpos, solution_loss]
  constructor
  · intro h
    have h1 := sq_nonneg a
    have h2 := sq_nonneg b
    have h3 := sq_nonneg (c-17/19)
    have h4 := sq_nonneg (d-24/25)
    have h5 := sq_nonneg (e-1)
    have ea : a^2=0 := by linarith
    have eb : b^2=0 := by linarith
    have ec : (c-17/19)^2=0 := by linarith
    have ed : (d-24/25)^2=0 := by linarith
    have ee : (e-1)^2=0 := by linarith
    simpa only [sq_eq_zero_iff, sub_eq_zero] using And.intro ea (And.intro eb (And.intro ec (And.intro ed ee)))
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    norm_num

theorem solution_all_levels (j : ℕ) (h : tested j) :
    (9/10 ≤ grid j ↔ 25 ≤ j) ∧ (1/2 ≤ grid j ↔ 20 ≤ j) := by
  rcases h with h|h|h|h|h <;> subst j <;> norm_num [grid]

theorem solution_minima :
    IsLeast {j | tested j ∧ 9/10 ≤ grid j} 25 ∧
    IsLeast {j | tested j ∧ 1/2 ≤ grid j} 20 := by
  constructor
  · exact ⟨by norm_num [tested,grid], fun j h => (solution_all_levels j h.1).1.mp h.2⟩
  · exact ⟨by norm_num [tested,grid], fun j h => (solution_all_levels j h.1).2.mp h.2⟩

theorem solution_boundary :
    (9:ℝ)/10-17/19=1/190 ∧ (11:ℝ)/29/(1/23)=253/29 ∧
    (11:ℝ)/18/(1/22)=121/9 ∧ (9:ℝ)/25 < 2/4 := by norm_num

theorem solution_risk_frontier (j : ℕ) (h : tested j) (hp : 9/10 ≤ grid j) :
    (if j=25 then (9:ℝ)/25 else 2/4) ≥ 9/25 ∧
    ((if j=25 then (9:ℝ)/25 else 2/4) = 9/25 ↔ j=25) ∧ (j=25 ∨ j=30) := by
  have hl := (solution_all_levels j h).1.mp hp
  rcases h with h|h|h|h|h <;> subst j <;> norm_num at *

noncomputable def likelihood (a b c d e : ℝ) :=
  (1-a)*(1-b)^3*c^17*(1-c)^2*d^24*(1-d)*e^4

theorem solution_compatible (p : ℝ) (h : 0 < p) (g : p < 1) :
    ordered p p p p p ∧ 0 < likelihood p p p p p := by
  refine ⟨⟨h.le,le_rfl,le_rfl,le_rfl,le_rfl,g.le⟩,?_⟩
  have hp : 0 < 1-p := sub_pos.mpr g
  unfold likelihood
  positivity

theorem solution_population (level : ℕ) :
    ∃ f : ℕ → ℝ, Monotone f ∧ 0 < likelihood (f 10) (f 15) (f 20) (f 25) (f 30) ∧
    ∀ j : ℕ, 9/10 ≤ f j ↔ level ≤ j := by
  let f : ℕ → ℝ := fun j => if level ≤ j then 19/20 else 4/5
  have hp (i : ℕ) : 0 < f i ∧ 0 < 1-f i := by dsimp [f]; split <;> norm_num
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp [f]
    split_ifs <;> norm_num
    omega
  · unfold likelihood
    have a := (hp 10).2
    have b := (hp 15).2
    have c := (hp 20).1
    have d := (hp 20).2
    have e := (hp 25).1
    have g := (hp 25).2
    have i := (hp 30).1
    positivity
  · intro j
    by_cases hj : level ≤ j <;> norm_num [f,hj]

end BioProblems.Proofs.BlockMonotoneDose
