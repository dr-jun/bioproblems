import BioProblems.Statements.CombinationGrid
open BioProblems.Statements.CombinationGrid

/- Methods Eqs. (1)–(3), Steps 1–5 and Additional file 1 Markov chain based algorithm, num_smpPer and interior branches.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC8456646.1/PMC8456646.1.xml -/
namespace BioProblems.Proofs.CombinationGrid
noncomputable section

theorem solution_blind {ι : Type} [DecidableEq ι] (s : Set ι) (i j : ι)
    (hi : i ∉ s) (hj : j ∉ s) (hij : i ≠ j) :
    Set.EqOn (peak i) (peak j) s ∧ ¬ ∃ k, best (peak i) k ∧ best (peak j) k := by
  constructor
  · intro k hk
    have a : k ≠ i := by rintro rfl; contradiction
    have b : k ≠ j := by rintro rfl; contradiction
    simp [peak,a,b]
  · rintro ⟨k,a,b⟩
    specialize a i
    specialize b j
    by_cases h : k=i
    · subst k; norm_num [peak,hij] at b
    · norm_num [peak,h] at a

theorem solution_stationary_failure :
    (3:ℝ)/10 > 1/5 ∧ (3:ℝ)/10 > 3/20 ∧ (1:ℝ)/5 > 1/20 ∧
    (2:ℝ)/7*(17/20) + 1/7*(3/10) = 2/7 ∧
    (2:ℝ)/7*(3/20) + 1/7*(1/2) + 4/7*(1/20) = 1/7 ∧
    (1:ℝ)/7*(1/5) + 4/7*(19/20) = 4/7 ∧ (2:ℝ)/7 < 4/7 := by norm_num

theorem solution_missing_edge (e : ℝ) (h : 0 < e) :
    (1/4+e/4)+(1/4-e/12)+(1/4-e/12)+(1/4:ℝ) > 1 ∧
    (1/4+e/4)+3*(1/4-e/12)=1 := by
  exact ⟨by linarith, by ring⟩

theorem solution_unbounded (M : ℝ) :
    ∃ z : ℝ, 0 ≤ z ∧ M < (0:ℝ)^2+2*0^2-0^2*0^2-z*(0^2+0^2-4) := by
  exact ⟨|M|+1, by positivity, by linarith [le_abs_self M,abs_nonneg M]⟩

theorem solution_axis_error : change 1 0 ≠ change 1 1 ∧
    (0:ℝ)-change 1 0/3 < 0 := by norm_num [change]

theorem solution_correct_pair (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ax : x ≤ 1) (ay : y ≤ 1) :
    0 ≤ 1/4 + change x y ∧ 0 ≤ 1/4 - change x y ∧
    (1/4+change x y)+3*(1/4-change x y/3)=1 ∧
    (1/4+change x y > 1/4-change x y ↔ y < x) := by
  unfold change
  refine ⟨by linarith,by linarith,by ring,by constructor <;> intro h <;> linarith⟩

theorem solution_exact_mode {ι : Type} (f : ι → ℝ) (w : ℝ → ℝ)
    (hw : StrictMono w) (Z : ℝ) (hz : 0 < Z) (k : ι) :
    best (fun j => w (f j)/Z) k ↔ best f k := by
  simp only [best,div_le_div_iff_of_pos_right hz,hw.le_iff_le]

theorem solution_balance {ι : Type} [Fintype ι] (p : ι → ι → ℝ) (w : ι → ℝ)
    (row : ∀ i, ∑ j, p i j = 1)
    (h : ∀ i j, w i*p i j = w j*p j i) (j : ι) :
    ∑ i, w i*p i j = w j := by
  simp_rw [fun i => h i j]
  rw [← Finset.mul_sum, row, mul_one]

end
end BioProblems.Proofs.CombinationGrid
