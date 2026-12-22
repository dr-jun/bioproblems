import BioProblems.Statements.ConditionalCycleToxicity
open BioProblems.Statements.ConditionalCycleToxicity

namespace BioProblems.Proofs.ConditionalCycleToxicity

/- PMC8133771 · §2, equations (1)–(9), (10)–(11) and trial example · https://pmc.ncbi.nlm.nih.gov/articles/PMC8133771/ -/
theorem solution_legal (z : ℝ) : 0 ≤ prob z ∧ prob z < 1 ↔ 0 ≤ z := by
  simp [prob,sub_nonneg,Real.exp_le_one_iff,Real.exp_pos]

theorem solution_envelope {u b m : ℝ} (hu : 0 ≤ u) (hm : 1 ≤ m) :
    (∀ j : ℝ, 1 ≤ j → j ≤ m → 0 ≤ prob (u+b*j) ∧ prob (u+b*j) < 1) ↔
      -u/m ≤ b := by
  have h : 0 < m := by linarith
  rw [div_le_iff₀ h]
  constructor
  · intro hp
    linarith [(solution_legal _).mp (hp m hm le_rfl)]
  · intro hb j hj hl
    apply (solution_legal _).mpr
    rcases le_total b 0 with hn|hn
    · linarith [mul_le_mul_of_nonpos_left hl hn]
    · exact add_nonneg hu (mul_nonneg hn (by linarith))

theorem solution_mass (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, first p i) + survive p n = 1 := by
  induction n with
  | zero => simp [survive]
  | succ n ih =>
    rw [Finset.sum_range_succ,first,survive]
    linarith

theorem solution_expectation (p : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (↑i+1:ℝ)*first p i) + (n:ℝ)*survive p n =
      ∑ i ∈ Finset.range n, survive p i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,first,survive,Nat.cast_succ]
    linarith

theorem solution_positive (p : ℕ → ℝ) (hp : ∀ j, p j < 1) (n : ℕ) :
    0 < survive p n := by
  induction n with
  | zero => norm_num [survive]
  | succ j ih => exact mul_pos ih (sub_pos.mpr (hp j))

theorem solution_condition (p : ℕ → ℝ) (hp : ∀ j, p j < 1) (n : ℕ) :
    first p n / survive p n = p n := by
  unfold first
  field_simp [(solution_positive p hp n).ne']

theorem solution_terminal (p : ℕ → ℝ) (n : ℕ) :
    first p n + survive p (n+1) = survive p n := by
  rw [first,survive]
  ring

theorem solution_erratum :
    survive (fun _ => 1/2) 1 = 1/2 ∧ survive (fun _ => 1/2) 2 = 1/4 ∧
    prob (1-2) < 0 ∧ 0 ≤ prob (1+2) := by
  refine ⟨by norm_num [survive],by norm_num [survive],?_,((solution_legal _).mpr (by norm_num)).1⟩
  rw [prob,sub_neg,Real.one_lt_exp_iff]
  norm_num

theorem solution_hazard_sum (u b n : ℝ) :
    (n+1)*u+b*(n+1)*(n+2)/2=(n*u+b*n*(n+1)/2)+(u+b*(n+1)) := by ring

theorem solution_terminal_strict {p : ℕ → ℝ} (hp : ∀ j, p j < 1) (n : ℕ)
    (hn : 0 < p n) : survive p (n+1) < survive p n := by
  have h : 0 < first p n := mul_pos (solution_positive p hp n) hn
  linarith [solution_terminal p n]

theorem solution_linear_boundary {a d m b r : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hm : 1 ≤ m) (hr : r ≤ 1) :
    (∀ j : ℝ, 1 ≤ j → j ≤ m →
      0 ≤ prob (d*(a*(1-r)+b*j)) ∧ prob (d*(a*(1-r)+b*j)) < 1) ↔
      -(a*(1-r))/m ≤ b := by
  rw [← solution_envelope (mul_nonneg ha (sub_nonneg.mpr hr)) hm]
  simp only [solution_legal,mul_nonneg_iff_of_pos_left hd]

theorem solution_square_boundary {u b d m : ℝ} (hu : 0 ≤ u) (hd : 0 < d) (hm : 1 ≤ m) :
    (∀ j : ℝ, 1 ≤ j → j ≤ m → 0 ≤ d*u+b*(j*d)^2) ↔ -u/(d*m^2) ≤ b := by
  have h : 0 < m := by linarith
  rw [div_le_iff₀ (by positivity : 0 < d*m^2)]
  have e (j : ℝ) : d*u+b*(j*d)^2=d*(u+b*(d*j^2)) := by ring
  constructor
  · intro hf
    have v := hf m hm le_rfl
    rw [e,mul_nonneg_iff_of_pos_left hd] at v
    linarith
  · intro hb j hj hjm
    rw [e,mul_nonneg_iff_of_pos_left hd]
    rcases le_total b 0 with hn|hn
    · have h2 : d*j^2 ≤ d*m^2 := mul_le_mul_of_nonneg_left (by nlinarith) hd.le
      linarith [mul_le_mul_of_nonpos_left h2 hn]
    · positivity

end BioProblems.Proofs.ConditionalCycleToxicity
