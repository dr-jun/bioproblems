import Mathlib

/-!
# Higher-Dimensional Epithelial Scutoids & Minimal-Area Corner Cut Optimality

Source: https://mathoverflow.net/questions/307338
Seed attribution: Adapted from Left-to-Solve (`mo-307338`, statement authored by @dr-jun, Apache-2.0)
with added non-vacuity witness.
-/

namespace BioProblems.Statements.EpithelialScutoids

def base (n : ℕ) (x : Fin (n + 2) → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ x 0 + x 1 ≤ 3 / 2

def clipped (n : ℕ) (a : Fin (n + 3) → ℝ) (t : ℝ) (x : Fin (n + 2) → ℝ) : Prop :=
  base n x ∧ 0 ≤ t ∧ t ≤ 1 ∧
    1 ≤ t / a (Fin.last (n + 2)) + ∑ i, x i / a i.castSucc

noncomputable def areaSq {D : ℕ} (a : Fin D → ℝ) : ℝ :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, a j) ^ 2

/-- Vertex-truncated higher-dimensional scutoid sections and unique minimal-area orthogonal
corner cut at fixed removed simplex volume. -/
def Target : Prop :=
  ∀ (n : ℕ) (a : Fin (n + 3) → ℝ), (∀ i, 0 < a i ∧ a i < 1) →
    ∀ (r : ℝ), 0 < r → r < 1 → (∏ i, a i) = r ^ (n + 3) →
    (∀ x, clipped n a 0 x ↔ base n x ∧ 1 ≤ ∑ i, x i / a i.castSucc) ∧
    (∀ x, clipped n a 1 x ↔ base n x) ∧
    (¬ clipped n a 0 0) ∧ clipped n a 1 0 ∧
    areaSq (fun _ : Fin (n + 3) => r) ≤ areaSq a ∧
    (areaSq (fun _ : Fin (n + 3) => r) = areaSq a ↔ ∀ i, a i = r)

/-- Non-vacuity witness: isotropic corner cut `a_i = 1/2` in dimension `n = 0` (`D = 3`). -/
theorem nonvacuous :
    ∃ (n : ℕ) (a : Fin (n + 3) → ℝ) (r : ℝ),
      (∀ i, 0 < a i ∧ a i < 1) ∧ 0 < r ∧ r < 1 ∧ (∏ i, a i) = r ^ (n + 3) :=
  ⟨0, fun _ => 1 / 2, 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num⟩

end BioProblems.Statements.EpithelialScutoids
