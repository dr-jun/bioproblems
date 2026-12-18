import BioProblems.Statements.ChemoGateFeasibility

/- 2212.05146 • H(2.1)–(2.4), (1.5)–(1.10), H(4.1), (4.1)–(4.2), Theorem 4.1
   Fixed time, positive penalty, no flux, linear baseline mass test and quadratic constraints. Universal existence, including §2 bounded nonnegative controls and §4 L² reading. See the accompanying proof for the analytical steps. -/
namespace BioProblems.Proofs.ChemoGateFeasibility
open BioProblems.Statements.ChemoGateFeasibility
noncomputable section

theorem solution_locked (v : ℝ) (H : ℝ → ℝ) (h : ∀ x ≤ 0, H x = 0) :
    let N : ℝ := 1/4
    let I : ℝ := 1/4
    let T : ℝ := 0
    let U : ℝ := 0
    N*(1-4*N)-T*N-(1-Real.exp (-U))*N = 0 ∧
    T*(1-T)-I*T-T*N-(1-Real.exp (-U))*T = 0 ∧
    1/4 + I*T/(1+T)-I*T-I-(1-Real.exp (-U))*I = 0 ∧
    v*H (N-1/2)-U = 0 := by
  dsimp
  rw [h _ (by norm_num)]
  norm_num

theorem solution_empty {V : Type*} (mass : V → ℝ)
    (h : ∀ v, mass v = 4*1*((1:ℝ)/4)^2) :
    baseline 1 (1/2) 4 1 (1/4) ∧ ¬ ∃ v, 1-1/2 ≤ mass v := by
  constructor
  · norm_num [baseline]
  rintro ⟨v,hv⟩
  rw [h] at hv
  norm_num at hv

theorem solution_tolerance (M e vol t z : ℝ) (hc : 0 < vol*t) (hm : 0 < M-e)
    (h : M-e ≤ vol*t*z) (size : vol*t ≤ M-e) : safe M e vol t z := by
  have hz : 1 ≤ z := by
    apply le_of_mul_le_mul_left _ hc
    linarith
  exact h.trans (mul_le_mul_of_nonneg_left (by nlinarith : z ≤ z^2) hc.le)

theorem solution_integral_bound (mass square measure floor : ℝ)
    (hc : 0 < measure) (hcs : mass^2 ≤ measure*square)
    (h : measure*floor ≤ mass^2) : floor ≤ square :=
  le_of_mul_le_mul_left (h.trans hcs) hc

theorem solution_direct_method {V : Type*} [TopologicalSpace V] (K : Set V)
    (hk : IsCompact K) (ok : V → Prop) (J : V → ℝ) (c : ℝ)
    (h : K = {v | ok v ∧ J v ≤ c}) (hne : K.Nonempty)
    (hl : LowerSemicontinuousOn J K) :
    ∃ v, ok v ∧ ∀ w, ok w → J v ≤ J w := by
  obtain ⟨v,hv,hm⟩ := hl.exists_isMinOn hne hk
  have hv' := hv
  rw [h] at hv'
  refine ⟨v,hv'.1,?_⟩
  intro w hw
  by_cases hh : J w ≤ c
  · exact hm (show w ∈ K by rw [h]; exact ⟨hw,hh⟩)
  exact hv'.2.trans (le_of_not_ge hh)

theorem solution_joint_floor (x y a b : ℝ) :
    min (x-a) (y-b) ≥ 0 ↔ a ≤ x ∧ b ≤ y := by
  simp only [ge_iff_le, le_min_iff,sub_nonneg]

theorem solution_common_floor_fails :
    (min 1 1 : ℝ) ≥ min 1 2 ∧ ¬ ((1:ℝ) ≥ 1 ∧ (1:ℝ) ≥ 2) := by norm_num

end
end BioProblems.Proofs.ChemoGateFeasibility
