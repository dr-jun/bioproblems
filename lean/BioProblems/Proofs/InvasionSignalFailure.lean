import BioProblems.Statements.InvasionSignalFailure
open BioProblems.Statements.InvasionSignalFailure

namespace BioProblems.Proofs.InvasionSignalFailure

/- LaTeX (0), init, fgphipsi_reg, Hf–Hpsi, theo22 and lem_loc
   https://arxiv.org/src/1904.11210 -/

open Filter Topology
theorem solution_boundary (H : ℝ → ℝ) (g : ℝ) (he : edge H g)
    (hn : ∀ᶠ t in 𝓝[>] (0:ℝ), 0≤H t) : 0≤g := by
  apply ge_of_tendsto he.2
  filter_upwards [hn, self_mem_nhdsWithin] with t ht hp
  have h : 0<t := hp
  exact div_nonneg (by rw [he.1]; exact sub_nonneg.mpr ht) h.le

theorem solution_counterexample :
    printed ∧ ¬ ∃ H : ℝ → ℝ, edge H (source 1) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), 0≤H t) := by
  refine ⟨nonvacuous.1,?_⟩
  rintro ⟨H,he,hn⟩
  have hg := solution_boundary H _ he hn
  rw [nonvacuous.2] at hg
  norm_num at hg

theorem solution_signal (t : ℝ) :
    HasDerivAt (fun s : ℝ => 1-s/2) (source 1) t := by
  have h := (hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id' t).div_const 2)
  rw [show source 1 = 0 - 1/2 by norm_num [source]]
  exact h

theorem solution_substrate (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-2*s-s^2/2))
      (-Real.exp (-2*t-t^2/2) - (1+t)*Real.exp (-2*t-t^2/2)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-2)).sub
    (((hasDerivAt_id' t).pow 2).div_const 2)).exp
  rw [show -Real.exp (-2*t-t^2/2) - (1+t)*Real.exp (-2*t-t^2/2) =
      Real.exp (-2*t-t^2/2)*(-2*1-(↑(2:ℕ):ℝ)*t^(2-1:ℕ)*1/2) by norm_num; ring]
  exact h

theorem solution_exit (t : ℝ) : 0≤1-t/2 ↔ t≤2 := by
  constructor <;> intro h <;> linarith

theorem solution_repair (u H : ℝ) (hu : 0≤u) (hh : 0≤H) :
    -H ≤ source u*H ∧ source u*0=0 := by
  have h : -1 ≤ source u := (abs_le.mp (nonvacuous.1.2 u hu)).1
  constructor
  · simpa using mul_le_mul_of_nonneg_right h hh
  · ring

theorem solution_barrier (x y L : ℝ) (hx : 0≤x) (h : x≤Real.exp L*y) : 0≤y :=
  nonneg_of_mul_nonneg_right (hx.trans h) (Real.exp_pos L)

end BioProblems.Proofs.InvasionSignalFailure
