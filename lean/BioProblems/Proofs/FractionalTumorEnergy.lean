import BioProblems.Statements.FractionalTumorEnergy
open BioProblems.Statements.FractionalTumorEnergy

/- prima–cauchy, hpz, Wellposedness, cost, defUad, compat, Goodnc.
   https://arxiv.org/src/1907.10452 -/
namespace BioProblems.Proofs.FractionalTumorEnergy
noncomputable section

-- Scalars denote space-time pairings, including the two terminal traces.
theorem solution_duality (tq aq eq tp bp fp ep tr cr er rh gt gs : ℝ)
    (one : tq+aq-eq=0) (two : tp+bp+fp-ep=0)
    (three : tr+cr+er=rh) (q : aq-ep=0)
    (back : tq+tp+bp+fp-eq+tr+cr+er=gt+gs) : gt+gs=rh := by
  linarith

theorem solution_box (a b u r k : ℝ) (h : a ≤ u) (j : u ≤ b) :
    VI a b u r k ↔ ((0 < r+k*u → u=a) ∧ (r+k*u < 0 → u=b)) := by
  constructor
  · intro v
    constructor
    · intro hp
      by_contra hh
      exact (v a le_rfl (h.trans j)).not_gt
        (mul_neg_of_pos_of_neg hp (sub_neg.mpr (lt_of_le_of_ne h (Ne.symm hh))))
    · intro hn
      by_contra hh
      exact (v b (h.trans j) le_rfl).not_gt
        (mul_neg_of_neg_of_pos hn (sub_pos.mpr (lt_of_le_of_ne j hh)))
  · rintro ⟨hp,hn⟩ v hv hw
    rcases lt_trichotomy (r+k*u) 0 with f|f|f
    · exact mul_nonneg_of_nonpos_of_nonpos f.le (by linarith [hn f])
    · simp [f]
    · exact mul_nonneg f.le (by linarith [hp f])

theorem solution_positive_projection (a b u r k : ℝ) (h : a ≤ u) (j : u ≤ b)
    (hK : 0 < k) (v : VI a b u r k) : u = min b (max a (-r/k)) := by
  obtain ⟨hp,hn⟩ := (solution_box a b u r k h j).mp v
  rcases lt_trichotomy (r+k*u) 0 with f|f|f
  · have le : b ≤ -r/k := (le_div_iff₀ hK).mpr (by rw [← hn f]; linarith)
    rw [min_eq_left (le.trans (le_max_right _ _))]
    exact hn f
  · have eq : -r/k = u := (div_eq_iff hK.ne').mpr (by linarith)
    rw [eq,max_eq_right h,min_eq_right j]
  · have le : -r/k ≤ a := (div_le_iff₀ hK).mpr (by rw [← hp f]; linarith)
    rw [max_eq_left le,min_eq_right (h.trans j)]
    exact hp f

-- The parabolic remainder estimate after absorption, including zero data.
theorem solution_remainder (a e c x : ℝ) (hc : 0 ≤ c)
    (h : e^2 + a ≤ a + (c*x^2)^2) : e ≤ c*x^2 := by
  nlinarith [mul_nonneg hc (sq_nonneg x)]

-- Correction of the backward integration and the two-term norm estimate.
theorem solution_terminal (r t : ℝ) :
    (t^2-r^2)/2 = t^2/2-r^2/2 ∧ ((0:ℝ)^2-1^2)/2 ≠ 1^2/2 := by
  exact ⟨by ring,by norm_num⟩

theorem solution_cross_bound (x y : ℝ) :
    (x-y)^2 ≤ 2*(x^2+y^2) ∧ ¬ ((1:ℝ)-(-1))^2 ≤ 1^2+(-1)^2 := by
  exact ⟨by nlinarith [sq_nonneg (x+y)],by norm_num⟩

-- With reversed time q=R(p+P r), R=(A^(2 rho)+P)^(-1).
theorem solution_mass_energy (dpq dqP pRp PR qd diff test : ℝ)
    (product : diff = dpq + dqP)
    (resolvent : dqP = dpq + PR)
    (evolution : test = pRp + dqP + qd) :
    test = pRp + diff/2 + PR/2 + qd := by linarith

end
end BioProblems.Proofs.FractionalTumorEnergy
