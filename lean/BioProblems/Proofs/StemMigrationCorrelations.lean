import BioProblems.Statements.StemMigrationCorrelations
open BioProblems.Statements.StemMigrationCorrelations

namespace BioProblems.Proofs.StemMigrationCorrelations

/- PMC6130871 · Methods, MSD and speed Eqs. (1)–(4), Fig. 4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC6130871/ -/
theorem solution_increments (c : ℕ → ℝ) (n : ℕ) :
    ms c (n+1) - ms c n = c 0 + 2 * ∑ i ∈ Finset.range n, c (i+1) := by
  unfold ms
  rw [Finset.sum_range_succ]
  push_cast
  have h : ∑ i ∈ Finset.range n, ((n:ℝ)+1-i-1)*c (i+1) =
      (∑ i ∈ Finset.range n, ((n:ℝ)-i-1)*c (i+1)) + ∑ i ∈ Finset.range n, c (i+1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h]
  ring
theorem solution_curvature (c : ℕ → ℝ) (n : ℕ) :
    ms c (n+2) - 2*ms c (n+1) + ms c n = 2*c (n+1) := by
  have hn := solution_increments c (n+1)
  rw [Finset.sum_range_succ] at hn
  linarith [solution_increments c n]
theorem solution_linear_iff (c : ℕ → ℝ) :
    (∀ n, ms c n=n*c 0) ↔ ∀ i, c (i+1)=0 := by
  constructor
  · intro h i
    have q := solution_curvature c i
    simp only [h,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at q
    linarith
  · intro h n
    simp [ms,h]
theorem solution_speed (a b : ℝ) (hb : 0 < b) :
    a/(2*b)=1 ↔ a=2*b := by rw [div_eq_iff (by positivity),one_mul]
theorem solution_scale (b t : ℝ) (hb : 0 < b) (ht : 0 < t) :
    (t^2/b)/(4*t)=t/(4*b) := by field_simp
theorem solution_window (n i : ℕ) (hi : i < n) : 0 < n-i := Nat.sub_pos_of_lt hi
theorem solution_radial_derivative (a b v : ℝ) (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => a/(2*b)*(1-Real.exp (-b*t^2)))
      (a*v*Real.exp (-b*v^2)) v := by
  have h := (((hasDerivAt_id' v).pow 2).const_mul (-b)).exp
  have hh := (h.const_sub 1).const_mul (a/(2*b))
  norm_num [Pi.pow_apply] at hh
  rw [show a*v*Real.exp (-b*v^2) = a/(2*b) * -(Real.exp (-b*v^2)*(-b*(2*v))) by
    field_simp
    ]
  simpa [neg_mul,mul_neg] using hh

end BioProblems.Proofs.StemMigrationCorrelations
