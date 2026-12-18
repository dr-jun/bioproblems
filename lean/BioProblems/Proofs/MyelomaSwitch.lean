import BioProblems.Statements.MyelomaSwitch

open BioProblems.Statements.MyelomaSwitch

/- TrackBNine · Eqs. 4–8, Table 1 and Figs. 2–4
   https://pmc-oa-opendata.s3.amazonaws.com/PMC12364355.1/PMC12364355.1.xml -/
namespace BioProblems.Proofs.MyelomaSwitch
noncomputable section

theorem solution_caption :
    (15/100:ℝ) = 10*(15/1000) ∧ (15/100:ℝ) ≠ 15/1000 ∧
    (2/10:ℝ)/10 = 2/100 ∧ (2/10:ℝ)*10 = 2 ∧ (2/100:ℝ) ≠ 2 := by norm_num

theorem solution_sum (p n f g a b d m u : ℝ) :
    (f-a*p+b*n-d*u*p-m*u*p)+(g+a*p-b*n+d*u*p) = f+g-m*u*p := by ring

theorem solution_hamiltonian (a p mu m d lA lP lN u : ℝ) :
    lA*(-mu*u*a)+lP*(-d*u*p-m*u*p)+lN*(d*u*p) =
    -u*switch a p mu m d lA lP lN := by unfold switch; ring

theorem solution_cost_difference (mu m d a p lA lP lN x y z : ℝ) :
    switch a p mu m d lA lP lN - switch a p x y z lA lP lN =
    (mu-x)*a*lA+(m-y)*p*lP+(d-z)*p*(lP-lN) := by
  unfold switch
  ring

theorem solution_linear (q u : ℝ) (hu : 0 ≤ u) (hb : u ≤ 1) :
    min 0 (1-q) ≤ (1-q)*u := by
  rcases le_total q 1 with h|h
  · exact (min_le_left _ _).trans (mul_nonneg (sub_nonneg.mpr h) hu)
  · exact (min_le_right _ _).trans (by nlinarith)

theorem solution_quadratic (q u : ℝ) (hu : 0 ≤ u) :
    (u-max 0 (q/2))^2 ≤ actionCost q u - actionCost q (max 0 (q/2)) := by
  unfold actionCost
  rcases le_total 0 (q/2) with h|h
  · rw [max_eq_right h]
    exact le_of_eq (by ring)
  · rw [max_eq_left h]
    nlinarith

theorem solution_envelope (j k v w : ℝ) (hj : v ≤ j) (hk : w ≤ k) :
    w-j ≤ w-v ∧ w-v ≤ k-v := by constructor <;> linarith

theorem solution_escape (lP lN d p : ℝ) (h : lP < lN) (hd : 0 < d) (hp : 0 < p) :
    d*p*(lP-lN) < 0 := mul_neg_of_pos_of_neg (mul_pos hd hp) (sub_neg.mpr h)

end
end BioProblems.Proofs.MyelomaSwitch
