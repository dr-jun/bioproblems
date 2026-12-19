import BioProblems.Statements.StochasticTumourVariations

open BioProblems.Statements.StochasticTumourVariations

/- Equations eq:1–eq:init, th:4–th:9, lin1–lin3, ad1–ad3
   https://arxiv.org/src/1908.00306 -/
namespace BioProblems.Proofs.StochasticTumourVariations
noncomputable section

theorem solution_global (e u w : ℝ) (hc : u ≤ 1) (he : 1-u ≤ e) :
    1/4+(u-1/2)^2+w^2/2  ≤  pairCost e u w := by
  unfold pairCost
  nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0  ≤  e+(1-u) by linarith)]

theorem solution_mass (a s u h : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h0 : 0 ≤ h) (h1 : h ≤ 1) (ha : a=(s-1-u)*h) : -1-u  ≤  a := by
  nlinarith [mul_nonneg hs h0,mul_nonneg hu (sub_nonneg.mpr h1)]

theorem solution_witness (t : ℝ) (h : t ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ 3-(3/2)*t ∧ 3-(3/2)*1-(1:ℝ)=1/2 := by
  constructor <;> linarith [h.2]

theorem solution_maximum_principle_failure :
    (1/2-0:ℝ)*(0-1/2)<0 ∧ (1/2-1/2:ℝ)*(0-1/2)=0 ∧
    pairCost (1/2) (1/2) 0 < pairCost 1 0 0 := by norm_num [pairCost]

theorem solution_restored (u w r : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) :
    0  ≤  (1/2-1/2)*(u-1/2)+r*(w-0) := by simpa using mul_nonneg hr hw

theorem solution_cross_noise (variance pairing : ℝ) (hv : 0<variance)
    (h : pairing=0) : pairing ≠ -variance := by linarith

theorem solution_laplacian :
    (1:ℝ)*(-1:ℝ) ≠ 1*1 ∧ -(1:ℝ)*(-1:ℝ)=1*1 := by norm_num

end
end BioProblems.Proofs.StochasticTumourVariations
