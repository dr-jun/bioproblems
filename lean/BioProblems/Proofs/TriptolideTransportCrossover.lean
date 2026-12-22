import BioProblems.Statements.TriptolideTransportCrossover

noncomputable section
namespace BioProblems.Proofs.TriptolideTransportCrossover
open BioProblems.Statements.TriptolideTransportCrossover

theorem solution_difference (t : ℝ) :
    nlc t-sln t=2.428*(t-1035/607) := by unfold nlc sln; ring
theorem solution_order (t : ℝ) : sln t < nlc t ↔ 1035/607<t := by
  unfold sln nlc
  constructor <;> intro h <;> linarith
theorem solution_equal (t : ℝ) : sln t=nlc t ↔ t=1035/607 := by
  unfold sln nlc
  constructor <;> intro h <;> linarith
theorem solution_rounding {t a b c d : ℝ} (ht : 2≤t) (ha : 6.655≤a)
    (hb : 2.395≤b) (hc : c≤4.2325) (hd : d≤6.545) : c*t+d<a*t+b := by
  nlinarith [mul_nonneg (show 0≤a-c-2.4225 by linarith) (show 0≤t by linarith)]
theorem solution_squaredCost : 79.51-nlc 12 = -2.81 ∧ 53.94-sln 12 = -3.384 := by
  norm_num [nlc,sln]
theorem solution_loading (m f l : ℝ) (hm : 0 < m) (hl : 0 < l) :
    100*(m-f)/l*l=100*(m-f)/m*m := by field_simp
theorem solution_split {x y t : ℝ} (hx : 0≤x) (ht : 0<t) (hy : t≤y) :
    0≤x+t ∧ 0≤y-t ∧ x+t+(y-t)=x+y ∧ x+t≠x := by
  constructor
  · linarith
  exact ⟨by linarith,by ring,by linarith⟩

end BioProblems.Proofs.TriptolideTransportCrossover
