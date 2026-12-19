import BioProblems.Statements.AllelicBurst
open BioProblems.Statements.AllelicBurst

/- Methods, intrinsic noise and b,f displays, turnover Eqs. (1)–(2), Nanog calibration.
   https://pmc-oa-opendata.s3.amazonaws.com/PMC7299619.1/PMC7299619.1.xml -/
namespace BioProblems.Proofs.AllelicBurst
noncomputable section

theorem solution_admissible (m h g : ℝ) (hm : 0 < m) (hg : 0 < g) :
    (∃ v : ℝ, 0 < v ∧ size m h*v=m*g) ↔ 1 < h*m := by
  constructor
  · rintro ⟨v,hv,e⟩
    have p : 0 < size m h * v := e.symm ▸ mul_pos hm hg
    exact sub_pos.mp (pos_of_mul_pos_left p hv.le)
  · intro h1
    have p : 0 < size m h := sub_pos.mpr h1
    exact ⟨bursts m h g,div_pos (mul_pos hm hg) p,mul_div_cancel₀ _ p.ne'⟩

theorem solution_changes (m h g M H G : ℝ)
    (p : 0 < size m h) (q : 0 < size M H) :
    bursts m h g ≤ bursts M H G ↔ m*g*size M H ≤ M*G*size m h := by
  exact div_le_div_iff₀ p q

theorem solution_calibration (r i j z : ℝ) (hi : 0 < i) (hj : 0 < j) (hz : 0 < z)
    (hr : 0≤r) : obs r i j = z ↔ r = (1-z*i)/(z*i*j) := by
  unfold obs
  rw [div_eq_iff (by positivity),eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem solution_ambiguity :
    obs 1 (1/2) 1 = obs 1 (2/3) (1/2) ∧
    obs 3 (1/2) 1 = obs 4 (2/3) (1/2) ∧ (3:ℝ) ≠ 4 := by norm_num [obs]

theorem solution_alleles (x y u v t : ℝ) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t) :
    (x*t/u-y*t/v)^2/(2*t^2) = (x/u-y/v)^2/2 := by
  field_simp

end
end BioProblems.Proofs.AllelicBurst
