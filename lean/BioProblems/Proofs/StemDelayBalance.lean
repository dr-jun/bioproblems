import BioProblems.Statements.StemDelayBalance

open BioProblems.Statements.StemDelayBalance

/- Eqs. (1)–(3), Table 1, linear stability through Eq. (11)
   https://pmc-oa-opendata.s3.amazonaws.com/PMC10912232.1/PMC10912232.1.xml -/
namespace BioProblems.Proofs.StemDelayBalance
noncomputable section

theorem solution_balance {x y d q : ℝ} (hy : 0 < y) :
    ds x y q = 0 ∧ dd x y d q = 0 ↔ x = d*y ∧ q=d := by
  unfold ds dd
  constructor
  · rintro ⟨u,v⟩
    have e := (mul_right_cancel₀ hy.ne' (show q*y=d*y by linarith))
    exact ⟨by linarith,e⟩
  · rintro ⟨rfl,rfl⟩
    constructor <;> ring

theorem solution_counterexample {x y h : ℝ} (hy : 0 < y) (hx : x=(73/2)*y)
    (hh : 0 < h) : 0 < ds x y (switchRate 73 h) ∧ dd x y (73/2) (switchRate 73 h) < 0 := by
  unfold ds dd switchRate
  constructor <;> nlinarith [mul_pos hh hy]

theorem solution_actual_point :
    ds 1 (2/73) (switchRate 73 0) = 0 ∧ dd 1 (2/73) (73/2) (switchRate 73 0) = 0 := by
  norm_num [ds,dd,switchRate]

theorem solution_empty_state {m : ℝ} : 1-(3/10)*m = 0 ↔ m=10/3 := by
  constructor <;> intro h <;> linarith

theorem solution_delay_polynomial (z A B C k d e : ℝ) :
    (z+A)*(z+B)*(z+C)-e*(2*d*(z+C)-k*(z+B)+d*k) =
    (z+A)*((z+B)*(z+C))-e*d*(2*(z+C)+k)+e*k*(z+B) := by ring

end
end BioProblems.Proofs.StemDelayBalance
