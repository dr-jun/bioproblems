import BioProblems.Statements.StreamingStress

namespace BioProblems.Proofs.StreamingStress
open BioProblems.Statements.StreamingStress

theorem solution_coincide (m b c : ℝ) (hm : 0 < m) :
    streamingSq m b c = (m*(b+c))^2 ↔ b=0 ∨ c=0 := by
  unfold streamingSq
  rw [← mul_eq_zero]
  constructor
  · intro h
    apply mul_left_cancel₀ (sq_pos_of_pos hm).ne'
    linarith
  · intro h
    linear_combination -2*m^2*h

theorem solution_sharp (m b c : ℝ) :
    2*streamingSq m b c - (m*(b+c))^2 = (m*(b-c))^2 := by unfold streamingSq; ring

theorem solution_rotation (m w : ℝ) (hm : 0 < m) (hw : 0 < w) :
    0 < streamingSq m (-w) w ∧ (m*(-w+w))^2 = 0 ∧
    streamingSq m (-w) w = streamingSq m w w := by
  unfold streamingSq
  constructor
  · positivity
  · constructor <;> ring

theorem solution_signal (u v p : ℝ) (h : u < v) : ((1-p)*u+p*v-u)/(v-u)=p := by
  rw [div_eq_iff (sub_pos.mpr h).ne']
  ring

theorem solution_split (x : ℝ) (h : 0 ≤ x) (k : x ≤ 23.9) :
    0 ≤ x ∧ 0 ≤ 23.9-x ∧ 31.3+x+(23.9-x)=55.2 := by exact ⟨h,by linarith,by ring⟩

end BioProblems.Proofs.StreamingStress
