import BioProblems.Statements.ClusterSensingAlignment

noncomputable section
namespace BioProblems.Proofs.ClusterSensingAlignment
open BioProblems.Statements.ClusterSensingAlignment

theorem solution_energy (m w x y : ℝ) :
    x*((m+w)*x-w*y)+y*((m+w)*y-w*x)=m*(x^2+y^2)+w*(x-y)^2 := by ring
theorem solution_mode (k m l : ℝ) (hm : 0 < m) (hl : 0 ≤ l) :
    mode k m l=k*l/(m*(m+l)) := by
  unfold mode
  have : 0 < m+l := by linarith
  field_simp
  ring
theorem solution_order (k m u v : ℝ) (hk : 0 < k) (hm : 0 < m) (hu : 0 ≤ u) (h : u<v) :
    mode k m u < mode k m v := by
  exact sub_lt_sub_left (div_lt_div_of_pos_left hk (by positivity : 0 < m+u) (by linarith : m+u < m+v)) _
theorem solution_net (a b c d : ℝ) (h : a+b=c+d) : a-c+(b-d)=0 := by linarith
theorem solution_polar (r a b : ℝ) (hr : 0 < r) (ha : a<0) (hb : 0 < b) :
    0 < r*(a*(-1)+b*1) := mul_pos hr (by linarith)

end BioProblems.Proofs.ClusterSensingAlignment
