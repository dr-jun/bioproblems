import BioProblems.Statements.TumourFrontAsymptotics
open BioProblems.Statements.TumourFrontAsymptotics

namespace BioProblems.Proofs.TumourFrontAsymptotics

/- arXiv 1910.11502, analytical solutions, three-zone ansatz, rel:2d3, rel:3d3, frel1, frel3
   https://arxiv.org/src/1910.11502 -/

theorem solution_speed_order (k T q : ℝ) (hk : 0 < k) (hq : 0 < q) (ht : 2*q < T) :
    speedCorrection k T q = -k*(T-2*q)*(2*T^2-2*T*q-q^2)/(6*T) ∧
    speedCorrection k T q < 0 := by
  have hT : 0 < T := by linarith
  have hf : 0 < 2*T^2-2*T*q-q^2 := by
    nlinarith [mul_pos (show 0 < T-2*q by linarith) hT,
      mul_pos (show 0 < T-2*q by linarith) hq]
  have he : speedCorrection k T q = -k*(T-2*q)*(2*T^2-2*T*q-q^2)/(6*T) := by
    unfold speedCorrection shellCorrection
    field_simp
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos hk) (sub_pos.mpr ht)) hf) (by positivity)

theorem solution_critical_order (k q : ℝ) (hk : 0 < k) (hq : 0 < q) :
    speedCorrection k (2*q) q = 0 ∧
    3*k^2*q^3/16 + k*(k-2)*q^3/8 - k^2*q^3/2 = -k*(3*k+4)*q^3/16 ∧
    -k*(3*k+4)*q^3/16 < 0 := by
  refine ⟨?_, by ring, ?_⟩
  · unfold speedCorrection shellCorrection
    field_simp
    ring
  · rw [neg_mul, neg_mul, neg_div]
    exact neg_lt_zero.mpr (by positivity)

theorem solution_planar_speed (h q t T : ℝ)
    (hm : h^2+2*q*(1+t)*h+2*q^2*(1+t)-T^2 = 0) :
    (T-(h+q*t+q))*(T+(h+q*t+q)) = q^2*(1-t^2) := by
  linear_combination -hm

open Filter Topology

theorem solution_radius_limit (s b : ℝ → ℝ) (k T q : ℝ)
    (hs : Tendsto (fun r => r*(s r-(T-2*q))) atTop (𝓝 (shellCorrection k T q)))
    (hb : Tendsto (fun r => r*(b r-(q+s r))) atTop (𝓝 (-k*(T-q)^2/2))) :
    Tendsto (fun r => r*(b r-(T-q))) atTop (𝓝 (speedCorrection k T q)) := by
  have e := hs.add hb
  convert! e using 1
  · funext r
    ring
  · unfold speedCorrection
    ring_nf

end BioProblems.Proofs.TumourFrontAsymptotics
