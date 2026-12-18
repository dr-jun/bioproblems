import BioProblems.Statements.ProgenyThymicExit

open BioProblems.Statements.ProgenyThymicExit

/- Eqs. (1)–(2), (13), progeny PGF, Tables 1–3 and Figs. 7–12
   https://pmc-oa-opendata.s3.amazonaws.com/PMC11251179.1/PMC11251179.1.xml -/
namespace BioProblems.Proofs.ProgenyThymicExit
noncomputable section

theorem solution_split (p a b : ℝ) (h : a+b ≠ 0) :
 terminalChance p a b + terminalChance p b a = p := by
 unfold terminalChance
 rw [add_comm b a, ← add_div, ← mul_add, add_comm b a]
 exact mul_div_cancel_right₀ p h

theorem solution_threshold (s : ℝ) :
 0 < -((46197:ℝ)/10000000)+s ↔ (46197:ℝ)/10000000 < s := by constructor <;> intro h <;> linarith

theorem solution_sensitivity (u v a b : ℝ) (h : a+b ≠ 0) (hv : v ≠ 0) :
 -(terminalChance u a b / v)/v = -u*b/(v^2*(a+b)) := by
 unfold terminalChance
 field_simp

theorem solution_rounding :
 (31405:ℝ)/100000 < 137*1369/(400*1493) ∧ (137:ℝ)*1369/(400*1493) < 31415/100000 := by norm_num

theorem solution_misprint :
 -((137:ℝ)*54*140)/(400*1493^2*250) ≠ -(137*54*110)/(400*1493^2*250) := by norm_num

theorem solution_transfer (d t w a s z x y : ℝ)
 (hx : (d+t+w+a+s)*x = d + t*y + z^2*(w*x^2+a*x*y+s*y^2)) :
 w*z^2*x^2 + (a*z^2*y-(d+t+w+a+s))*x + y*(t+s*z^2*y)+d = 0 := by
 linarith

theorem solution_transfer_error (t y z : ℝ) (ht : 0 < t) (hy : 0 < y) (hz : z < 1) :
 t*z*y < t*y := by nlinarith [mul_pos (mul_pos ht hy) (sub_pos.mpr hz)]

theorem solution_catalan_ratio (n a b p q : ℝ)
 (hn : 0 ≤ n) (ha : a ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
 (h : (n+2)*b = 2*(2*n+1)*a) :
 (b*p^4*q^3)/(a*p^3*q^2) = (2*(2*n+1)/(n+2))*p*q := by
 have ht : n+2 ≠ 0 := by linarith
 field_simp
 linarith

theorem solution_catalan_example :
 (5:ℝ)*(2/3)^4*(1/3)^3 ≠ 5*(2/3)^3*(1/3)^4 ∧
 (2/3:ℝ)*(1/3) ≠ 4*0/(0+3)*(2/3)*(1/3) := by norm_num

theorem solution_table3 :
 (45:ℝ)/1000 < 70/1493 ∧ (70:ℝ)/1493 < 55/1000 ∧
 (945:ℝ)/1000 < 1-70/1493 ∧ (1:ℝ)-70/1493 < 955/1000 := by norm_num

theorem solution_identification_gap (m v w c : ℝ) (hc : 0 < c) :
 (m+c)+v-(w+c) = m+v-w ∧ 2*w < 2*(w+c) := by
 constructor <;> linarith

end
end BioProblems.Proofs.ProgenyThymicExit
