import BioProblems.Statements.P53NetworkStationarity

open BioProblems.Statements.P53NetworkStationarity

/- Figures 1–2 and equations 1–5
   https://pmc-oa-opendata.s3.amazonaws.com/PMC3888710.1/PMC3888710.1.xml -/
namespace BioProblems.Proofs.P53NetworkStationarity
noncomputable section

theorem solution_stationary :
    let s : ℝ := 6120882/9
    let a : ℝ := 1765120/7
    let b : ℝ := 1189500/5
    let c : ℝ := 1244560/4
    let d : ℝ := 2457760/8
    let e : ℝ := 2315178/9
    let f : ℝ := 1220000/5
    let g : ℝ := 987318/2
    let h : ℝ := 1978620/7
    let i : ℝ := 2023380/3
    let t : ℝ := 3060441
    a+b+c+d+e+f+g+h+i+t=9*s ∧ s+b+d+e+h=7*a ∧ s+a+e=5*b ∧
    s+d+e=4*c ∧ s+a+c+e+h+i=8*d ∧ s+a+b+c+d+f+h=9*e ∧ s+e+h=5*f ∧
    s+d=2*g ∧ s+a+b+d+e+f=7*h ∧ s+a+d+e+f+h=3*i ∧
    a+b+c+d+e+f+g+h+i=t ∧ 7*a+5*b+4*c+8*d+9*e+5*f+2*g+7*h+3*i=15181436 := by
  norm_num

theorem solution_rank :
    1/9 < hdacShare ∧ 0.15245 < hdacShare ∧ hdacShare < 0.15255 ∧
    hdacShare < 2457760/15181436 ∧ 2023380/15181436 < hdacShare := by
  norm_num [hdacShare]

theorem solution_orientation :
    (9:ℝ)/9 = 1 ∧ (9:ℝ)*0.1111 ≠ 1 ∧
    (7078+2041+1376+1439+2842+2677+1411+1142+2288+2340+3539:ℝ)/10000 ≠ 1 ∧
    (0:ℝ) + 1/3+1/3+1/3=1 ∧ (1:ℝ)+1/3+1/3+4/9+1/2 ≠ 1 := by norm_num

theorem solution_contraction (x y c : ℝ) (hc : 0 < c) (h : x ≤ y)
    (he : y-x ≤ (1-c)*(y-x)) : x = y := by
  by_contra hn
  nlinarith [mul_pos hc (sub_pos.mpr (lt_of_le_of_ne h hn))]

theorem solution_reducible (p q : ℝ) (h : p+q=1) :
    p*1+q*1=1 ∧ p*0+q*0=0 := by simpa using h

end
end BioProblems.Proofs.P53NetworkStationarity
