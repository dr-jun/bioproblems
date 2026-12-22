import BioProblems.Statements.CelastrolTransportBalance

noncomputable section
namespace BioProblems.Proofs.CelastrolTransportBalance
open BioProblems.Statements.CelastrolTransportBalance

theorem solution_cancel (u v t a c : ℝ) (ht : 0<t) (ha : 0<a) (hc : 0<c) :
    uptake u t a c / uptake v t a c = u/v := by
  by_cases hv : v=0
  · simp [hv,uptake]
  unfold uptake; field_simp

theorem solution_orientation :
    (1.06:ℝ)/1.21<1 ∧ (1.06:ℝ)/1.21≠1.14 ∧
    (1.135:ℝ)≤1.21/1.06 ∧ (1.21:ℝ)/1.06<1.145 := by norm_num

theorem solution_rounding (ba ab : ℝ) (h : ba≤1.065) (k : 1.205≤ab) :
    ba/ab<1.135 := by
  rw [div_lt_iff₀ (by linarith : 0<ab)]
  linarith

theorem solution_correct (ba ab : ℝ) (hb : 0<ba) (ha : 0<ab) :
    ba/ab<1 ↔ 1<ab/ba := by rw [div_lt_one ha,one_lt_div hb]

theorem solution_family (D F Cl p : ℝ) (hp : 0<p) :
    auc D (p*F) (p*Cl) = auc D F Cl := by
  by_cases h : Cl=0
  · simp [auc,h]
  unfold auc; field_simp

theorem solution_characterize (D F G a b : ℝ) (h : 0<D) (ha : 0<a) (hb : 0<b) :
    auc D F a=auc D G b ↔ F*b=G*a := by
  unfold auc
  rw [div_eq_div_iff ha.ne' hb.ne',mul_assoc,mul_assoc,mul_right_inj' h.ne']

theorem solution_anova (x y a b : ℝ) (h : 0 < a^2+b^2) :
    (6*((x-(x+y)/2)^2+(y-(x+y)/2)^2))/((5*a^2+5*b^2)/10)
    = 6*(x-y)^2/(a^2+b^2) := by
  rw [show (5*a^2+5*b^2)/10 = (a^2+b^2)/2 by ring]
  field_simp; ring

theorem solution_tmax_mismatch (t : ℝ) (h₁ : t≤7.685) (h₂ : 7.815≤t) : False := by linarith

theorem solution_tmax_table (x y a b : ℝ) (hx : 6.045≤x) (hx' : x≤6.055)
    (hy : 7.675≤y) (hy' : y≤7.685) (ha : 1.115≤a) (ha' : a≤1.125)
    (hb : 1.145≤b) (hb' : b≤1.155) :
    6 < 6*(x-y)^2/(a^2+b^2) ∧ 6*(x-y)^2/(a^2+b^2) < 6.4 := by
  have h : 0<a^2+b^2 := by nlinarith
  have lo := pow_le_pow_left₀ (show (0:ℝ)≤1.62 by norm_num) (show 1.62≤y-x by linarith) 2
  have hi := pow_le_pow_left₀ (show 0≤y-x by linarith) (show y-x≤1.64 by linarith) 2
  rw [lt_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · nlinarith [pow_le_pow_left₀ (by linarith : 0≤a) ha' 2, pow_le_pow_left₀ (by linarith : 0≤b) hb' 2]
  · nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.115) ha 2, pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1.145) hb 2]

end BioProblems.Proofs.CelastrolTransportBalance
