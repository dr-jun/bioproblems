import BioProblems.Statements.ArthritisSixSequences
open BioProblems.Statements.ArthritisSixSequences

namespace BioProblems.Proofs.ArthritisSixSequences

/- PMC8217385 · Utility equation, cost-effectiveness analysis, Table 2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC8217385/ -/
theorem solution_positive (w c e : ℝ) (h : 0 < e) :
    0 ≤ gain w c e ↔ c/e ≤ w := by
  rw [div_le_iff₀ h]
  exact sub_nonneg

theorem solution_negative (w c e : ℝ) (h : e < 0) :
    0 ≤ gain w c e ↔ w ≤ c/e := by
  rw [le_div_iff_of_neg h]
  exact sub_nonneg

theorem solution_zero (w c : ℝ) : 0 ≤ gain w c 0 ↔ c ≤ 0 := by
  simp [gain]

/-- Sharp lower and upper margins for closed rounding boxes. -/
theorem solution_box (w c e r s : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (∀ d q : ℝ, c-r ≤ d → d ≤ c+r → e-s ≤ q → q ≤ e+s → 0 < gain w d q)
    ↔ 0 < gain w (c+r) (e-s) := by
  constructor
  · intro h
    exact h (c+r) (e-s) (by linarith) le_rfl le_rfl (by linarith)
  · intro h d q _ hd hq _
    unfold gain at *
    linarith [mul_le_mul_of_nonneg_left hq hw]

theorem solution_arms0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms0x0 w ↔ (0) ≤ w ∧ w ≤ (13651970000/148297) := by
  unfold best_arms0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms0x1 w ↔ (13651970000/148297) ≤ w := by
  unfold best_arms0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms1x0 w ↔ (0) ≤ w ∧ w ≤ (1761160000/16929) := by
  unfold best_arms1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms1x1 w ↔ (1761160000/16929) ≤ w := by
  unfold best_arms1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms2x0 w ↔ (0) ≤ w ∧ w ≤ (13902040000/159629) := by
  unfold best_arms2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms2x1 w ↔ (13902040000/159629) ≤ w := by
  unfold best_arms2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms3x0 w ↔ False := by
  unfold best_arms3x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_arms3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms3x1 w ↔ False := by
  unfold best_arms3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_arms3x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms3x2 w ↔ (0) ≤ w ∧ w ≤ (6373700000/108847) := by
  unfold best_arms3x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms3x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms3x3 w ↔ False := by
  unfold best_arms3x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_arms3x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms3x4 w ↔ (6373700000/108847) ≤ w ∧ w ≤ (13902040000/159629) := by
  unfold best_arms3x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_arms3x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_arms3x5 w ↔ (13902040000/159629) ≤ w := by
  unfold best_arms3x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]


theorem solution_savings (w d q : ℝ) (hq : 0 < q) :
    (0 ≤ gain w (-d) (-q) ↔ w ≤ d/q) := by
  rw [le_div_iff₀ hq]
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_all_three (w : ℝ) (h : w ≤ 30950) :
    8000 < gain w (-1365197/100) (-148297/1000000) ∧
    8000 < gain w (-1232812/100) (-118503/1000000) ∧
    8000 < gain w (-1390204/100) (-159629/1000000) := by
  unfold gain
  refine ⟨by linarith,by linarith,by linarith⟩

theorem solution_effect_change (h d : ℝ) :
    (74/100-17/100*(h-d))-(74/100-17/100*h) = 17/100*d := by ring

theorem solution_oneWay1 (w : ℝ) :
    0 ≤ gain w (-53421) (-27543/100000) ↔ w ≤ (1780700000/9181) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay2 (w : ℝ) :
    0 ≤ gain w (-465389/100) (-477/6250) ↔ w ≤ (58173625/954) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay3 (w : ℝ) :
    0 ≤ gain w (-87957/100) (851/40000) ↔ (-35182800/851) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay4 (w : ℝ) :
    0 ≤ gain w (-100273/100) (-2321/100000) ↔ w ≤ (100273000/2321) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay5 (w : ℝ) :
    0 ≤ gain w (-91053/100) (-4479/100000) ↔ w ≤ (30351000/1493) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay6 (w : ℝ) :
    0 ≤ gain w (-66333/100) (1107/100000) ↔ (-22111000/369) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay7 (w : ℝ) :
    0 ≤ gain w (-95859/100) (-1529/50000) ↔ w ≤ (47929500/1529) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay8 (w : ℝ) :
    0 ≤ gain w (-21791/100) (681/31250) ↔ (-13619375/1362) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay9 (w : ℝ) :
    0 ≤ gain w (-57728/5) (-221/3125) ↔ w ≤ (36080000/221) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay10 (w : ℝ) :
    0 ≤ gain w (-60322/5) (-10239/100000) ↔ w ≤ (1206440000/10239) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay11 (w : ℝ) :
    0 ≤ gain w (-62814/5) (-5483/50000) ↔ w ≤ (628140000/5483) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay12 (w : ℝ) :
    0 ≤ gain w (-25687/2) (-467/2500) ↔ w ≤ (32108750/467) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay13 (w : ℝ) :
    0 ≤ gain w (-6083/5) (-11749/100000) ↔ w ≤ (121660000/11749) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay14 (w : ℝ) :
    0 ≤ gain w (-64367/5) (-481/2500) ↔ w ≤ (32183500/481) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay15 (w : ℝ) :
    0 ≤ gain w (-126633/10) (-243/2000) ↔ w ≤ (8442200/81) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay16 (w : ℝ) :
    0 ≤ gain w (-127283/10) (-18163/100000) ↔ w ≤ (1272830000/18163) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay17 (w : ℝ) :
    0 ≤ gain w (-118907/10) (-11877/100000) ↔ w ≤ (1189070000/11877) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay18 (w : ℝ) :
    0 ≤ gain w (-65343/5) (-4907/25000) ↔ w ≤ (326715000/4907) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay19 (w : ℝ) :
    0 ≤ gain w (-30063/2) (-697/4000) ↔ w ≤ (60126000/697) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay20 (w : ℝ) :
    0 ≤ gain w (-875201/100) (-367/6250) ↔ w ≤ (109400125/734) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay21 (w : ℝ) :
    0 ≤ gain w (-94389/5) (-10191/10000) ↔ w ≤ (62926000/3397) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay22 (w : ℝ) :
    0 ≤ gain w (-54127/25) (-43901/100000) ↔ w ≤ (216508000/43901) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay23 (w : ℝ) :
    0 ≤ gain w (-24719/2) (-3487/25000) ↔ w ≤ (308987500/3487) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay24 (w : ℝ) :
    0 ≤ gain w (-124409/10) (-15927/100000) ↔ w ≤ (1244090000/15927) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay25 (w : ℝ) :
    0 ≤ gain w (-25169/2) (-14017/100000) ↔ w ≤ (1258450000/14017) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay26 (w : ℝ) :
    0 ≤ gain w (-24403/2) (-761/6250) ↔ w ≤ (76259375/761) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay27 (w : ℝ) :
    0 ≤ gain w (-123439/10) (-16539/100000) ↔ w ≤ (1234390000/16539) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay28 (w : ℝ) :
    0 ≤ gain w (-12140) (-14481/100000) ↔ w ≤ (1214000000/14481) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay29 (w : ℝ) :
    0 ≤ gain w (-438813/50) (-9603/100000) ↔ w ≤ (97514000/1067) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay30 (w : ℝ) :
    0 ≤ gain w (-83383/5) (-3967/20000) ↔ w ≤ (333532000/3967) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay31 (w : ℝ) :
    0 ≤ gain w (-20169/25) (134939/200000) ↔ (-161352000/134939) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_oneWay32 (w : ℝ) :
    0 ≤ gain w (-612171/100) (11987/25000) ↔ (-153042750/11987) ≤ w := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other1 (w : ℝ) :
    0 ≤ gain w (-1119439/100) (-34701/250000) ↔ w ≤ (2798597500/34701) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other2 (w : ℝ) :
    0 ≤ gain w (-1053403/100) (-136173/1000000) ↔ w ≤ (10534030000/136173) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other3 (w : ℝ) :
    0 ≤ gain w (-3143271/100) (-56953/125000) ↔ w ≤ (3929088750/56953) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other4 (w : ℝ) :
    0 ≤ gain w (-94693/5) (-37527/200000) ↔ w ≤ (3787720000/37527) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other6 (w : ℝ) :
    0 ≤ gain w (-986051/100) (-119267/1000000) ↔ w ≤ (9860510000/119267) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other7 (w : ℝ) :
    0 ≤ gain w (-231209/25) (-124559/1000000) ↔ w ≤ (9248360000/124559) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other8 (w : ℝ) :
    0 ≤ gain w (-1387137/50) (-5981/12500) ↔ w ≤ (346784250/5981) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other9 (w : ℝ) :
    0 ≤ gain w (-421632/25) (-134761/1000000) ↔ w ≤ (16865280000/134761) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other11 (w : ℝ) :
    0 ≤ gain w (-228343/20) (-49417/250000) ↔ w ≤ (2854287500/49417) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other12 (w : ℝ) :
    0 ≤ gain w (-1138293/100) (-211961/1000000) ↔ w ≤ (11382930000/211961) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other13 (w : ℝ) :
    0 ≤ gain w (-150577/5) (-255749/500000) ↔ w ≤ (15057700000/255749) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_other14 (w : ℝ) :
    0 ≤ gain w (-390167/20) (-66047/250000) ↔ w ≤ (4877087500/66047) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price1 (w : ℝ) :
    0 ≤ gain w (-1000673/100) (-129127/1000000) ↔ w ≤ (10006730000/129127) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price3 (w : ℝ) :
    0 ≤ gain w (-919153/100) (-87691/1000000) ↔ w ≤ (9191530000/87691) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price5 (w : ℝ) :
    0 ≤ gain w (-504589/50) (-19981/125000) ↔ w ≤ (1261472500/19981) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price8 (w : ℝ) :
    0 ≤ gain w (-682581/100) (-33441/200000) ↔ w ≤ (455054000/11147) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price10 (w : ℝ) :
    0 ≤ gain w (-125831/20) (-6049/50000) ↔ w ≤ (314577500/6049) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price12 (w : ℝ) :
    0 ≤ gain w (-131337/20) (-18359/200000) ↔ w ≤ (1313370000/18359) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price15 (w : ℝ) :
    0 ≤ gain w (-17502/5) (-107203/1000000) ↔ w ≤ (3500400000/107203) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price17 (w : ℝ) :
    0 ≤ gain w (-155993/50) (-144107/1000000) ↔ w ≤ (3119860000/144107) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_price19 (w : ℝ) :
    0 ≤ gain w (-349389/100) (-179163/1000000) ↔ w ≤ (388210000/19907) := by
  unfold gain
  constructor <;> intro h <;> linarith

theorem solution_cost_error (d q r : ℝ)
    (hd : d < 1217) (hq : 11748/100000 < q) (hr : 103558 < r) :
    d < q*r := by
  nlinarith

theorem solution_repair :
    (12166:ℝ)/10 / (11749/100000) = 121660000/11749 ∧
    (8796106:ℝ)/1000000 - 8676839/1000000 ≠ 8822/100000 ∧
    (8796106:ℝ)/1000000 - 8676839/1000000 = 119267/1000000 := by norm_num


theorem solution_yearArm0x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm0x0 w ↔ (0) ≤ w ∧ w ≤ (1365197000/9761) := by
  unfold best_yearArm0x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm0x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm0x1 w ↔ (1365197000/9761) ≤ w := by
  unfold best_yearArm0x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm1x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm1x0 w ↔ (0) ≤ w ∧ w ≤ (246562400/1157) := by
  unfold best_yearArm1x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm1x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm1x1 w ↔ (246562400/1157) ≤ w := by
  unfold best_yearArm1x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm2x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm2x0 w ↔ (0) ≤ w ∧ w ≤ (278040800/2179) := by
  unfold best_yearArm2x0 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm2x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm2x1 w ↔ (278040800/2179) ≤ w := by
  unfold best_yearArm2x1 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm3x_0 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm3x0 w ↔ False := by
  unfold best_yearArm3x0 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearArm3x_1 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm3x1 w ↔ False := by
  unfold best_yearArm3x1 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearArm3x_2 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm3x2 w ↔ (0) ≤ w ∧ w ≤ (637370000/7969) := by
  unfold best_yearArm3x2 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm3x_3 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm3x3 w ↔ False := by
  unfold best_yearArm3x3 gain
  constructor
  · intro h
    linarith only [_hw,h]
  · exact False.elim

theorem solution_yearArm3x_4 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm3x4 w ↔ (637370000/7969) ≤ w ∧ w ≤ (278040800/2179) := by
  unfold best_yearArm3x4 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

theorem solution_yearArm3x_5 (w : ℝ) (_hw : 0 ≤ w) :
    best_yearArm3x5 w ↔ (278040800/2179) ≤ w := by
  unfold best_yearArm3x5 gain
  constructor <;> intro h <;> repeat' first | constructor | linarith only [_hw,h]

end BioProblems.Proofs.ArthritisSixSequences
