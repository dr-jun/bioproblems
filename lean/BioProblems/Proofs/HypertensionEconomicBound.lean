import BioProblems.Statements.HypertensionEconomicBound
open BioProblems.Statements.HypertensionEconomicBound

namespace BioProblems.Proofs.HypertensionEconomicBound

/- PMC7803450 · Methods (ICER and decision threshold), Results, Tables 2–4 · https://pmc.ncbi.nlm.nih.gov/articles/PMC7803450/ -/
theorem solution_rule (t c q : ℝ) (hp : 0 < q) : c/q < t ↔ 0 < net t c q := by
  rw [div_lt_iff₀ hp]
  exact sub_pos.symm

theorem solution_negative (t c q : ℝ) (hn : q < 0) : t < c/q ↔ 0 < net t c q := by
  rw [lt_div_iff_of_neg hn]
  exact sub_pos.symm

theorem solution_zero (t c : ℝ) : 0 < net t c 0 ↔ c < 0 := by simp [net]

theorem solution_switch (C Q : ℝ → ℝ) (v : ℝ) (hv : 0 < v)
    (hc : Antitone C) (hq : StrictMono Q)
    (r : ℝ) (hr : net v (C r) (Q r)=0) (t : ℝ) :
    0 < net v (C t) (Q t) ↔ r < t := by
  have h : StrictMono (fun x => net v (C x) (Q x)) := by
    intro a b hab
    unfold net
    linarith [mul_lt_mul_of_pos_left (hq hab) hv,hc hab.le]
  rw [← hr]
  exact h.lt_iff_lt

theorem solution_joint (c q p s : ℝ) (hq : 0 < q) (hs : 0 < s) :
    0 < net 20000 (p*c) (s*q) ↔ (p/s)*(c/q)<20000 := by
  rw [div_mul_div_comm,div_lt_iff₀ (by positivity)]
  exact sub_pos

theorem solution_sixty (q : ℝ) (hq : 0 < q) :
    0 < net 20000 (10017*q) q ∧ 0 < net 20000 (8635*q) q ∧
    net 20000 (10017*q) (10017/20000*q)=0 ∧ net 20000 (8635*q) (8635/20000*q)=0 := by
  unfold net
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> ring

theorem solution_ambiguity :
    net 20000 1999 (1/10) > 0 ∧ net 20000 2001 (1/10) < 0 := by norm_num [net]

-- Tabulated cases, risk and threshold in basis points. Zero in the last two 40F ratios denotes dominance.

theorem solution_age60M :
    (850:ℕ) > 502 ∧
    ((20524:ℕ) < 20000 ↔ 502 < 500) ∧
    (20524 * 9 < 224900 ∧ 224700 < 20524 * 11) ∧
    ((10017:ℕ) < 20000 ↔ 502 < 1000) ∧
    (10017 * 17 < 187100 ∧ 186900 < 10017 * 19) ∧
    ((5969:ℕ) < 20000 ↔ 502 < 1500) ∧
    (5969 * 25 < 152100 ∧ 151900 < 5969 * 27) ∧
    ((3993:ℕ) < 20000 ↔ 502 < 2000) ∧
    (3993 * 31 < 123900 ∧ 123700 < 3993 * 33) := by decide

theorem solution_age60F :
    (530:ℕ) > 494 ∧
    ((19978:ℕ) < 20000 ↔ 494 < 500) ∧
    (19978 * 11 < 223900 ∧ 223700 < 19978 * 13) ∧
    ((8635:ℕ) < 20000 ↔ 494 < 1000) ∧
    (8635 * 19 < 170300 ∧ 170100 < 8635 * 21) ∧
    ((4610:ℕ) < 20000 ↔ 494 < 1500) ∧
    (4610 * 25 < 122300 ∧ 122100 < 4610 * 27) ∧
    ((2566:ℕ) < 20000 ↔ 494 < 2000) ∧
    (2566 * 31 < 82900 ∧ 82700 < 2566 * 33) := by decide

theorem solution_age40M :
    (150:ℕ) > 70 ∧
    ((6889:ℕ) < 20000 ↔ 70 < 500) ∧
    (6889 * 25 < 173300 ∧ 173100 < 6889 * 27) ∧
    ((3198:ℕ) < 20000 ↔ 70 < 1000) ∧
    (3198 * 35 < 116700 ∧ 116500 < 3198 * 37) ∧
    ((1517:ℕ) < 20000 ↔ 70 < 1500) ∧
    (1517 * 43 < 68100 ∧ 67900 < 1517 * 45) ∧
    ((613:ℕ) < 20000 ↔ 70 < 2000) ∧
    (613 * 49 < 31300 ∧ 31100 < 613 * 51) := by decide

theorem solution_age40F :
    (90:ℕ) < 170 ∧
    ((7077:ℕ) < 20000 ↔ 170 < 500) ∧
    (7077 * 21 < 158900 ∧ 158700 < 7077 * 23) ∧
    ((1829:ℕ) < 20000 ↔ 170 < 1000) ∧
    (1829 * 35 < 66500 ∧ 66300 < 1829 * 37) ∧
    ((-45:ℤ)<0 ∧ (0:ℕ)<23 ∧ 170 < 1500) ∧
    ((-351:ℤ)<0 ∧ (0:ℕ)<27 ∧ 170 < 2000) := by decide

theorem solution_age50M :
    (400:ℕ) > 180 ∧
    ((10643:ℕ) < 20000 ↔ 180 < 500) ∧
    (10643 * 17 < 199700 ∧ 199500 < 10643 * 19) ∧
    ((5042:ℕ) < 20000 ↔ 180 < 1000) ∧
    (5042 * 29 < 148700 ∧ 148500 < 5042 * 31) ∧
    ((2851:ℕ) < 20000 ↔ 180 < 1500) ∧
    (2851 * 37 < 107500 ∧ 107300 < 2851 * 39) ∧
    ((1621:ℕ) < 20000 ↔ 180 < 2000) ∧
    (1621 * 43 < 72100 ∧ 71900 < 1621 * 45) := by decide

theorem solution_age50F :
    (230:ℕ) < 280 ∧
    ((11228:ℕ) < 20000 ↔ 280 < 500) ∧
    (11228 * 17 < 191900 ∧ 191700 < 11228 * 19) ∧
    ((4178:ℕ) < 20000 ↔ 280 < 1000) ∧
    (4178 * 27 < 118100 ∧ 117900 < 4178 * 29) ∧
    ((1550:ℕ) < 20000 ↔ 280 < 1500) ∧
    (1550 * 37 < 57700 ∧ 57500 < 1550 * 39) ∧
    ((199:ℕ) < 20000 ↔ 280 < 2000) ∧
    (199 * 43 < 8900 ∧ 8700 < 199 * 45) := by decide

theorem solution_age70M :
    (1640:ℕ) > 970 ∧
    ((41532:ℕ) < 20000 ↔ 970 < 500) ∧
    (41532 * 3 < 197900 ∧ 197700 < 41532 * 5) ∧
    ((19667:ℕ) < 20000 ↔ 970 < 1000) ∧
    (19667 * 7 < 174100 ∧ 173900 < 19667 * 9) ∧
    ((12379:ℕ) < 20000 ↔ 970 < 1500) ∧
    (12379 * 11 < 152500 ∧ 152300 < 12379 * 13) ∧
    ((8569:ℕ) < 20000 ↔ 970 < 2000) ∧
    (8569 * 15 < 132300 ∧ 132100 < 8569 * 17) := by decide

theorem solution_age70F :
    (1170:ℕ) > 750 ∧
    ((32066:ℕ) < 20000 ↔ 750 < 500) ∧
    (32066 * 5 < 200100 ∧ 199900 < 32066 * 7) ∧
    ((14563:ℕ) < 20000 ↔ 750 < 1000) ∧
    (14563 * 11 < 165900 ∧ 165700 < 14563 * 13) ∧
    ((8445:ℕ) < 20000 ↔ 750 < 1500) ∧
    (8445 * 15 < 134900 ∧ 134700 < 8445 * 17) ∧
    ((5369:ℕ) < 20000 ↔ 750 < 2000) ∧
    (5369 * 19 < 106900 ∧ 106700 < 5369 * 21) := by decide

theorem solution_age75M :
    (2200:ℕ) > 1140 ∧
    ((54318:ℕ) < 20000 ↔ 1140 < 500) ∧
    (54318 * 3 < 176300 ∧ 176100 < 54318 * 5) ∧
    ((23475:ℕ) < 20000 ↔ 1140 < 1000) ∧
    (23475 * 5 < 156100 ∧ 155900 < 23475 * 7) ∧
    ((14417:ℕ) < 20000 ↔ 1140 < 1500) ∧
    (14417 * 9 < 138500 ∧ 138300 < 14417 * 11) ∧
    ((9887:ℕ) < 20000 ↔ 1140 < 2000) ∧
    (9887 * 11 < 121300 ∧ 121100 < 9887 * 13) := by decide

theorem solution_age75F :
    (1700:ℕ) > 850 ∧
    ((38587:ℕ) < 20000 ↔ 850 < 500) ∧
    (38587 * 3 < 180700 ∧ 180500 < 38587 * 5) ∧
    ((16155:ℕ) < 20000 ↔ 850 < 1000) ∧
    (16155 * 9 < 150500 ∧ 150300 < 16155 * 11) ∧
    ((9253:ℕ) < 20000 ↔ 850 < 1500) ∧
    (9253 * 13 < 122900 ∧ 122700 < 9253 * 15) ∧
    ((5992:ℕ) < 20000 ↔ 850 < 2000) ∧
    (5992 * 15 < 99700 ∧ 99500 < 5992 * 17) := by decide

theorem solution_rounded_contrast :
    net 20000 (4034-2910) (1299/100-1293/100) > 0 ∧
    net 20000 (1124:ℝ) (5/100) < 0 ∧ (20524:ℝ) > 20000 ∧
    5/100-1/200 < (1124:ℝ)/20524 ∧ (1124:ℝ)/20524 < 5/100+1/200 := by
  norm_num [net]

theorem solution_feasible (r m : ℝ) :
    (∀ x : ℝ, m ≤ x → r < x) ↔ r < m :=
  ⟨fun h => h m le_rfl,fun h _ hm => lt_of_lt_of_le h hm⟩

end BioProblems.Proofs.HypertensionEconomicBound
