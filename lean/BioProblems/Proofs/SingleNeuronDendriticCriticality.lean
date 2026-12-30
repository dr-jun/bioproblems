import BioProblems.Statements.SingleNeuronDendriticCriticality

/-!
# Proofs for Single-Neuron Criticality Optimizes Analog Dendritic Computation

Complete machine-checked Lean 4 proofs for Leonardo L. Gollo, Osame Kinouchi, and
Mauro Copelli (2013), *Scientific Reports* 3(1):3222 (DOI:10.1038/srep03222),
arXiv:1304.4676 (`PhysRevStyleScientificReportsPaperCriticalNeuron.tex`).
-/

namespace BioProblems.SingleNeuronDendriticCriticality

private lemma prod_one_sub_lt_one {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) (hb1 : b ≤ 1) : (1 - a) * (1 - b) < 1 := by
  nlinarith

private lemma returningProb_formula {pl pd pg : ℝ}
    (hpl0 : 0 < pl) (hpd0 : 0 < pd) (hpd1 : pd ≤ 1)
    (hpg0 : 0 < pg) (hpg1 : pg ≤ 1) :
    returningProb pl pd pg =
      pg * (1 - pd) * pl ^ 2 /
        ((2 - pd) * (pg + pd - pg * pd) * (pl + pd - pl * pd)) := by
  unfold returningProb returningProbHet seriesS1Het seriesS2Het seriesS3Het
  have h1 : 1 - (1 - pd) * (1 - pd) = pd * (2 - pd) := by ring
  have h2 : 1 - (1 - pg) * (1 - pd) = pg + pd - pg * pd := by ring
  have h3 : 1 - (1 - pl) * (1 - pd) = pl + pd - pl * pd := by ring
  rw [h1, h2, h3]
  have hd1 : 0 < 2 - pd := by linarith
  have hd2 : 0 < pg + pd - pg * pd := by nlinarith
  have hd3 : 0 < pl + pd - pl * pd := by nlinarith
  have hpdne : pd ≠ 0 := ne_of_gt hpd0
  have hd1ne : 2 - pd ≠ 0 := ne_of_gt hd1
  have hd2ne : pg + pd - pg * pd ≠ 0 := ne_of_gt hd2
  have hd3ne : pl + pd - pl * pd ≠ 0 := ne_of_gt hd3
  field_simp [hpdne, hd1ne, hd2ne, hd3ne]

theorem solution_returning_probability_series_and_asymmetry :
    StatementReturningProbabilitySeriesAndAsymmetry := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro pl pda pdb pg hpl0 hpl1 hpda0 hpda1 hpdb0 hpdb1 hpg0 hpg1
    have hr1_nn : 0 ≤ (1 - pda) * (1 - pdb) := mul_nonneg (by linarith) (by linarith)
    have hr1_lt : (1 - pda) * (1 - pdb) < 1 := prod_one_sub_lt_one hpda0 hpdb0 hpdb1
    have hr2_nn : 0 ≤ (1 - pg) * (1 - pdb) := mul_nonneg (by linarith) (by linarith)
    have hr2_lt : (1 - pg) * (1 - pdb) < 1 := prod_one_sub_lt_one hpg0 hpdb0 hpdb1
    have hr3_nn : 0 ≤ (1 - pl) * (1 - pdb) := mul_nonneg (by linarith) (by linarith)
    have hr3_lt : (1 - pl) * (1 - pdb) < 1 := prod_one_sub_lt_one hpl0 hpdb0 hpdb1
    rw [tsum_geometric_of_lt_one hr1_nn hr1_lt,
        tsum_geometric_of_lt_one hr2_nn hr2_lt,
        tsum_geometric_of_lt_one hr3_nn hr3_lt]
    unfold returningProbHet seriesS1Het seriesS2Het seriesS3Het
    simp only [one_div]
  · intro pl pd pg hpl0 hpl1 hpd0 hpd1 hpg0 hpg1
    have hform := returningProb_formula hpl0 hpd0 hpd1 hpg0 hpg1
    have hd1 : 0 < 2 - pd := by linarith
    have hd2 : 0 < pg + pd - pg * pd := by nlinarith
    have hd3 : 0 < pl + pd - pl * pd := by nlinarith
    have hden : 0 < (2 - pd) * (pg + pd - pg * pd) * (pl + pd - pl * pd) := by positivity
    refine ⟨hform, ?_, ?_⟩
    · rw [hform, div_eq_zero_iff]
      constructor
      · intro h
        rcases h with hnum | hden0
        · have hpg_ne : pg ≠ 0 := ne_of_gt hpg0
          have hpl2_ne : pl ^ 2 ≠ 0 := by positivity
          have h1pd : 1 - pd = 0 := by
            by_contra hne
            have : pg * (1 - pd) * pl ^ 2 ≠ 0 :=
              mul_ne_zero (mul_ne_zero hpg_ne hne) hpl2_ne
            exact this hnum
          linarith
        · exact absurd hden0 (ne_of_gt hden)
      · intro hpdEq
        left
        rw [hpdEq]
        ring
    · intro hpd_lt
      rw [hform]
      constructor
      · have h1pd : 0 < 1 - pd := by linarith
        positivity
      · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
        have h1 : 2 * (1 - pd) < 2 - pd := by linarith
        have h2 : pg ≤ pg + pd - pg * pd := by nlinarith
        have h3 : pl ≤ pl + pd - pl * pd := by nlinarith
        have h4 : 2 * (1 - pd) * pg < (2 - pd) * (pg + pd - pg * pd) := by
          calc 2 * (1 - pd) * pg < (2 - pd) * pg :=
                mul_lt_mul_of_pos_right h1 hpg0
            _ ≤ (2 - pd) * (pg + pd - pg * pd) :=
                mul_le_mul_of_nonneg_left h2 (le_of_lt hd1)
        have h5 : 2 * (1 - pd) * pg * pl < (2 - pd) * (pg + pd - pg * pd) * (pl + pd - pl * pd) := by
          calc 2 * (1 - pd) * pg * pl < (2 - pd) * (pg + pd - pg * pd) * pl :=
                mul_lt_mul_of_pos_right h4 hpl0
            _ ≤ (2 - pd) * (pg + pd - pg * pd) * (pl + pd - pl * pd) :=
                mul_le_mul_of_nonneg_left h3 (by positivity)
        have h6 := mul_lt_mul_of_pos_right h5 hpl0
        linarith
  · intro pl pd1 pd2 pg hpl0 hpl1 hpd10 hpd12 hpd21 hpg0 hpg1
    have hpd1_le : pd1 ≤ 1 := le_of_lt (lt_of_lt_of_le hpd12 hpd21)
    have hpd20 : 0 < pd2 := lt_trans hpd10 hpd12
    rw [returningProb_formula hpl0 hpd20 hpd21 hpg0 hpg1,
        returningProb_formula hpl0 hpd10 hpd1_le hpg0 hpg1]
    have h1a : 0 < 2 - pd1 := by linarith
    have h1b : 0 < 2 - pd2 := by linarith
    have h2a : 0 < pg + pd1 - pg * pd1 := by nlinarith
    have h2b : 0 < pg + pd2 - pg * pd2 := by nlinarith
    have h3a : 0 < pl + pd1 - pl * pd1 := by nlinarith
    have h3b : 0 < pl + pd2 - pl * pd2 := by nlinarith
    have hfac1 : (1 - pd2) / (2 - pd2) < (1 - pd1) / (2 - pd1) := by
      rw [div_lt_div_iff₀ h1b h1a]
      nlinarith
    have hfac2 : pg / (pg + pd2 - pg * pd2) ≤ pg / (pg + pd1 - pg * pd1) := by
      rw [div_le_div_iff₀ h2b h2a]
      have hdiff : pg * (pg + pd2 - pg * pd2) - pg * (pg + pd1 - pg * pd1) =
          pg * (1 - pg) * (pd2 - pd1) := by ring
      have hnn : 0 ≤ pg * (1 - pg) * (pd2 - pd1) := by
        have : 0 ≤ 1 - pg := by linarith
        have : 0 ≤ pd2 - pd1 := by linarith
        positivity
      linarith
    have hfac3 : pl / (pl + pd2 - pl * pd2) ≤ pl / (pl + pd1 - pl * pd1) := by
      rw [div_le_div_iff₀ h3b h3a]
      have hdiff : pl * (pl + pd2 - pl * pd2) - pl * (pl + pd1 - pl * pd1) =
          pl * (1 - pl) * (pd2 - pd1) := by ring
      have hnn : 0 ≤ pl * (1 - pl) * (pd2 - pd1) := by
        have : 0 ≤ 1 - pl := by linarith
        have : 0 ≤ pd2 - pd1 := by linarith
        positivity
      linarith
    have hlhs :
        pg * (1 - pd2) * pl ^ 2 / ((2 - pd2) * (pg + pd2 - pg * pd2) * (pl + pd2 - pl * pd2)) =
        pl * ((1 - pd2) / (2 - pd2)) * (pg / (pg + pd2 - pg * pd2)) *
          (pl / (pl + pd2 - pl * pd2)) := by
      field_simp [ne_of_gt h1b, ne_of_gt h2b, ne_of_gt h3b]
    have hrhs :
        pg * (1 - pd1) * pl ^ 2 / ((2 - pd1) * (pg + pd1 - pg * pd1) * (pl + pd1 - pl * pd1)) =
        pl * ((1 - pd1) / (2 - pd1)) * (pg / (pg + pd1 - pg * pd1)) *
          (pl / (pl + pd1 - pl * pd1)) := by
      field_simp [ne_of_gt h1a, ne_of_gt h2a, ne_of_gt h3a]
    rw [hlhs, hrhs]
    have hstep1 : pl * ((1 - pd2) / (2 - pd2)) < pl * ((1 - pd1) / (2 - pd1)) :=
      mul_lt_mul_of_pos_left hfac1 hpl0
    have hstep2 :
        pl * ((1 - pd2) / (2 - pd2)) * (pg / (pg + pd2 - pg * pd2)) <
        pl * ((1 - pd1) / (2 - pd1)) * (pg / (pg + pd1 - pg * pd1)) := by
      calc pl * ((1 - pd2) / (2 - pd2)) * (pg / (pg + pd2 - pg * pd2))
          < pl * ((1 - pd1) / (2 - pd1)) * (pg / (pg + pd2 - pg * pd2)) :=
            mul_lt_mul_of_pos_right hstep1 (by positivity)
        _ ≤ pl * ((1 - pd1) / (2 - pd1)) * (pg / (pg + pd1 - pg * pd1)) :=
            mul_le_mul_of_nonneg_left hfac2 (by
              have : 0 ≤ 1 - pd1 := by linarith
              positivity)
    calc pl * ((1 - pd2) / (2 - pd2)) * (pg / (pg + pd2 - pg * pd2)) *
            (pl / (pl + pd2 - pl * pd2))
        < pl * ((1 - pd1) / (2 - pd1)) * (pg / (pg + pd1 - pg * pd1)) *
            (pl / (pl + pd2 - pl * pd2)) :=
          mul_lt_mul_of_pos_right hstep2 (by positivity)
      _ ≤ pl * ((1 - pd1) / (2 - pd1)) * (pg / (pg + pd1 - pg * pd1)) *
            (pl / (pl + pd1 - pl * pd1)) :=
          mul_le_mul_of_nonneg_left hfac3 (by
            have : 0 ≤ 1 - pd1 := by linarith
            positivity)
  · intro pl1 pl2 pd pg hpl10 hpl12 hpl21 hpd0 hpd1 hpg0 hpg1
    have hpl20 : 0 < pl2 := lt_trans hpl10 hpl12
    have hpd_le : pd ≤ 1 := le_of_lt hpd1
    rw [returningProb_formula hpl10 hpd0 hpd_le hpg0 hpg1,
        returningProb_formula hpl20 hpd0 hpd_le hpg0 hpg1]
    have hd1 : 0 < 2 - pd := by linarith
    have hd2 : 0 < pg + pd - pg * pd := by nlinarith
    have h3a : 0 < pl1 + pd - pl1 * pd := by nlinarith
    have h3b : 0 < pl2 + pd - pl2 * pd := by nlinarith
    have hcpos : 0 < pg * (1 - pd) / ((2 - pd) * (pg + pd - pg * pd)) := by
      have : 0 < 1 - pd := by linarith
      positivity
    have hrat : pl1 ^ 2 / (pl1 + pd - pl1 * pd) < pl2 ^ 2 / (pl2 + pd - pl2 * pd) := by
      rw [div_lt_div_iff₀ h3a h3b]
      have hdiff :
          pl2 ^ 2 * (pl1 + pd - pl1 * pd) - pl1 ^ 2 * (pl2 + pd - pl2 * pd) =
            (pl2 - pl1) * (pl1 * pl2 * (1 - pd) + pd * (pl1 + pl2)) := by ring
      have hpos : 0 < (pl2 - pl1) * (pl1 * pl2 * (1 - pd) + pd * (pl1 + pl2)) := by
        have h1pd : 0 < 1 - pd := by linarith
        have h21 : 0 < pl2 - pl1 := by linarith
        positivity
      linarith
    have hlhs :
        pg * (1 - pd) * pl1 ^ 2 / ((2 - pd) * (pg + pd - pg * pd) * (pl1 + pd - pl1 * pd)) =
        (pg * (1 - pd) / ((2 - pd) * (pg + pd - pg * pd))) *
          (pl1 ^ 2 / (pl1 + pd - pl1 * pd)) := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt h3a]
    have hrhs :
        pg * (1 - pd) * pl2 ^ 2 / ((2 - pd) * (pg + pd - pg * pd) * (pl2 + pd - pl2 * pd)) =
        (pg * (1 - pd) / ((2 - pd) * (pg + pd - pg * pd))) *
          (pl2 ^ 2 / (pl2 + pd - pl2 * pd)) := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2, ne_of_gt h3b]
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_left hrat hcpos
  · intro pl pda pdb pg hpl0 hpl1 hpdb0 hpdb_lt hpda1 hpg0 hpg1
    have hpda0 : 0 < pda := lt_trans hpdb0 hpdb_lt
    have hpdb1 : pdb ≤ 1 := le_of_lt (lt_of_lt_of_le hpdb_lt hpda1)
    unfold returningProbHet seriesS1Het seriesS2Het seriesS3Het
    have hs1_eq : 1 - (1 - pdb) * (1 - pda) = 1 - (1 - pda) * (1 - pdb) := by ring
    have hs1_pos : 0 < 1 - (1 - pda) * (1 - pdb) := by nlinarith
    have hs2a_pos : 0 < 1 - (1 - pg) * (1 - pda) := by nlinarith
    have hs2b_pos : 0 < 1 - (1 - pg) * (1 - pdb) := by nlinarith
    have hs3a_pos : 0 < 1 - (1 - pl) * (1 - pda) := by nlinarith
    have hs3b_pos : 0 < 1 - (1 - pl) * (1 - pdb) := by nlinarith
    have hprod_lt : pdb * (1 - pda) < pda * (1 - pdb) := by nlinarith
    have hs2_le : 1 / (1 - (1 - pg) * (1 - pda)) ≤ 1 / (1 - (1 - pg) * (1 - pdb)) := by
      rw [div_le_div_iff₀ hs2a_pos hs2b_pos]
      nlinarith
    have hs3_le : 1 / (1 - (1 - pl) * (1 - pda)) ≤ 1 / (1 - (1 - pl) * (1 - pdb)) := by
      rw [div_le_div_iff₀ hs3a_pos hs3b_pos]
      nlinarith
    rw [hs1_eq]
    have hcommon_pos : 0 < pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb))) := by positivity
    have hlhs :
        pdb * pg * (1 - pda) * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb))) *
            (1 / (1 - (1 - pg) * (1 - pda))) * (1 / (1 - (1 - pl) * (1 - pda))) =
        (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pdb * (1 - pda)) *
            (1 / (1 - (1 - pg) * (1 - pda))) * (1 / (1 - (1 - pl) * (1 - pda))) := by ring
    have hrhs :
        pda * pg * (1 - pdb) * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb))) *
            (1 / (1 - (1 - pg) * (1 - pdb))) * (1 / (1 - (1 - pl) * (1 - pdb))) =
        (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pda * (1 - pdb)) *
            (1 / (1 - (1 - pg) * (1 - pdb))) * (1 / (1 - (1 - pl) * (1 - pdb))) := by ring
    rw [hlhs, hrhs]
    have h1 :
        (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pdb * (1 - pda)) <
        (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pda * (1 - pdb)) :=
      mul_lt_mul_of_pos_left hprod_lt hcommon_pos
    have h2 :
        (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pdb * (1 - pda)) *
            (1 / (1 - (1 - pg) * (1 - pda))) <
        (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pda * (1 - pdb)) *
            (1 / (1 - (1 - pg) * (1 - pdb))) := by
      calc _ < (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pda * (1 - pdb)) *
              (1 / (1 - (1 - pg) * (1 - pda))) :=
            mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hs2_le (by
            have : 0 ≤ 1 - pdb := by linarith
            positivity)
    calc _ < (pg * pl ^ 2 * (1 / (1 - (1 - pda) * (1 - pdb)))) * (pda * (1 - pdb)) *
            (1 / (1 - (1 - pg) * (1 - pdb))) * (1 / (1 - (1 - pl) * (1 - pda))) :=
          mul_lt_mul_of_pos_right h2 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hs3_le (by
          have : 0 ≤ 1 - pdb := by linarith
          positivity)
  · intro alpha pl pg g G ha0 ha1 hpl0 hpl1 hpg0 hpg1 hg1 hgG
    have hG_pos : (0 : ℝ) < (G : ℝ) := by
      have : 1 ≤ G := le_trans hg1 hgG
      exact_mod_cast (by omega : 0 < G)
    have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have hg_le : (g : ℝ) ≤ (G : ℝ) := by exact_mod_cast hgG
    have hratio_pos : 0 < (g : ℝ) / (G : ℝ) := div_pos hg_pos hG_pos
    have hratio_le : (g : ℝ) / (G : ℝ) ≤ 1 := (div_le_one hG_pos).mpr hg_le
    have h0 : layerSpikeExit alpha 0 G = 1 := by
      unfold layerSpikeExit
      simp
    have hge : (1 / 10 : ℝ) ≤ layerSpikeExit alpha g G := by
      unfold layerSpikeExit
      have h9 : (9 / 10 : ℝ) * (g : ℝ) / (G : ℝ) * alpha ≤ 9 / 10 := by
        have hrew : (9 / 10 : ℝ) * (g : ℝ) / (G : ℝ) * alpha =
            (9 / 10 : ℝ) * ((g : ℝ) / (G : ℝ)) * alpha := by ring
        rw [hrew]
        nlinarith
      linarith
    have hlt : layerSpikeExit alpha g G < 1 := by
      unfold layerSpikeExit
      have hrew : (9 / 10 : ℝ) * (g : ℝ) / (G : ℝ) * alpha =
          (9 / 10 : ℝ) * ((g : ℝ) / (G : ℝ)) * alpha := by ring
      rw [hrew]
      have hpos : 0 < (9 / 10 : ℝ) * ((g : ℝ) / (G : ℝ)) * alpha := by positivity
      linarith
    refine ⟨h0, hge, hlt, ?_, ?_⟩
    · rw [h0]
      unfold returningProbHet seriesS1Het seriesS2Het seriesS3Het
      set p := layerSpikeExit alpha g G
      have hp0 : 0 < p := by linarith
      have h1p : 0 < 1 - p := by linarith
      have hs1 : 0 < 1 - (1 - (1 : ℝ)) * (1 - p) := by norm_num
      have hs2 : 0 < 1 - (1 - pg) * (1 - p) := by nlinarith
      have hs3 : 0 < 1 - (1 - pl) * (1 - p) := by nlinarith
      positivity
    · rw [h0]
      unfold returningProbHet
      ring

private lemma binom_alt_sum (m : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range (m + 1), x ^ i * (Nat.choose m i : ℝ) * (-1 : ℝ) ^ i =
      (1 - x) ^ m := by
  have h := add_pow (-x) 1 m
  have h1 : (-x + 1 : ℝ) = 1 - x := by ring
  rw [h1] at h
  rw [h]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hneg : (-x : ℝ) ^ i = (-1 : ℝ) ^ i * x ^ i := by
    rw [show (-x : ℝ) = (-1 : ℝ) * x by ring, mul_pow]
  rw [hneg, one_pow, mul_one]
  ring

private lemma gewLambda0_mem_Icc {G k : ℕ} {ph pl : ℝ} {s : GEWState}
    (hG : 1 ≤ G) (hph0 : 0 ≤ ph) (hph1 : ph ≤ 1) (hpl0 : 0 ≤ pl) (hpl1 : pl ≤ 1)
    (hs : GEWInSimplex G s) :
    0 ≤ gewLambda0 k ph pl s ∧ gewLambda0 k ph pl s ≤ 1 := by
  unfold gewLambda0
  have h1 := hs.2.2.2.2 1 (le_refl 1) hG
  have hsum_nn : 0 ≤ s.q1A 1 + s.q1B 1 := by linarith
  have hsum_le : s.q1A 1 + s.q1B 1 ≤ 1 := by linarith
  have hbase_nn : 0 ≤ 1 - pl * (s.q1A 1 + s.q1B 1) := by nlinarith
  have hbase_le : 1 - pl * (s.q1A 1 + s.q1B 1) ≤ 1 := by nlinarith
  have hpow_nn : 0 ≤ (1 - pl * (s.q1A 1 + s.q1B 1)) ^ (k + 1) := pow_nonneg hbase_nn _
  have hpow_le : (1 - pl * (s.q1A 1 + s.q1B 1)) ^ (k + 1) ≤ 1 := pow_le_one₀ hbase_nn hbase_le
  constructor <;> nlinarith

private lemma gewLambdaB_mem_Icc {G k g : ℕ} {pl : ℝ} {s : GEWState}
    (hpl0 : 0 ≤ pl) (hpl1 : pl ≤ 1) (hs : GEWInSimplex G s) :
    0 ≤ gewLambdaB G k pl s g ∧ gewLambdaB G k pl s g ≤ 1 := by
  unfold gewLambdaB
  split_ifs with hlt
  · have hnext := hs.2.2.2.2 (g + 1) (by omega) (by omega)
    have hsum_nn : 0 ≤ s.q1A (g + 1) + s.q1B (g + 1) := by linarith
    have hsum_le : s.q1A (g + 1) + s.q1B (g + 1) ≤ 1 := by linarith
    have hbase_nn : 0 ≤ 1 - pl * (s.q1A (g + 1) + s.q1B (g + 1)) := by nlinarith
    have hbase_le : 1 - pl * (s.q1A (g + 1) + s.q1B (g + 1)) ≤ 1 := by nlinarith
    have hpow_nn : 0 ≤ (1 - pl * (s.q1A (g + 1) + s.q1B (g + 1))) ^ k := pow_nonneg hbase_nn _
    have hpow_le : (1 - pl * (s.q1A (g + 1) + s.q1B (g + 1))) ^ k ≤ 1 :=
      pow_le_one₀ hbase_nn hbase_le
    constructor <;> linarith
  · constructor <;> norm_num

private lemma gewLambdaC_mem_Icc {G g : ℕ} {beta pl : ℝ} {s : GEWState}
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hpl0 : 0 ≤ pl) (hpl1 : pl ≤ 1)
    (hg1 : 1 ≤ g) (hgG : g ≤ G) (hs : GEWInSimplex G s) :
    0 ≤ gewLambdaC beta pl s g ∧ gewLambdaC beta pl s g ≤ 1 := by
  unfold gewLambdaC
  split_ifs with heq
  · have hp1_nn : 0 ≤ s.p1 := hs.2.1
    have hp1_le : s.p1 ≤ 1 := by linarith [hs.1, hs.2.2.1, hs.2.2.2.1]
    constructor
    · positivity
    · have : beta * pl ≤ 1 := by nlinarith
      nlinarith
  · have hprev := hs.2.2.2.2 (g - 1) (by omega) (by omega)
    have hsum_nn : 0 ≤ s.q1A (g - 1) + s.q1C (g - 1) := by linarith
    have hsum_le : s.q1A (g - 1) + s.q1C (g - 1) ≤ 1 := by linarith
    constructor
    · positivity
    · have : beta * pl ≤ 1 := by nlinarith
      nlinarith

private lemma gewStep_in_simplex {G k : ℕ} {ph pl beta pg : ℝ} {pd : ℕ → ℝ} {s : GEWState}
    (hG : 1 ≤ G) (hph0 : 0 ≤ ph) (hph1 : ph ≤ 1) (hpl0 : 0 ≤ pl) (hpl1 : pl ≤ 1)
    (hbeta0 : 0 ≤ beta) (hbeta1 : beta ≤ 1) (hpg0 : 0 ≤ pg) (hpg1 : pg ≤ 1)
    (hpd : ∀ g, 0 ≤ pd g ∧ pd g ≤ 1) (hs : GEWInSimplex G s) :
    GEWInSimplex G (gewStep G k ph pl beta pg pd s) := by
  have hlam0 := gewLambda0_mem_Icc (k := k) hG hph0 hph1 hpl0 hpl1 hs
  have hp0_nn : 0 ≤ s.p0 := hs.1
  have hp1_nn : 0 ≤ s.p1 := hs.2.1
  have hp2_nn : 0 ≤ s.p2 := hs.2.2.1
  have hpsum : s.p0 + s.p1 + s.p2 = 1 := hs.2.2.2.1
  have hpd0 := hpd 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [gewStep]
    have hrew :
        1 - (s.p0 * gewLambda0 k ph pl s + (1 - pd 0) * s.p1) -
            (pd 0 * s.p1 + (1 - pg) * s.p2) =
          s.p0 * (1 - gewLambda0 k ph pl s) + pg * s.p2 := by linarith
    rw [hrew]
    nlinarith
  · dsimp only [gewStep]
    nlinarith
  · dsimp only [gewStep]
    nlinarith
  · dsimp only [gewStep]
    ring
  · intro g hg1 hgG
    have hlayer := hs.2.2.2.2 g hg1 hgG
    have hpdg := hpd g
    have hlamB := gewLambdaB_mem_Icc (G := G) (k := k) (g := g) hpl0 hpl1 hs
    have hlamC := gewLambdaC_mem_Icc hbeta0 hbeta1 hpl0 hpl1 hg1 hgG hs
    have hq0_nn := hlayer.1
    have hq1A_nn := hlayer.2.1
    have hq1B_nn := hlayer.2.2.1
    have hq1C_nn := hlayer.2.2.2.1
    have hq2_nn := hlayer.2.2.2.2.1
    have hqsum := hlayer.2.2.2.2.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [gewStep]
      have hrew :
          1 - ((s.q0 g * ph + (1 - pd g) * (s.q1A g + (1 - pd g) * (s.q1B g + s.q1C g))) +
              (s.q0 g * (1 - ph) * gewLambdaB G k pl s g + pd g * (1 - pd g) * s.q1B g) +
              (s.q0 g * (1 - ph) * (1 - gewLambdaB G k pl s g) * gewLambdaC beta pl s g +
                pd g * (1 - pd g) * s.q1C g)) -
            (pd g * (s.q1A g + s.q1B g + s.q1C g) + (1 - pg) * s.q2 g) =
          s.q0 g * ((1 - ph) * ((1 - gewLambdaB G k pl s g) * (1 - gewLambdaC beta pl s g))) +
            pg * s.q2 g := by
        linear_combination -hqsum
      rw [hrew]
      have hprod1 : 0 ≤ (1 - gewLambdaB G k pl s g) * (1 - gewLambdaC beta pl s g) :=
        mul_nonneg (by linarith) (by linarith)
      have hprod2 : 0 ≤ (1 - ph) * ((1 - gewLambdaB G k pl s g) * (1 - gewLambdaC beta pl s g)) :=
        mul_nonneg (by linarith) hprod1
      nlinarith
    · dsimp only [gewStep]
      have h1 : 0 ≤ (1 - pd g) * (s.q1B g + s.q1C g) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ (1 - pd g) * (s.q1A g + (1 - pd g) * (s.q1B g + s.q1C g)) :=
        mul_nonneg (by linarith) (by linarith)
      nlinarith
    · dsimp only [gewStep]
      have h1 : 0 ≤ s.q0 g * (1 - ph) := mul_nonneg hq0_nn (by linarith)
      have h2 : 0 ≤ s.q0 g * (1 - ph) * gewLambdaB G k pl s g := mul_nonneg h1 hlamB.1
      have h3 : 0 ≤ pd g * (1 - pd g) := mul_nonneg hpdg.1 (by linarith)
      nlinarith
    · dsimp only [gewStep]
      have h1 : 0 ≤ s.q0 g * (1 - ph) := mul_nonneg hq0_nn (by linarith)
      have h2 : 0 ≤ s.q0 g * (1 - ph) * (1 - gewLambdaB G k pl s g) :=
        mul_nonneg h1 (by linarith)
      have h3 : 0 ≤ s.q0 g * (1 - ph) * (1 - gewLambdaB G k pl s g) * gewLambdaC beta pl s g :=
        mul_nonneg h2 hlamC.1
      have h4 : 0 ≤ pd g * (1 - pd g) := mul_nonneg hpdg.1 (by linarith)
      nlinarith
    · dsimp only [gewStep]
      have h1 : 0 ≤ pd g * (s.q1A g + s.q1B g + s.q1C g) := mul_nonneg hpdg.1 (by linarith)
      nlinarith
    · dsimp only [gewStep]
      ring

private lemma gewDet_q1A_zero (G k : ℕ) (pl beta pg : ℝ) (s : GEWState) :
    ∀ t g : ℕ, 1 ≤ t →
      ((gewStep G k 0 pl beta pg (fun _ => 1))^[t] s).q1A g = 0 := by
  intro t g ht
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Function.iterate_succ_apply']
  simp [gewStep]

private lemma gewDet_q1B_zero (G k : ℕ) (pl beta pg : ℝ) (s : GEWState) :
    ∀ m : ℕ, ∀ g t : ℕ, 1 ≤ g → g ≤ G → G - g = m → G - g + 1 ≤ t →
      ((gewStep G k 0 pl beta pg (fun _ => 1))^[t] s).q1B g = 0 := by
  intro m
  induction m with
  | zero =>
    intro g t _ hgG hdiff ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Function.iterate_succ_apply']
    have hgEq : g = G := by omega
    subst hgEq
    simp [gewStep, gewLambdaB]
  | succ m ih =>
    intro g t hg1 hgG hdiff ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Function.iterate_succ_apply']
    have hlt : g < G := by omega
    have hA : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).q1A (g + 1) = 0 :=
      gewDet_q1A_zero G k pl beta pg s t' (g + 1) (by omega)
    have hB : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).q1B (g + 1) = 0 :=
      ih (g + 1) t' (by omega) (by omega) (by omega) (by omega)
    simp [gewStep, gewLambdaB, hlt, hA, hB]

private lemma gewDet_p1_zero (G k : ℕ) (pl beta pg : ℝ) (s : GEWState)
    (hG : 1 ≤ G) :
    ∀ t : ℕ, G + 1 ≤ t →
      ((gewStep G k 0 pl beta pg (fun _ => 1))^[t] s).p1 = 0 := by
  intro t ht
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [Function.iterate_succ_apply']
  have hA : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).q1A 1 = 0 :=
    gewDet_q1A_zero G k pl beta pg s t' 1 (by omega)
  have hB : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).q1B 1 = 0 :=
    gewDet_q1B_zero G k pl beta pg s (G - 1) 1 t' (le_refl 1) hG rfl (by omega)
  simp [gewStep, gewLambda0, hA, hB]

private lemma gewDet_q1C_zero (G k : ℕ) (pl beta pg : ℝ) (s : GEWState)
    (hG : 1 ≤ G) :
    ∀ g t : ℕ, 1 ≤ g → G + 1 + g ≤ t →
      ((gewStep G k 0 pl beta pg (fun _ => 1))^[t] s).q1C g = 0 := by
  intro g
  induction g with
  | zero =>
    intro _ hg1 _
    omega
  | succ g ih =>
    intro t _ ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [Function.iterate_succ_apply']
    cases g with
    | zero =>
      have hp1 : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).p1 = 0 :=
        gewDet_p1_zero G k pl beta pg s hG t' (by omega)
      simp [gewStep, gewLambdaC, hp1]
    | succ g' =>
      have hA : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).q1A (g' + 1) = 0 :=
        gewDet_q1A_zero G k pl beta pg s t' (g' + 1) (by omega)
      have hC : ((gewStep G k 0 pl beta pg (fun _ => 1))^[t'] s).q1C (g' + 1) = 0 :=
        ih t' (by omega) (by omega)
      simp [gewStep, gewLambdaC, hA, hC]

private lemma sharpness_pos_inv {G k : ℕ} (hG : 1 ≤ G) (s : GEWState)
    (hs : GEWInSimplex G s) (hp0 : 0 < s.p0)
    (hq0 : ∀ g, 1 ≤ g → g ≤ G → 0 < s.q0 g) :
    let s' := gewStep G k 0 (1 / 2) 1 (1 / 2) (fun _ => 1) s
    GEWInSimplex G s' ∧ 0 < s'.p0 ∧ ∀ g, 1 ≤ g → g ≤ G → 0 < s'.q0 g := by
  dsimp only
  have hs' : GEWInSimplex G (gewStep G k 0 (1 / 2) 1 (1 / 2) (fun _ => 1) s) :=
    gewStep_in_simplex hG (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => ⟨by norm_num, by norm_num⟩) hs
  refine ⟨hs', ?_, ?_⟩
  · dsimp only [gewStep, gewLambda0]
    have h1 := hs.2.2.2.2 1 (le_refl 1) hG
    have hsum_le : s.q1A 1 + s.q1B 1 ≤ 1 := by linarith
    have hbase : (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * (s.q1A 1 + s.q1B 1) := by linarith
    have hpow : 0 < (1 - (1 / 2 : ℝ) * (s.q1A 1 + s.q1B 1)) ^ (k + 1) :=
      pow_pos (by linarith) _
    have hrew :
        1 - (s.p0 * (1 - (1 - (0 : ℝ)) * (1 - (1 / 2 : ℝ) * (s.q1A 1 + s.q1B 1)) ^ (k + 1)) +
              (1 - (1 : ℝ)) * s.p1) -
            ((1 : ℝ) * s.p1 + (1 - (1 / 2 : ℝ)) * s.p2) =
          s.p0 * (1 - (1 / 2 : ℝ) * (s.q1A 1 + s.q1B 1)) ^ (k + 1) + (1 / 2 : ℝ) * s.p2 := by
      linear_combination -hs.2.2.2.1
    rw [hrew]
    have hp2 : 0 ≤ s.p2 := hs.2.2.1
    nlinarith
  · intro g hg1 hgG
    have hlayer := hs.2.2.2.2 g hg1 hgG
    have hq0g : 0 < s.q0 g := hq0 g hg1 hgG
    have hlamB_lt : gewLambdaB G k (1 / 2) s g < 1 := by
      unfold gewLambdaB
      split_ifs with hlt
      · have hnext := hs.2.2.2.2 (g + 1) (by omega) (by omega)
        have hsum_le : s.q1A (g + 1) + s.q1B (g + 1) ≤ 1 := by linarith
        have hbase : 0 < 1 - (1 / 2 : ℝ) * (s.q1A (g + 1) + s.q1B (g + 1)) := by linarith
        have hpow : 0 < (1 - (1 / 2 : ℝ) * (s.q1A (g + 1) + s.q1B (g + 1))) ^ k :=
          pow_pos hbase _
        linarith
      · norm_num
    have hlamC_lt : gewLambdaC 1 (1 / 2) s g < 1 := by
      unfold gewLambdaC
      split_ifs with heq
      · have hp1_le : s.p1 ≤ 1 := by linarith [hs.1, hs.2.2.1, hs.2.2.2.1]
        linarith
      · have hprev := hs.2.2.2.2 (g - 1) (by omega) (by omega)
        have hsum_le : s.q1A (g - 1) + s.q1C (g - 1) ≤ 1 := by linarith
        linarith
    dsimp only [gewStep]
    have hrew :
        1 - ((s.q0 g * 0 + (1 - 1) * (s.q1A g + (1 - 1) * (s.q1B g + s.q1C g))) +
            (s.q0 g * (1 - 0) * gewLambdaB G k (1 / 2) s g + 1 * (1 - 1) * s.q1B g) +
            (s.q0 g * (1 - 0) * (1 - gewLambdaB G k (1 / 2) s g) * gewLambdaC 1 (1 / 2) s g +
              1 * (1 - 1) * s.q1C g)) -
          (1 * (s.q1A g + s.q1B g + s.q1C g) + (1 - (1 / 2 : ℝ)) * s.q2 g) =
        s.q0 g * (1 - gewLambdaB G k (1 / 2) s g) * (1 - gewLambdaC 1 (1 / 2) s g) +
          (1 / 2 : ℝ) * s.q2 g := by
      linear_combination -hlayer.2.2.2.2.2
    rw [hrew]
    have h1 : 0 < 1 - gewLambdaB G k (1 / 2) s g := by linarith
    have h2 : 0 < 1 - gewLambdaC 1 (1 / 2) s g := by linarith
    have h3 : 0 < s.q0 g * (1 - gewLambdaB G k (1 / 2) s g) * (1 - gewLambdaC 1 (1 / 2) s g) := by
      positivity
    linarith [hlayer.2.2.2.2.1]

theorem solution_gew_conservation_and_finite_extinction :
    StatementGEWConservationAndFiniteExtinction := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k ph pl beta pd p0 p1 B C
    constructor
    · unfold masterEqInteriorEW
      rw [Finset.sum_sub_distrib]
      have hS1 :
          ∑ i ∈ Finset.range (k + 1),
              pl ^ i * (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i * (p0 * B ^ i) =
            p0 * (1 - pl * B) ^ k := by
        rw [← binom_alt_sum k (pl * B), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [mul_pow]
        ring
      have hS2 :
          ∑ i ∈ Finset.range (k + 1),
              beta * pl ^ (i + 1) * (Nat.choose k i : ℝ) * (-1 : ℝ) ^ i * (p0 * C * B ^ i) =
            beta * pl * C * p0 * (1 - pl * B) ^ k := by
        rw [← binom_alt_sum k (pl * B), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [pow_succ, mul_pow]
        ring
      rw [hS1, hS2]
      ring
    · unfold masterEqRootEW
      have hS :
          ∑ i ∈ Finset.range (k + 2),
              pl ^ i * (Nat.choose (k + 1) i : ℝ) * (-1 : ℝ) ^ i * (p0 * B ^ i) =
            p0 * (1 - pl * B) ^ (k + 1) := by
        rw [← binom_alt_sum (k + 1) (pl * B), Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [mul_pow]
        ring
      rw [hS]
      ring
  · intro G k ph pl beta pg pd s hG hph0 hph1 hpl0 hpl1 hbeta0 hbeta1 hpg0 hpg1 hpd hs
    refine ⟨gewStep_in_simplex hG hph0 hph1 hpl0 hpl1 hbeta0 hbeta1 hpg0 hpg1 hpd hs, ?_⟩
    intro g hg1 _
    have hg0 : g ≠ 0 := by omega
    simp only [GEWState.activeAt, hg0, ↓reduceIte, gewStep]
    ring
  · intro G k pl beta pg s hG t g ht hgG
    unfold GEWState.activeAt
    split_ifs with hg0
    · exact gewDet_p1_zero G k pl beta pg s hG t (by omega)
    · have hg1 : 1 ≤ g := by omega
      have hA := gewDet_q1A_zero G k pl beta pg s t g (by omega)
      have hB := gewDet_q1B_zero G k pl beta pg s (G - g) g t hg1 hgG rfl (by omega)
      have hC := gewDet_q1C_zero G k pl beta pg s hG g t hg1 (by omega)
      linarith
  · intro G k hG hk
    let T := gewStep G k 0 (1 / 2) 1 (1 / 2) (fun _ => 1)
    let s0 : GEWState :=
      { p0 := 1, p1 := 0, p2 := 0,
        q0 := fun g => if g = G then 1 / 2 else 1,
        q1A := fun g => if g = G then 1 / 2 else 0,
        q1B := fun _ => 0,
        q1C := fun _ => 0,
        q2 := fun _ => 0 }
    have hs0 : GEWInSimplex G s0 := by
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      intro g _ _
      by_cases h : g = G
      · simp [s0, h]
        norm_num
      · simp [s0, h]
    have hinv : ∀ t : ℕ,
        GEWInSimplex G (T^[t] s0) ∧ 0 < (T^[t] s0).p0 ∧
        ∀ g, 1 ≤ g → g ≤ G → 0 < (T^[t] s0).q0 g := by
      intro t
      induction t with
      | zero =>
        refine ⟨hs0, by norm_num, ?_⟩
        intro g _ _
        by_cases h : g = G <;> simp [s0, h]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact sharpness_pos_inv hG (T^[t] s0) ih.1 ih.2.1 ih.2.2
    have hfwd : ∀ j : ℕ, j ≤ G - 1 →
        0 < (T^[j] s0).q1A (G - j) + (T^[j] s0).q1B (G - j) := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [s0]
      | succ j ih =>
        intro hj
        have hprev := ih (by omega)
        have hinvj := hinv j
        have hq0_pos : 0 < (T^[j] s0).q0 (G - (j + 1)) :=
          hinvj.2.2 (G - (j + 1)) (by omega) (by omega)
        have hlayer := hinvj.1.2.2.2.2 (G - j) (by omega) (by omega)
        have hsum_le : (T^[j] s0).q1A (G - j) + (T^[j] s0).q1B (G - j) ≤ 1 := by linarith
        have hsub : G - (j + 1) + 1 = G - j := by omega
        have hlt : G - (j + 1) < G := by omega
        have hbase_nn : 0 ≤ 1 - (1 / 2 : ℝ) * ((T^[j] s0).q1A (G - j) + (T^[j] s0).q1B (G - j)) := by
          linarith
        have hbase_lt : 1 - (1 / 2 : ℝ) * ((T^[j] s0).q1A (G - j) + (T^[j] s0).q1B (G - j)) < 1 := by
          linarith
        have hpow_lt :
            (1 - (1 / 2 : ℝ) * ((T^[j] s0).q1A (G - j) + (T^[j] s0).q1B (G - j))) ^ k < 1 :=
          pow_lt_one₀ hbase_nn hbase_lt (by omega)
        rw [Function.iterate_succ_apply']
        have hq1A_eq : (T (T^[j] s0)).q1A (G - (j + 1)) = 0 := by simp [T, gewStep]
        have hq1B_eq :
            (T (T^[j] s0)).q1B (G - (j + 1)) =
              (T^[j] s0).q0 (G - (j + 1)) *
                (1 - (1 - (1 / 2 : ℝ) * ((T^[j] s0).q1A (G - j) + (T^[j] s0).q1B (G - j))) ^ k) := by
          simp [T, gewStep, gewLambdaB, hlt, hsub]
        rw [hq1A_eq, hq1B_eq, zero_add]
        exact mul_pos hq0_pos (by linarith)
    have hroot : 0 < (T^[G] s0).p1 := by
      have hG1 : G = (G - 1) + 1 := by omega
      have hf := hfwd (G - 1) (le_refl _)
      have hsub : G - (G - 1) = 1 := by omega
      rw [hsub] at hf
      have hinvG := hinv (G - 1)
      have hlayer := hinvG.1.2.2.2.2 1 (le_refl 1) hG
      have hsum_le : (T^[G - 1] s0).q1A 1 + (T^[G - 1] s0).q1B 1 ≤ 1 := by linarith
      have hbase_nn : 0 ≤ 1 - (1 / 2 : ℝ) * ((T^[G - 1] s0).q1A 1 + (T^[G - 1] s0).q1B 1) := by
        linarith
      have hbase_lt : 1 - (1 / 2 : ℝ) * ((T^[G - 1] s0).q1A 1 + (T^[G - 1] s0).q1B 1) < 1 := by
        linarith
      have hpow_lt :
          (1 - (1 / 2 : ℝ) * ((T^[G - 1] s0).q1A 1 + (T^[G - 1] s0).q1B 1)) ^ (k + 1) < 1 :=
        pow_lt_one₀ hbase_nn hbase_lt (by omega)
      rw [hG1, Function.iterate_succ_apply']
      have hp1_eq :
          (T (T^[G - 1] s0)).p1 =
            (T^[G - 1] s0).p0 *
              (1 - (1 - (1 / 2 : ℝ) * ((T^[G - 1] s0).q1A 1 + (T^[G - 1] s0).q1B 1)) ^ (k + 1)) := by
        simp [T, gewStep, gewLambda0]
      rw [hp1_eq]
      exact mul_pos hinvG.2.1 (by linarith)
    have hbwd : ∀ j : ℕ, 1 ≤ j → j ≤ G → 0 < (T^[G + j] s0).q1C j := by
      intro j
      induction j with
      | zero =>
        intro hj1 _
        omega
      | succ j ih =>
        intro _ hjG
        have hstep_eq : G + (j + 1) = (G + j) + 1 := by omega
        rw [hstep_eq, Function.iterate_succ_apply']
        have hinvt := hinv (G + j)
        have hq0_pos : 0 < (T^[G + j] s0).q0 (j + 1) :=
          hinvt.2.2 (j + 1) (by omega) hjG
        have hlamB_lt : gewLambdaB G k (1 / 2) (T^[G + j] s0) (j + 1) < 1 := by
          unfold gewLambdaB
          split_ifs with hlt
          · have hnext := hinvt.1.2.2.2.2 (j + 2) (by omega) (by omega)
            have hsum_le : (T^[G + j] s0).q1A (j + 2) + (T^[G + j] s0).q1B (j + 2) ≤ 1 := by
              linarith
            have hbase : 0 < 1 - (1 / 2 : ℝ) * ((T^[G + j] s0).q1A (j + 2) +
                (T^[G + j] s0).q1B (j + 2)) := by linarith
            have hpow : 0 < (1 - (1 / 2 : ℝ) * ((T^[G + j] s0).q1A (j + 2) +
                (T^[G + j] s0).q1B (j + 2))) ^ k := pow_pos hbase _
            linarith
          · norm_num
        have hlamC_pos : 0 < gewLambdaC 1 (1 / 2) (T^[G + j] s0) (j + 1) := by
          cases j with
          | zero =>
            simp only [Nat.zero_add, Nat.add_zero, gewLambdaC, ↓reduceIte]
            linarith
          | succ j' =>
            have hne : j' + 1 + 1 ≠ 1 := by omega
            have hprevC := ih (by omega) (by omega)
            have hprevA : 0 ≤ (T^[G + (j' + 1)] s0).q1A (j' + 1) :=
              (hinvt.1.2.2.2.2 (j' + 1) (by omega) (by omega)).2.1
            simp only [gewLambdaC, hne, ↓reduceIte, Nat.add_sub_cancel]
            linarith
        have hq1C_eq :
            (T (T^[G + j] s0)).q1C (j + 1) =
              (T^[G + j] s0).q0 (j + 1) *
                (1 - gewLambdaB G k (1 / 2) (T^[G + j] s0) (j + 1)) *
                gewLambdaC 1 (1 / 2) (T^[G + j] s0) (j + 1) := by
          simp [T, gewStep]
        rw [hq1C_eq]
        have h1m : 0 < 1 - gewLambdaB G k (1 / 2) (T^[G + j] s0) (j + 1) := by linarith
        positivity
    refine ⟨s0, hs0, ?_, ?_⟩
    · have h2G : G + G = 2 * G := by omega
      have hC := hbwd G hG (le_refl G)
      rw [h2G] at hC
      have hsimp := (hinv (2 * G)).1.2.2.2.2 G hG (le_refl G)
      have hG0 : G ≠ 0 := by omega
      simp only [GEWState.activeAt, hG0, ↓reduceIte]
      linarith [hsimp.2.1, hsimp.2.2.1]
    · intro g hgG
      unfold GEWState.activeAt
      split_ifs with hg0
      · exact gewDet_p1_zero G k (1 / 2) 1 (1 / 2) s0 hG (2 * G + 1) (by omega)
      · have hg1 : 1 ≤ g := by omega
        have hA := gewDet_q1A_zero G k (1 / 2) 1 (1 / 2) s0 (2 * G + 1) g (by omega)
        have hB := gewDet_q1B_zero G k (1 / 2) 1 (1 / 2) s0 (G - g) g (2 * G + 1)
          hg1 hgG rfl (by omega)
        have hC := gewDet_q1C_zero G k (1 / 2) 1 (1 / 2) s0 hG g (2 * G + 1) hg1 (by omega)
        linarith

theorem solution_master_eq_errata_audit :
    StatementMasterEqErrataAudit := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ph pl beta pd p0 p1 p10
    unfold masterPGExact masterPGPrintedL1074
    constructor <;> ring
  · intro ph pl beta pd p0 p1 p10 hph0 hph1 hpl0 hpl1 hbeta0 hbeta1 hpd0 hpd1
      hp0 hp1 hsum hp10_0 hp10_le
    unfold masterPGExact
    constructor
    · have h1 : 0 ≤ (1 - ph) * (beta * pl * p10) := by positivity
      have h2 : 0 ≤ (1 - pd) * p1 := mul_nonneg (by linarith) hp1
      nlinarith
    · have hbp : beta * pl ≤ 1 := by nlinarith
      have hterm : beta * pl * p10 ≤ p0 := by nlinarith
      have h1 : (1 - ph) * (beta * pl * p10) ≤ (1 - ph) * p0 :=
        mul_le_mul_of_nonneg_left hterm (by linarith)
      have h2 : (1 - pd) * p1 ≤ p1 := by nlinarith
      linarith
  · unfold masterPGExact masterPGPrintedL1074
    norm_num
  · intro lam0 pd0 pg p0 p1_0 p2_0 p1_g
    unfold gewP0Exact gewP0PrintedL1154
    refine ⟨by ring, ?_⟩
    intro hsum
    linear_combination -hsum
  · unfold gewP0Exact gewP0PrintedL1154
    norm_num

private lemma gewPersistenceDenom_pos (pd : ℝ) : 0 < gewPersistenceDenom pd := by
  unfold gewPersistenceDenom
  nlinarith [sq_nonneg (pd - 1 / 2)]

private lemma gewLoopFraction_nonneg (pd : ℝ) : 0 ≤ gewLoopFraction pd := by
  unfold gewLoopFraction
  exact div_nonneg (sq_nonneg _) (le_of_lt (gewPersistenceDenom_pos pd))

private lemma gewBulkDet_factor (k beta pl pd r : ℝ) (hpd0 : 0 < pd) (hrne : r ≠ 0) :
    (1 - gewBulkLinearMat k beta pl pd r).det =
      -(gewPersistenceDenom pd ^ 2 * pd / r) *
        ((k * pl / pd) * r ^ 2 -
          (1 + (1 - gewLoopFraction pd ^ 2) * beta * k * pl ^ 2 / pd ^ 2) * r +
          beta * pl / pd) := by
  unfold gewBulkLinearMat gewLoopFraction gewPersistenceDenom
  have hDpos : 0 < 1 - pd * (1 - pd) := by nlinarith [sq_nonneg (pd - 1 / 2)]
  have hDne : 1 - pd * (1 - pd) ≠ 0 := ne_of_gt hDpos
  have hpdne : pd ≠ 0 := ne_of_gt hpd0
  have hsub :
      (1 - !![1 - pd, (1 - pd) ^ 2, (1 - pd) ^ 2;
              k * pl * r, k * pl * r + pd * (1 - pd), 0;
              beta * pl / r, 0, beta * pl / r + pd * (1 - pd)] : Matrix (Fin 3) (Fin 3) ℝ) =
      !![pd, -((1 - pd) ^ 2), -((1 - pd) ^ 2);
         -(k * pl * r), 1 - (k * pl * r + pd * (1 - pd)), 0;
         -(beta * pl / r), 0, 1 - (beta * pl / r + pd * (1 - pd))] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsub, Matrix.det_fin_three]
  simp
  field_simp [hDne, hpdne, hrne]
  ring

theorem solution_gew_bulk_critical_threshold :
    StatementGEWBulkCriticalThreshold := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k beta pl pd r hpd0 hrne
    exact gewBulkDet_factor k beta pl pd r hpd0 hrne
  · intro k beta pd hk0 hbeta0 hpd0 hpd1
    dsimp only
    set D := gewPersistenceDenom pd with hD_def
    set eta := gewLoopFraction pd with heta_def
    set plc := gewBulkCriticalCoupling k beta pd with hplc_def
    set rStar := Real.sqrt (beta / k)
    have hDpos : 0 < D := gewPersistenceDenom_pos pd
    have heta_nn : 0 ≤ eta := gewLoopFraction_nonneg pd
    have h1eta_pos : 0 < 1 + eta := by linarith
    have hbk_pos : 0 < beta * k := mul_pos hbeta0 hk0
    have hsbk_pos : 0 < Real.sqrt (beta * k) := Real.sqrt_pos.mpr hbk_pos
    have hplc_pos : 0 < plc := by
      rw [hplc_def]; unfold gewBulkCriticalCoupling
      rw [← heta_def]
      positivity
    have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr (div_pos hbeta0 hk0)
    have hrStar_sq : rStar ^ 2 = beta / k := Real.sq_sqrt (le_of_lt (div_pos hbeta0 hk0))
    have hkrStar : k * rStar = Real.sqrt (beta * k) := by
      have h1 : (k * rStar) ^ 2 = beta * k := by
        rw [mul_pow, hrStar_sq]
        field_simp [ne_of_gt hk0]
      have hnn : 0 ≤ k * rStar := by positivity
      rw [← Real.sqrt_sq hnn, h1]
    have hbrStar : beta / rStar = Real.sqrt (beta * k) := by
      have h1 : (beta / rStar) ^ 2 = beta * k := by
        rw [div_pow, hrStar_sq]
        field_simp [ne_of_gt hbeta0, ne_of_gt hk0]
      have hnn : 0 ≤ beta / rStar := by positivity
      rw [← Real.sqrt_sq hnn, h1]
    have hprod_eq : Real.sqrt (beta * k) * plc = pd / (1 + eta) := by
      rw [hplc_def]; unfold gewBulkCriticalCoupling
      rw [← heta_def]
      field_simp [ne_of_gt hsbk_pos, ne_of_gt h1eta_pos]
    refine ⟨hplc_pos, ?_, ?_, ?_⟩
    · intro r hrne
      have hdet := gewBulkDet_factor k beta plc pd r hpd0 hrne
      rw [← hD_def, ← heta_def] at hdet
      rw [hdet]
      have hbk_plc2 : beta * k * plc ^ 2 = (Real.sqrt (beta * k) * plc) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hbk_pos)]
      have hmid :
          1 + (1 - eta ^ 2) * beta * k * plc ^ 2 / pd ^ 2 =
            2 * (k * plc / pd) * rStar := by
        have hrew :
            (1 - eta ^ 2) * beta * k * plc ^ 2 / pd ^ 2 =
              (1 - eta ^ 2) * (Real.sqrt (beta * k) * plc) ^ 2 / pd ^ 2 := by
          rw [← hbk_plc2]
          ring
        rw [hrew, hprod_eq]
        have hkr : k * plc * rStar = pd / (1 + eta) := by
          calc k * plc * rStar = (k * rStar) * plc := by ring
            _ = Real.sqrt (beta * k) * plc := by rw [hkrStar]
            _ = pd / (1 + eta) := hprod_eq
        have h1 : 2 * (k * plc / pd) * rStar = 2 / (1 + eta) := by
          calc 2 * (k * plc / pd) * rStar = 2 * (k * plc * rStar) / pd := by ring
            _ = 2 * (pd / (1 + eta)) / pd := by rw [hkr]
            _ = 2 / (1 + eta) := by field_simp [ne_of_gt hpd0, ne_of_gt h1eta_pos]
        rw [h1]
        field_simp [ne_of_gt hpd0, ne_of_gt h1eta_pos]
        ring
      have hlast : beta * plc / pd = (k * plc / pd) * rStar ^ 2 := by
        rw [hrStar_sq]
        field_simp [ne_of_gt hk0, ne_of_gt hpd0]
      rw [hmid, hlast]
      field_simp [ne_of_gt hpd0, hrne]
      ring
    · ext i
      have h1eta_eq : 1 + eta = (D + (1 - pd) ^ 2) / D := by
        rw [heta_def]; unfold gewLoopFraction
        rw [← hD_def]
        field_simp [ne_of_gt hDpos]
      have hDsum : D + (1 - pd) ^ 2 = 2 * (1 - pd) ^ 2 + pd := by
        rw [hD_def]; unfold gewPersistenceDenom
        ring
      have hDsum_ne : 2 * (1 - pd) ^ 2 + pd ≠ 0 := by
        have : 0 < 2 * (1 - pd) ^ 2 + pd := by positivity
        exact ne_of_gt this
      have hprod_D : Real.sqrt (beta * k) * plc * (2 * (1 - pd) ^ 2 / pd + 1) = D := by
        rw [hprod_eq, h1eta_eq, hDsum]
        field_simp [ne_of_gt hDpos, ne_of_gt hpd0, hDsum_ne]
      fin_cases i
      · simp [gewBulkLinearMat, gewBulkCriticalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        field_simp [ne_of_gt hpd0]
        ring
      · simp [gewBulkLinearMat, gewBulkCriticalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hstep :
            k * plc * rStar * (2 * (1 - pd) ^ 2 / pd) + (k * plc * rStar + pd * (1 - pd)) =
            (k * rStar) * plc * (2 * (1 - pd) ^ 2 / pd + 1) + pd * (1 - pd) := by ring
        rw [hstep, hkrStar, hprod_D, hD_def]
        unfold gewPersistenceDenom
        ring
      · simp [gewBulkLinearMat, gewBulkCriticalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hstep :
            beta * plc / rStar * (2 * (1 - pd) ^ 2 / pd) + (beta * plc / rStar + pd * (1 - pd)) =
            (beta / rStar) * plc * (2 * (1 - pd) ^ 2 / pd + 1) + pd * (1 - pd) := by ring
        rw [hstep, hbrStar, hprod_D, hD_def]
        unfold gewPersistenceDenom
        ring
    · intro hpd_lt i
      fin_cases i
      · simp [gewBulkCriticalVec]
        have h1p : 0 < 1 - pd := by linarith
        positivity
      · simp [gewBulkCriticalVec]
      · simp [gewBulkCriticalVec]
  · intro k beta pl pd hk0 hbeta0 hpd0 hpd1
    dsimp only
    set D := gewPersistenceDenom pd with hD_def
    set eta := gewLoopFraction pd with heta_def
    set plc := gewBulkCriticalCoupling k beta pd with hplc_def
    set rStar := Real.sqrt (beta / k)
    set v := gewBulkCriticalVec pd
    have hDpos : 0 < D := gewPersistenceDenom_pos pd
    have heta_nn : 0 ≤ eta := gewLoopFraction_nonneg pd
    have h1eta_pos : 0 < 1 + eta := by linarith
    have hbk_pos : 0 < beta * k := mul_pos hbeta0 hk0
    have hsbk_pos : 0 < Real.sqrt (beta * k) := Real.sqrt_pos.mpr hbk_pos
    have hrStar_pos : 0 < rStar := Real.sqrt_pos.mpr (div_pos hbeta0 hk0)
    have hrStar_sq : rStar ^ 2 = beta / k := Real.sq_sqrt (le_of_lt (div_pos hbeta0 hk0))
    have hkrStar : k * rStar = Real.sqrt (beta * k) := by
      have h1 : (k * rStar) ^ 2 = beta * k := by
        rw [mul_pow, hrStar_sq]; field_simp [ne_of_gt hk0]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ k * rStar), h1]
    have hbrStar : beta / rStar = Real.sqrt (beta * k) := by
      have h1 : (beta / rStar) ^ 2 = beta * k := by
        rw [div_pow, hrStar_sq]; field_simp [ne_of_gt hbeta0, ne_of_gt hk0]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ beta / rStar), h1]
    have hprod_eq : Real.sqrt (beta * k) * plc = pd / (1 + eta) := by
      rw [hplc_def]; unfold gewBulkCriticalCoupling
      rw [← heta_def]
      field_simp [ne_of_gt hsbk_pos, ne_of_gt h1eta_pos]
    have h1eta_eq : 1 + eta = (D + (1 - pd) ^ 2) / D := by
      rw [heta_def]; unfold gewLoopFraction
      rw [← hD_def]
      field_simp [ne_of_gt hDpos]
    have hDsum : D + (1 - pd) ^ 2 = 2 * (1 - pd) ^ 2 + pd := by
      rw [hD_def]; unfold gewPersistenceDenom; ring
    have hDsum_ne : 2 * (1 - pd) ^ 2 + pd ≠ 0 := ne_of_gt (by positivity)
    have hprod_D : Real.sqrt (beta * k) * plc * (2 * (1 - pd) ^ 2 / pd + 1) = D := by
      rw [hprod_eq, h1eta_eq, hDsum]
      field_simp [ne_of_gt hDpos, ne_of_gt hpd0, hDsum_ne]
    have hslope_pos : 0 < Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) := by positivity
    have hrow0 : (gewBulkLinearMat k beta pl pd rStar).mulVec v 0 = v 0 := by
      simp [gewBulkLinearMat, v, gewBulkCriticalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      field_simp [ne_of_gt hpd0]
      ring
    have hrow1 :
        (gewBulkLinearMat k beta pl pd rStar).mulVec v 1 - v 1 =
          Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) * (pl - plc) := by
      simp [gewBulkLinearMat, v, gewBulkCriticalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 :
          k * pl * rStar * (2 * (1 - pd) ^ 2 / pd) + (k * pl * rStar + pd * (1 - pd)) - 1 =
          (k * rStar) * pl * (2 * (1 - pd) ^ 2 / pd + 1) - D := by
        rw [hD_def]; unfold gewPersistenceDenom; ring
      rw [h1, hkrStar, ← hprod_D]
      ring
    have hrow2 :
        (gewBulkLinearMat k beta pl pd rStar).mulVec v 2 - v 2 =
          Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) * (pl - plc) := by
      simp [gewBulkLinearMat, v, gewBulkCriticalVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 :
          beta * pl / rStar * (2 * (1 - pd) ^ 2 / pd) + (beta * pl / rStar + pd * (1 - pd)) - 1 =
          (beta / rStar) * pl * (2 * (1 - pd) ^ 2 / pd + 1) - D := by
        rw [hD_def]; unfold gewPersistenceDenom; ring
      rw [h1, hbrStar, ← hprod_D]
      ring
    constructor
    · intro hlt
      refine ⟨hrow0, ?_, ?_⟩
      · have hneg : Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) * (pl - plc) < 0 :=
          mul_neg_of_pos_of_neg hslope_pos (by linarith)
        linarith
      · have hneg : Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) * (pl - plc) < 0 :=
          mul_neg_of_pos_of_neg hslope_pos (by linarith)
        linarith
    · intro hgt
      refine ⟨hrow0, ?_, ?_⟩
      · have hpos : 0 < Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) * (pl - plc) :=
          mul_pos hslope_pos (by linarith)
        linarith
      · have hpos : 0 < Real.sqrt (beta * k) * (2 * (1 - pd) ^ 2 / pd + 1) * (pl - plc) :=
          mul_pos hslope_pos (by linarith)
        linarith
  · intro k beta pd1 pd2 hk0 hbeta0 hpd10 hpd12 hpd21
    unfold gewBulkCriticalCoupling
    have hD1 : 0 < gewPersistenceDenom pd1 := gewPersistenceDenom_pos pd1
    have hD2 : 0 < gewPersistenceDenom pd2 := gewPersistenceDenom_pos pd2
    have heta1_nn : 0 ≤ gewLoopFraction pd1 := gewLoopFraction_nonneg pd1
    have heta2_nn : 0 ≤ gewLoopFraction pd2 := gewLoopFraction_nonneg pd2
    have heta_lt : gewLoopFraction pd2 < gewLoopFraction pd1 := by
      unfold gewLoopFraction
      rw [div_lt_div_iff₀ hD2 hD1]
      unfold gewPersistenceDenom
      have hdiff :
          (1 - pd1) ^ 2 * (1 - pd2 * (1 - pd2)) - (1 - pd2) ^ 2 * (1 - pd1 * (1 - pd1)) =
            (pd2 - pd1) * (1 - pd1 * pd2) := by ring
      have h12 : pd1 * pd2 < 1 := by nlinarith
      have hpos : 0 < (pd2 - pd1) * (1 - pd1 * pd2) := mul_pos (by linarith) (by linarith)
      linarith
    have hsbk : 0 < Real.sqrt (beta * k) := Real.sqrt_pos.mpr (mul_pos hbeta0 hk0)
    have hden1 : 0 < Real.sqrt (beta * k) * (1 + gewLoopFraction pd1) := by positivity
    have hden2 : 0 < Real.sqrt (beta * k) * (1 + gewLoopFraction pd2) := by positivity
    rw [div_lt_div_iff₀ hden1 hden2]
    have h1 : pd1 * (1 + gewLoopFraction pd2) < pd2 * (1 + gewLoopFraction pd1) := by
      calc pd1 * (1 + gewLoopFraction pd2) < pd1 * (1 + gewLoopFraction pd1) :=
            mul_lt_mul_of_pos_left (by linarith) hpd10
        _ < pd2 * (1 + gewLoopFraction pd1) :=
            mul_lt_mul_of_pos_right hpd12 (by linarith)
    nlinarith

theorem solution_saturation_firing_rate_and_dynamic_range :
    StatementSaturationFiringRateAndDynamicRange := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro pd pg hpd0 hpg0
    dsimp only
    unfold saturationRateGeneral saturationRate
    have hden : 0 < pg + (1 + pg) * pd := by positivity
    have hden_ne : pg + (1 + pg) * pd ≠ 0 := ne_of_gt hden
    have hpg_ne : pg ≠ 0 := ne_of_gt hpg0
    have hpd_ne : pd ≠ 0 := ne_of_gt hpd0
    have h3_ne : 1 + 3 * pd ≠ 0 := ne_of_gt (by positivity)
    refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hden_ne, hpg_ne]
      ring
    · field_simp [hden_ne]
      ring
    · field_simp [hden_ne, hpg_ne]
      ring
    · field_simp [h3_ne]
      ring
    · have hinv_ne : pd⁻¹ + 3 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hpd_ne, h3_ne, hinv_ne]
  · intro pd h hpd0 hh0
    dsimp only
    unfold uncoupledResponse poissonInputProb saturationRate
    have hexp_pos : 0 < Real.exp (-h) := Real.exp_pos (-h)
    have hexp_lt : Real.exp (-h) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hph0 : 0 < 1 - Real.exp (-h) := by linarith
    have hph1 : 1 - Real.exp (-h) < 1 := by linarith
    have hden : 0 < pd + (1 + 2 * pd) * (1 - Real.exp (-h)) := by positivity
    have h3 : 0 < 1 + 3 * pd := by positivity
    refine ⟨by positivity, ?_, ?_⟩
    · rw [inv_eq_one_div, div_lt_div_iff₀ hden h3]
      nlinarith
    · field_simp [ne_of_gt hden]
      ring
  · intro pd hpd0
    have ha1_pos : 0 < 9 + 27 * pd := by positivity
    have ha2_pos : 0 < 9 + 28 * pd := by positivity
    have hb1_pos : 0 < 1 + 3 * pd := by positivity
    have hb2_pos : 0 < 1 + 12 * pd := by positivity
    have h01_arg_gt : 1 < (9 + 28 * pd) / (9 + 27 * pd) := by
      rw [one_lt_div ha1_pos]; linarith
    have h09_arg_gt : 1 < (1 + 12 * pd) / (1 + 3 * pd) := by
      rw [one_lt_div hb1_pos]; linarith
    have hh01_pos : 0 < uncoupledH01 pd := Real.log_pos h01_arg_gt
    have hh09_pos : 0 < uncoupledH09 pd := Real.log_pos h09_arg_gt
    have hph01 : poissonInputProb (uncoupledH01 pd) = pd / (9 + 28 * pd) := by
      unfold poissonInputProb uncoupledH01
      rw [Real.exp_neg, Real.exp_log (div_pos ha2_pos ha1_pos), inv_div]
      field_simp [ne_of_gt ha2_pos]
      ring
    have hph09 : poissonInputProb (uncoupledH09 pd) = 9 * pd / (1 + 12 * pd) := by
      unfold poissonInputProb uncoupledH09
      rw [Real.exp_neg, Real.exp_log (div_pos hb2_pos hb1_pos), inv_div]
      field_simp [ne_of_gt hb2_pos]
      ring
    have h01_le : uncoupledH01 pd ≤ pd / (9 + 27 * pd) := by
      unfold uncoupledH01
      have h := Real.log_le_sub_one_of_pos (div_pos ha2_pos ha1_pos)
      have hsub : (9 + 28 * pd) / (9 + 27 * pd) - 1 = pd / (9 + 27 * pd) := by
        field_simp [ne_of_gt ha1_pos]; ring
      linarith
    have h01_ge : pd / (9 + 28 * pd) ≤ uncoupledH01 pd := by
      unfold uncoupledH01
      have h := Real.log_le_sub_one_of_pos (div_pos ha1_pos ha2_pos)
      have hneg : Real.log ((9 + 27 * pd) / (9 + 28 * pd)) =
          -Real.log ((9 + 28 * pd) / (9 + 27 * pd)) := by
        rw [← Real.log_inv, inv_div]
      have hsub : (9 + 27 * pd) / (9 + 28 * pd) - 1 = -(pd / (9 + 28 * pd)) := by
        field_simp [ne_of_gt ha2_pos]; ring
      linarith
    have h09_le : uncoupledH09 pd ≤ 9 * pd / (1 + 3 * pd) := by
      unfold uncoupledH09
      have h := Real.log_le_sub_one_of_pos (div_pos hb2_pos hb1_pos)
      have hsub : (1 + 12 * pd) / (1 + 3 * pd) - 1 = 9 * pd / (1 + 3 * pd) := by
        field_simp [ne_of_gt hb1_pos]; ring
      linarith
    have h09_ge : 9 * pd / (1 + 12 * pd) ≤ uncoupledH09 pd := by
      unfold uncoupledH09
      have h := Real.log_le_sub_one_of_pos (div_pos hb1_pos hb2_pos)
      have hneg : Real.log ((1 + 3 * pd) / (1 + 12 * pd)) =
          -Real.log ((1 + 12 * pd) / (1 + 3 * pd)) := by
        rw [← Real.log_inv, inv_div]
      have hsub : (1 + 3 * pd) / (1 + 12 * pd) - 1 = -(9 * pd / (1 + 12 * pd)) := by
        field_simp [ne_of_gt hb2_pos]; ring
      linarith
    have hrat_gt10 : (10 : ℝ) < uncoupledH09 pd / uncoupledH01 pd := by
      rw [lt_div_iff₀ hh01_pos]
      have h1 : 10 * uncoupledH01 pd ≤ 10 * (pd / (9 + 27 * pd)) := by linarith
      have h2 : 10 * (pd / (9 + 27 * pd)) < 9 * pd / (1 + 12 * pd) := by
        have hl : 10 * (pd / (9 + 27 * pd)) = (10 * pd) / (9 + 27 * pd) := by ring
        rw [hl, div_lt_div_iff₀ ha1_pos hb2_pos]
        nlinarith
      linarith
    have hrat_lt100 : uncoupledH09 pd / uncoupledH01 pd < (100 : ℝ) := by
      rw [div_lt_iff₀ hh01_pos]
      have h1 : 100 * (pd / (9 + 28 * pd)) ≤ 100 * uncoupledH01 pd := by linarith
      have h2 : 9 * pd / (1 + 3 * pd) < 100 * (pd / (9 + 28 * pd)) := by
        have hr : 100 * (pd / (9 + 28 * pd)) = (100 * pd) / (9 + 28 * pd) := by ring
        rw [hr, div_lt_div_iff₀ hb1_pos ha2_pos]
        nlinarith
      linarith
    have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
    refine ⟨hh01_pos, ?_, ?_, ?_, ?_, ?_⟩
    · have := (lt_div_iff₀ hh01_pos).mp hrat_gt10
      linarith
    · unfold uncoupledResponse saturationRate
      rw [hph01]
      have hden : pd + (1 + 2 * pd) * (pd / (9 + 28 * pd)) ≠ 0 := ne_of_gt (by positivity)
      field_simp [ne_of_gt ha2_pos, ne_of_gt hb1_pos, hden]
      ring
    · unfold uncoupledResponse saturationRate
      rw [hph09]
      have hden : pd + (1 + 2 * pd) * (9 * pd / (1 + 12 * pd)) ≠ 0 := ne_of_gt (by positivity)
      field_simp [ne_of_gt hb2_pos, ne_of_gt hb1_pos, hden]
      ring
    · unfold dynamicRangeDB Real.logb
      have hlt : Real.log 10 < Real.log (uncoupledH09 pd / uncoupledH01 pd) :=
        Real.log_lt_log (by norm_num) hrat_gt10
      have h1 : (1 : ℝ) < Real.log (uncoupledH09 pd / uncoupledH01 pd) / Real.log 10 := by
        rw [one_lt_div hlog10_pos]; exact hlt
      linarith
    · unfold dynamicRangeDB Real.logb
      have hlt : Real.log (uncoupledH09 pd / uncoupledH01 pd) < Real.log 100 :=
        Real.log_lt_log (div_pos hh09_pos hh01_pos) hrat_lt100
      have h100 : Real.log (100 : ℝ) = 2 * Real.log 10 := by
        rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      have h2 : Real.log (uncoupledH09 pd / uncoupledH01 pd) / Real.log 10 < 2 := by
        rw [div_lt_iff₀ hlog10_pos, ← h100]
        exact hlt
      linarith
  · intro c m hSat hc0 hm0 hhSat0
    dsimp only
    have hm_ne : m ≠ 0 := ne_of_gt hm0
    have h10_nn : (0 : ℝ) ≤ 1 / 10 := by norm_num
    have h90_nn : (0 : ℝ) ≤ 9 / 10 := by norm_num
    have h01_pow : ((1 / 10 : ℝ) ^ m⁻¹ * hSat) ^ m = (1 / 10 : ℝ) * hSat ^ m := by
      rw [Real.mul_rpow (Real.rpow_nonneg h10_nn _) (le_of_lt hhSat0),
          ← Real.rpow_mul h10_nn, inv_mul_cancel₀ hm_ne, Real.rpow_one]
    have h09_pow : ((9 / 10 : ℝ) ^ m⁻¹ * hSat) ^ m = (9 / 10 : ℝ) * hSat ^ m := by
      rw [Real.mul_rpow (Real.rpow_nonneg h90_nn _) (le_of_lt hhSat0),
          ← Real.rpow_mul h90_nn, inv_mul_cancel₀ hm_ne, Real.rpow_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [h01_pow]; ring
    · rw [h09_pow]; ring
    · unfold dynamicRangeDB
      have hrat : ((9 / 10 : ℝ) ^ m⁻¹ * hSat) / ((1 / 10 : ℝ) ^ m⁻¹ * hSat) = (9 : ℝ) ^ m⁻¹ := by
        rw [mul_div_mul_right _ _ (ne_of_gt hhSat0), ← Real.div_rpow h90_nn h10_nn]
        norm_num
      rw [hrat, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 9)]
      ring
  · intro m1 m2 hm10 hm12
    have hlog9_pos : 0 < Real.logb 10 9 := by
      unfold Real.logb
      exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    exact div_lt_div_of_pos_left (by positivity) hm10 hm12

end BioProblems.SingleNeuronDendriticCriticality
