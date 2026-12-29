import BioProblems.Statements.DualSiteTankyraseLinkerEnergetics

/-!
# Formal Proofs for Deconstruction of Dual-Site Tankyrase Inhibitors & Linker Energetics

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 5 analytical theorem suites:
1. Gibbs-affinity conversion, unit-scale invariance, Cheng-Prusoff fold-potency invariance,
   and assay-temperature sensitivity (`P32`, `Tables 1 & 3`);
2. Ligand Efficiency (LE) heavy-atom-weighted average, incremental group-efficiency dilution vs
   enrichment criterion (`Fig. 2b`), and linked dual-site LE-vs-linker-penalty law;
3. Page-Jencks / Murray-Verdonk dual-site fragment-linking energetics, effective-molarity
   superadditivity equivalence, conformational strain + torsional entropy lower bounds, and
   reconstructed-linker relief (`Table 2`, `Table 3`, `P14`, `P27`);
4. Complete Tables 1-3 quantitative audit for TNKS2 inhibitors `1`, `2`, deconstructed fragments
   `3a-3m`, `4a-4f`, and linker designs `5-10`;
5. Verbatim published errata audit of 5 mathematical/thermodynamic discrepancies verified directly
   against `PMC11997991.xml` and official PMC table/figure plates (`jm4c02845_0002/0005/0006/0007.jpg`).
-/

namespace BioProblems.DualSiteTankyraseLinkerEnergetics

noncomputable section

/-! ### Suite 1: Gibbs-Affinity Conversion, Unit Invariance & Cheng-Prusoff Kinetics -/

theorem solution_gibbs_affinity_and_cheng_prusoff :
    -- (a) Exact free-energy shift from fold-potency ratio & strict monotonicity
    (∀ RT Ki1 Ki2 : ℝ, 0 < RT → 0 < Ki1 → 0 < Ki2 →
      deltaDeltaG (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) =
        -RT * Real.log (foldPotency Ki1 Ki2) ∧
      (deltaGFromKi RT Ki2 < deltaGFromKi RT Ki1 ↔ Ki2 < Ki1) ∧
      (Ki2 < Ki1 ↔ 1 < foldPotency Ki1 Ki2)) ∧
    -- (b) Strict unit-scale invariance of Delta Delta G and fold potency (uM <-> nM <-> M)
    (∀ RT Ki1 Ki2 c : ℝ, 0 < Ki1 → 0 < Ki2 → 0 < c →
      foldPotency (c * Ki1) (c * Ki2) = foldPotency Ki1 Ki2 ∧
      deltaDeltaG (deltaGFromKi RT (c * Ki1)) (deltaGFromKi RT (c * Ki2)) =
        deltaDeltaG (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2)) ∧
    -- (c) Cheng-Prusoff competitive bias & uniform-substrate fold-potency invariance
    (∀ RT IC50_1 IC50_2 S Km : ℝ,
      0 < RT → 0 < IC50_1 → 0 < IC50_2 → 0 < S → 0 < Km →
      0 < chengPrusoffKi IC50_1 S Km ∧
      chengPrusoffKi IC50_1 S Km < IC50_1 ∧
      deltaGFromKi RT (chengPrusoffKi IC50_1 S Km) < deltaGFromKi RT IC50_1 ∧
      foldPotency (chengPrusoffKi IC50_1 S Km) (chengPrusoffKi IC50_2 S Km) =
        foldPotency IC50_1 IC50_2 ∧
      deltaDeltaG (deltaGFromKi RT (chengPrusoffKi IC50_1 S Km))
        (deltaGFromKi RT (chengPrusoffKi IC50_2 S Km)) =
        deltaDeltaG (deltaGFromKi RT IC50_1) (deltaGFromKi RT IC50_2)) ∧
    -- (d) Temperature bias when evaluating Delta G at T_calc (298 K) vs ambient T_assay (295.15 K)
    (∀ R Tassay Tcalc Ki : ℝ, 0 < R → 0 < Tassay → Tassay < Tcalc → 0 < Ki → Ki < 1 →
      deltaGFromKi (R * Tcalc) Ki < deltaGFromKi (R * Tassay) Ki ∧
      deltaGFromKi (R * Tassay) Ki < 0 ∧
      (deltaGFromKi (R * Tcalc) Ki - deltaGFromKi (R * Tassay) Ki) /
        deltaGFromKi (R * Tcalc) Ki = (Tcalc - Tassay) / Tcalc) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro RT Ki1 Ki2 hRT h1 h2
    have hddg : deltaDeltaG (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) =
        -RT * Real.log (foldPotency Ki1 Ki2) := by
      unfold deltaDeltaG deltaGFromKi foldPotency
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2)]
      ring
    refine ⟨hddg, ?_, ?_⟩
    · constructor
      · intro hlt
        have hneg : deltaDeltaG (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) < 0 := by
          unfold deltaDeltaG; linarith
        rw [hddg] at hneg
        have hl : 0 < Real.log (foldPotency Ki1 Ki2) := by nlinarith
        have hgt1 : 1 < foldPotency Ki1 Ki2 := by
          refine (Real.log_pos_iff ?_).mp hl
          unfold foldPotency; positivity
        unfold foldPotency at hgt1
        exact (one_lt_div h2).mp hgt1
      · intro hlt
        have hgt1 : 1 < foldPotency Ki1 Ki2 := by
          unfold foldPotency; exact (one_lt_div h2).mpr hlt
        have hl : 0 < Real.log (foldPotency Ki1 Ki2) := Real.log_pos hgt1
        have hneg : deltaDeltaG (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) < 0 := by
          rw [hddg]; nlinarith
        unfold deltaDeltaG at hneg; linarith
    · unfold foldPotency
      exact (one_lt_div h2).symm
  · intro RT Ki1 Ki2 c h1 h2 hc
    have hfp : foldPotency (c * Ki1) (c * Ki2) = foldPotency Ki1 Ki2 := by
      unfold foldPotency
      field_simp [ne_of_gt h2, ne_of_gt hc]
    refine ⟨hfp, ?_⟩
    unfold deltaDeltaG deltaGFromKi
    rw [Real.log_mul (ne_of_gt hc) (ne_of_gt h1), Real.log_mul (ne_of_gt hc) (ne_of_gt h2)]
    ring
  · intro RT IC50_1 IC50_2 S Km hRT h1 h2 hS hKm
    have hden_gt1 : 1 < 1 + S / Km := by
      have : 0 < S / Km := div_pos hS hKm
      linarith
    have hden_pos : 0 < 1 + S / Km := by linarith
    have hKi1_pos : 0 < chengPrusoffKi IC50_1 S Km := by
      unfold chengPrusoffKi; exact div_pos h1 hden_pos
    have hKi1_lt : chengPrusoffKi IC50_1 S Km < IC50_1 := by
      unfold chengPrusoffKi
      exact (div_lt_iff₀ hden_pos).mpr (by nlinarith)
    have hdG_lt : deltaGFromKi RT (chengPrusoffKi IC50_1 S Km) < deltaGFromKi RT IC50_1 := by
      unfold deltaGFromKi chengPrusoffKi
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt hden_pos)]
      have hl : 0 < Real.log (1 + S / Km) := Real.log_pos hden_gt1
      nlinarith
    have hfp : foldPotency (chengPrusoffKi IC50_1 S Km) (chengPrusoffKi IC50_2 S Km) =
        foldPotency IC50_1 IC50_2 := by
      unfold foldPotency chengPrusoffKi
      field_simp [ne_of_gt h2, ne_of_gt hden_pos]
    have hddg : deltaDeltaG (deltaGFromKi RT (chengPrusoffKi IC50_1 S Km))
        (deltaGFromKi RT (chengPrusoffKi IC50_2 S Km)) =
        deltaDeltaG (deltaGFromKi RT IC50_1) (deltaGFromKi RT IC50_2) := by
      unfold deltaDeltaG deltaGFromKi chengPrusoffKi
      rw [Real.log_div (ne_of_gt h1) (ne_of_gt hden_pos),
          Real.log_div (ne_of_gt h2) (ne_of_gt hden_pos)]
      ring
    exact ⟨hKi1_pos, hKi1_lt, hdG_lt, hfp, hddg⟩
  · intro R Tassay Tcalc Ki hR hTa hlt hKi_pos hKi_lt1
    have hlog_neg : Real.log Ki < 0 := Real.log_neg hKi_pos hKi_lt1
    have hTc_pos : 0 < Tcalc := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold deltaGFromKi
      have h1 : 0 < R * (Tcalc - Tassay) := mul_pos hR (by linarith)
      nlinarith
    · unfold deltaGFromKi
      have h1 : 0 < R * Tassay := mul_pos hR hTa
      nlinarith
    · unfold deltaGFromKi
      have hneR : R ≠ 0 := ne_of_gt hR
      have hneTc : Tcalc ≠ 0 := ne_of_gt hTc_pos
      have hneLog : Real.log Ki ≠ 0 := ne_of_lt hlog_neg
      field_simp [hneR, hneTc, hneLog]

/-! ### Suite 2: Ligand Efficiency Weighted-Average, Dilution & Linked-Fragment Law (`Fig. 2b`) -/

theorem solution_ligand_efficiency_weighted_average_and_dilution :
    -- (a) Exact heavy-atom-weighted average law for fragment growth
    (∀ (dG1 dG2 : ℝ) (n1 dN : ℕ), 0 < n1 → 0 < dN →
      ligandEfficiency dG2 (n1 + dN) =
        ((n1 : ℝ) / ((n1 + dN : ℕ) : ℝ)) * ligandEfficiency dG1 n1 +
        ((dN : ℝ) / ((n1 + dN : ℕ) : ℝ)) * groupEfficiency (deltaDeltaG dG1 dG2) dN) ∧
    -- (b) Exact dilution vs enrichment criterion explaining opposing NI vs cryptic ADE trends
    (∀ (dG1 dG2 : ℝ) (n1 dN : ℕ), 0 < n1 → 0 < dN →
      (ligandEfficiency dG2 (n1 + dN) < ligandEfficiency dG1 n1 ↔
        groupEfficiency (deltaDeltaG dG1 dG2) dN < ligandEfficiency dG1 n1) ∧
      (ligandEfficiency dG1 n1 < ligandEfficiency dG2 (n1 + dN) ↔
        ligandEfficiency dG1 n1 < groupEfficiency (deltaDeltaG dG1 dG2) dN)) ∧
    -- (c) Exact dual-site single-bond linking LE identity & superadditivity threshold
    (∀ (dG1 dG2 dGfinal : ℝ) (n1 n2 : ℕ), 0 < n1 → 0 < n2 →
      let weightedMean :=
        ((n1 : ℝ) / ((n1 + n2 : ℕ) : ℝ)) * ligandEfficiency dG1 n1 +
        ((n2 : ℝ) / ((n1 + n2 : ℕ) : ℝ)) * ligandEfficiency dG2 n2
      ligandEfficiency dGfinal (n1 + n2) =
        weightedMean - deltaGLink dGfinal dG1 dG2 / (kjPerKcal * ((n1 + n2 : ℕ) : ℝ)) ∧
      (weightedMean < ligandEfficiency dGfinal (n1 + n2) ↔ deltaGLink dGfinal dG1 dG2 < 0) ∧
      (ligandEfficiency dGfinal (n1 + n2) < weightedMean ↔ 0 < deltaGLink dGfinal dG1 dG2)) := by
  have hwt : ∀ (dG1 dG2 : ℝ) (n1 dN : ℕ), 0 < n1 → 0 < dN →
      ligandEfficiency dG2 (n1 + dN) =
        ((n1 : ℝ) / ((n1 + dN : ℕ) : ℝ)) * ligandEfficiency dG1 n1 +
        ((dN : ℝ) / ((n1 + dN : ℕ) : ℝ)) * groupEfficiency (deltaDeltaG dG1 dG2) dN := by
    intro dG1 dG2 n1 dN hn1 hdN
    have hn1' : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
    have hdN' : (dN : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdN)
    have hsum' : (n1 : ℝ) + (dN : ℝ) ≠ 0 := by positivity
    unfold ligandEfficiency groupEfficiency deltaDeltaG kjPerKcal
    rw [Nat.cast_add]
    field_simp [hn1', hdN', hsum']
    ring
  refine ⟨hwt, ?_, ?_⟩
  · intro dG1 dG2 n1 dN hn1 hdN
    have hsum_pos : (0 : ℝ) < (n1 : ℝ) + (dN : ℝ) := by positivity
    have hdN_pos : (0 : ℝ) < (dN : ℝ) := Nat.cast_pos.mpr hdN
    have hdiff : ligandEfficiency dG2 (n1 + dN) - ligandEfficiency dG1 n1 =
        ((dN : ℝ) / ((n1 : ℝ) + (dN : ℝ))) *
          (groupEfficiency (deltaDeltaG dG1 dG2) dN - ligandEfficiency dG1 n1) := by
      rw [hwt dG1 dG2 n1 dN hn1 hdN, Nat.cast_add]
      field_simp [ne_of_gt hsum_pos]
      ring
    have hw_pos : 0 < (dN : ℝ) / ((n1 : ℝ) + (dN : ℝ)) := div_pos hdN_pos hsum_pos
    constructor
    · constructor <;> intro h <;> nlinarith
    · constructor <;> intro h <;> nlinarith
  · intro dG1 dG2 dGfinal n1 n2 hn1 hn2
    dsimp only
    have hn1' : (n1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn1)
    have hn2' : (n2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn2)
    have hsum_pos : (0 : ℝ) < ((n1 + n2 : ℕ) : ℝ) := by
      rw [Nat.cast_add]; positivity
    have hden_pos : 0 < kjPerKcal * ((n1 + n2 : ℕ) : ℝ) := by
      unfold kjPerKcal; positivity
    have heq : ligandEfficiency dGfinal (n1 + n2) =
        (((n1 : ℝ) / ((n1 + n2 : ℕ) : ℝ)) * ligandEfficiency dG1 n1 +
          ((n2 : ℝ) / ((n1 + n2 : ℕ) : ℝ)) * ligandEfficiency dG2 n2) -
        deltaGLink dGfinal dG1 dG2 / (kjPerKcal * ((n1 + n2 : ℕ) : ℝ)) := by
      unfold ligandEfficiency deltaGLink kjPerKcal
      rw [Nat.cast_add]
      have hsum_ne : (n1 : ℝ) + (n2 : ℝ) ≠ 0 := by positivity
      field_simp [hn1', hn2', hsum_ne]
      ring
    refine ⟨heq, ?_, ?_⟩
    · rw [heq]
      constructor
      · intro h
        have hneg : deltaGLink dGfinal dG1 dG2 / (kjPerKcal * ((n1 + n2 : ℕ) : ℝ)) < 0 := by linarith
        exact (div_neg_iff.mp hneg).elim (fun h1 => absurd h1.2 (not_lt.mpr (le_of_lt hden_pos)))
          (fun h2 => h2.1)
      · intro h
        have hneg : deltaGLink dGfinal dG1 dG2 / (kjPerKcal * ((n1 + n2 : ℕ) : ℝ)) < 0 :=
          div_neg_of_neg_of_pos h hden_pos
        linarith
    · rw [heq]
      constructor
      · intro h
        have hpos : 0 < deltaGLink dGfinal dG1 dG2 / (kjPerKcal * ((n1 + n2 : ℕ) : ℝ)) := by linarith
        exact (div_pos_iff.mp hpos).elim (fun h1 => h1.1)
          (fun h2 => absurd h2.2 (not_lt.mpr (le_of_lt hden_pos)))
      · intro h
        have hpos : 0 < deltaGLink dGfinal dG1 dG2 / (kjPerKcal * ((n1 + n2 : ℕ) : ℝ)) :=
          div_pos h hden_pos
        linarith

/-! ### Suite 3: Page-Jencks Dual-Site Linker Energetics, Superadditivity & Strain Lower Bounds -/

theorem solution_page_jencks_linker_energetics_and_strain_bounds :
    -- (a) Exact thermodynamic equivalence of Delta G_link, linking coeff E, and effective molarity C_eff
    (∀ RT KiFinal Ki1 Ki2 : ℝ, 0 < RT → 0 < KiFinal → 0 < Ki1 → 0 < Ki2 →
      deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) =
        RT * Real.log (linkingCoeff KiFinal Ki1 Ki2) ∧
      deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) =
        -RT * Real.log (effectiveMolarity KiFinal Ki1 Ki2) ∧
      (deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) < 0 ↔
        KiFinal < Ki1 * Ki2) ∧
      (KiFinal < Ki1 * Ki2 ↔ 1 < effectiveMolarity KiFinal Ki1 Ki2) ∧
      (0 < deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) ↔
        Ki1 * Ki2 < KiFinal) ∧
      (deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) = 0 ↔
        KiFinal = Ki1 * Ki2)) ∧
    -- (b) Page-Jencks / Murray-Verdonk strain + torsional entropy lower bound (dG_RB <= -15 kJ/mol)
    (∀ dGRB dGstrain dGrot dGint dGlink : ℝ,
      dGlink = linkerStrainDecomposition dGRB dGstrain dGrot dGint →
      dGRB ≤ -15 → dGint ≤ 0 →
      dGlink + 15 ≤ dGstrain + dGrot) ∧
    -- (c) Reconstructed-linker relief identity & residual strain in Table 3 compounds 6, 8, 7
    ((∀ dG1 dG2 dGparent dGnew : ℝ,
        deltaGLink dGnew dG1 dG2 - deltaGLink dGparent dG1 dG2 = deltaDeltaG dGparent dGnew) ∧
      deltaDeltaG (table3Data .c1).dG_pub (table3Data .c6).dG_pub = -454 / 100 ∧
      deltaGLink (table3Data .c6).dG_pub (table1Data .c3h).dG_pub (table1Data .c3j).dG_pub = 66 / 100 ∧
      0 < deltaGLink (table3Data .c6).dG_pub (table1Data .c3h).dG_pub (table1Data .c3j).dG_pub ∧
      deltaDeltaG (table3Data .c1).dG_pub (table3Data .c8).dG_pub = -41 / 10 ∧
      deltaGLink (table3Data .c8).dG_pub (table1Data .c3h).dG_pub (table1Data .c3j).dG_pub = 11 / 10 ∧
      deltaDeltaG (table3Data .c1).dG_pub (table3Data .c7).dG_pub = 69 / 10 ∧
      deltaDeltaG (table3Data .c7).dG_pub (table3Data .c8).dG_pub = -110 / 10) := by
  refine ⟨?_, ?_, ?_⟩
  · intro RT KiFinal Ki1 Ki2 hRT hF h1 h2
    have h12_pos : 0 < Ki1 * Ki2 := mul_pos h1 h2
    have hE_eq : deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) =
        RT * Real.log (linkingCoeff KiFinal Ki1 Ki2) := by
      unfold deltaGLink deltaGFromKi linkingCoeff
      rw [Real.log_div (ne_of_gt hF) (ne_of_gt h12_pos),
          Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
      ring
    have hC_eq : deltaGLink (deltaGFromKi RT KiFinal) (deltaGFromKi RT Ki1) (deltaGFromKi RT Ki2) =
        -RT * Real.log (effectiveMolarity KiFinal Ki1 Ki2) := by
      unfold deltaGLink deltaGFromKi effectiveMolarity
      rw [Real.log_div (ne_of_gt h12_pos) (ne_of_gt hF),
          Real.log_mul (ne_of_gt h1) (ne_of_gt h2)]
      ring
    have hE_pos : 0 < linkingCoeff KiFinal Ki1 Ki2 := by
      unfold linkingCoeff; exact div_pos hF h12_pos
    refine ⟨hE_eq, hC_eq, ?_, ?_, ?_, ?_⟩
    · rw [hE_eq]
      constructor
      · intro hneg
        have hl : Real.log (linkingCoeff KiFinal Ki1 Ki2) < 0 := by nlinarith
        have hlt1 : linkingCoeff KiFinal Ki1 Ki2 < 1 := (Real.log_neg_iff hE_pos).mp hl
        unfold linkingCoeff at hlt1
        exact (div_lt_one h12_pos).mp hlt1
      · intro hlt
        have hlt1 : linkingCoeff KiFinal Ki1 Ki2 < 1 := by
          unfold linkingCoeff; exact (div_lt_one h12_pos).mpr hlt
        exact mul_neg_of_pos_of_neg hRT (Real.log_neg hE_pos hlt1)
    · unfold effectiveMolarity
      exact (one_lt_div hF).symm
    · rw [hE_eq]
      constructor
      · intro hpos
        have hl : 0 < Real.log (linkingCoeff KiFinal Ki1 Ki2) := by nlinarith
        have hgt1 : 1 < linkingCoeff KiFinal Ki1 Ki2 := (Real.log_pos_iff (le_of_lt hE_pos)).mp hl
        unfold linkingCoeff at hgt1
        exact (one_lt_div h12_pos).mp hgt1
      · intro hlt
        have hgt1 : 1 < linkingCoeff KiFinal Ki1 Ki2 := by
          unfold linkingCoeff; exact (one_lt_div h12_pos).mpr hlt
        exact mul_pos hRT (Real.log_pos hgt1)
    · rw [hE_eq]
      constructor
      · intro h0
        have hl : Real.log (linkingCoeff KiFinal Ki1 Ki2) = 0 := by
          rcases mul_eq_zero.mp h0 with hRT0 | hlog0
          · exact absurd hRT0 (ne_of_gt hRT)
          · exact hlog0
        have heq1 : linkingCoeff KiFinal Ki1 Ki2 = 1 := by
          rcases Real.log_eq_zero.mp hl with h | h | h
          · exact absurd h (ne_of_gt hE_pos)
          · exact h
          · linarith
        unfold linkingCoeff at heq1
        exact (div_eq_one_iff_eq (ne_of_gt h12_pos)).mp heq1
      · intro heq
        have heq1 : linkingCoeff KiFinal Ki1 Ki2 = 1 := by
          unfold linkingCoeff; exact (div_eq_one_iff_eq (ne_of_gt h12_pos)).mpr heq
        rw [heq1, Real.log_one, mul_zero]
  · intro dGRB dGstrain dGrot dGint dGlink hdec hRB hint
    unfold linkerStrainDecomposition at hdec
    linarith
  · refine ⟨fun dG1 dG2 dGparent dGnew => by unfold deltaGLink deltaDeltaG; ring, ?_⟩
    unfold deltaDeltaG deltaGLink table3Data table1Data
    norm_num

/-! ### Suite 4: Complete Tables 1-3 TNKS2 Quantitative Audit (`PMC11997991`) -/

theorem solution_tables1_to_3_tnks2_quantitative_audit :
    -- (a) Exact heavy-atom conservation across ALL 5 Table 2 single-bond virtual linkings
    (∀ p : Table2Pair,
      (table1Data (table2Data p).frag1).nHA + (table1Data (table2Data p).frag2).nHA =
        (table1Data (table2Data p).finalLig).nHA) ∧
    -- (b) Exact Table 2 Delta G_link closure & positive subadditivity on 4 of 5 rows
    (∀ p : Table2Pair, p ≠ .p3d_3m_1 →
      deltaGLink (table2Data p).dGFinal (table2Data p).dG1 (table2Data p).dG2 =
        (table2Data p).dGLinkPub ∧
      0 < (table2Data p).dGLinkPub) ∧
    -- (c) Opposing NI-pocket (rising LE) vs cryptic ADE-pocket (falling LE) exact 298 K trajectories
    (ligandEfficiency (table1Data .c1).dG_pub (table1Data .c1).nHA <
        ligandEfficiency (table1Data .c3a).dG_pub (table1Data .c3a).nHA ∧
      ligandEfficiency (table1Data .c3a).dG_pub (table1Data .c3a).nHA <
        ligandEfficiency (table1Data .c3b).dG_pub (table1Data .c3b).nHA ∧
      ligandEfficiency (table1Data .c3b).dG_pub (table1Data .c3b).nHA <
        ligandEfficiency (table1Data .c3c).dG_pub (table1Data .c3c).nHA ∧
      ligandEfficiency (table1Data .c3c).dG_pub (table1Data .c3c).nHA <
        ligandEfficiency (table1Data .c3d).dG_pub (table1Data .c3d).nHA ∧
      ligandEfficiency (table1Data .c3d).dG_pub (table1Data .c3d).nHA <
        ligandEfficiency (table1Data .c3e).dG_pub (table1Data .c3e).nHA ∧
      ligandEfficiency (table1Data .c3e).dG_pub (table1Data .c3e).nHA <
        ligandEfficiency (table1Data .c3f).dG_pub (table1Data .c3f).nHA ∧
      ligandEfficiency (table1Data .c3f).dG_pub (table1Data .c3f).nHA <
        ligandEfficiency (table1Data .c3g).dG_pub (table1Data .c3g).nHA ∧
      ligandEfficiency (table1Data .c3m).dG_pub (table1Data .c3m).nHA <
        ligandEfficiency (table1Data .c3l).dG_pub (table1Data .c3l).nHA ∧
      ligandEfficiency (table1Data .c3l).dG_pub (table1Data .c3l).nHA <
        ligandEfficiency (table1Data .c3k).dG_pub (table1Data .c3k).nHA ∧
      ligandEfficiency (table1Data .c3k).dG_pub (table1Data .c3k).nHA <
        ligandEfficiency (table1Data .c3j).dG_pub (table1Data .c3j).nHA ∧
      ligandEfficiency (table1Data .c3j).dG_pub (table1Data .c3j).nHA <
        ligandEfficiency (table1Data .c3i).dG_pub (table1Data .c3i).nHA ∧
      ligandEfficiency (table1Data .c3i).dG_pub (table1Data .c3i).nHA <
        ligandEfficiency (table1Data .c1).dG_pub (table1Data .c1).nHA) ∧
    -- (d) Quinoline (2, 4a-4c) vs o-methoxyphenyl (1, 3i-3k) ADE-pocket potency advantage
    (foldPotency (table1Data .c1).ki_uM (table1Data .c2).ki_uM = 265 / 19 ∧
      deltaDeltaG (table1Data .c1).dG_pub (table1Data .c2).dG_pub = -65 / 10 ∧
      (table1Data .c4a).ki_uM < (table1Data .c3i).ki_uM ∧
      (table1Data .c4b).ki_uM < (table1Data .c3j).ki_uM ∧
      (table1Data .c4c).ki_uM < (table1Data .c3k).ki_uM) ∧
    -- (e) Complete Table 3 potency ordering & stereoselectivity ratios (1, 5-10)
    ((table3Data .c6).ki_uM < (table3Data .c8).ki_uM ∧
      (table3Data .c8).ki_uM < (table3Data .c10).ki_uM ∧
      (table3Data .c10).ki_uM < (table3Data .c1).ki_uM ∧
      (table3Data .c1).ki_uM < (table3Data .c5).ki_uM ∧
      (table3Data .c5).ki_uM < (table3Data .c9).ki_uM ∧
      (table3Data .c9).ki_uM < (table3Data .c7).ki_uM ∧
      foldPotency (table3Data .c5).ki_uM (table3Data .c6).ki_uM = 176 / 17 ∧
      (10 : ℝ) < foldPotency (table3Data .c5).ki_uM (table3Data .c6).ki_uM ∧
      foldPotency (table3Data .c7).ki_uM (table3Data .c8).ki_uM = 868 / 10 ∧
      foldPotency (table3Data .c9).ki_uM (table3Data .c10).ki_uM = 95 / 17 ∧
      foldPotency (table3Data .c1).ki_uM (table3Data .c8).ki_uM = 53 / 10) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p
    cases p <;> decide
  · intro p hp
    cases p <;> first | exact absurd rfl hp | (unfold deltaGLink table2Data; norm_num)
  · unfold ligandEfficiency kjPerKcal table1Data
    norm_num
  · unfold foldPotency deltaDeltaG table1Data
    norm_num
  · unfold foldPotency table3Data
    norm_num

/-! ### Suite 5: Verbatim Published Errata Audit (`PMC11997991.xml` & Tables 1-3 / Fig. 2) -/

theorem solution_verbatim_published_errata_audit :
    -- Erratum 1 (Abstract vs Table 3 & P24): enzymatic (6.24x) and cellular (7.46x) gains transposed
    (foldPotency (table3Data .c1).ki_uM (table3Data .c6).ki_uM = 106 / 17 ∧
      (62 / 10 : ℝ) < foldPotency (table3Data .c1).ki_uM (table3Data .c6).ki_uM ∧
      foldPotency (table3Data .c1).ki_uM (table3Data .c6).ki_uM < 63 / 10 ∧
      foldPotency cellIC50_nM_c1 cellIC50_nM_c6 = 530 / 71 ∧
      (74 / 10 : ℝ) < foldPotency cellIC50_nM_c1 cellIC50_nM_c6 ∧
      foldPotency cellIC50_nM_c1 cellIC50_nM_c6 < 75 / 10) ∧
    -- Erratum 2 (Table 2 Row 3 & P14): 3d + 3m -> 1 exact Delta G_link = -0.2 != -0.3 printed
    (deltaGLink (table2Data .p3d_3m_1).dGFinal (table2Data .p3d_3m_1).dG1
        (table2Data .p3d_3m_1).dG2 = -2 / 10 ∧
      (table2Data .p3d_3m_1).dGLinkPub = -3 / 10 ∧
      deltaGLink (table2Data .p3d_3m_1).dGFinal (table2Data .p3d_3m_1).dG1
        (table2Data .p3d_3m_1).dG2 ≠ (table2Data .p3d_3m_1).dGLinkPub) ∧
    -- Erratum 3 (P14 vs Tables 1-2): compound 2 Delta G_final = -47.4 gives +6.4 != +5.8 kJ/mol
    (deltaGLink p14PrintedDG_c2 (table1Data .c3h).dG_pub (table1Data .c4b).dG_pub = 64 / 10 ∧
      (table2Data .p3h_4b_2).dGLinkPub = 58 / 10 ∧
      p14PrintedDG_c2 ≠ (table1Data .c2).dG_pub ∧
      deltaGLink (table1Data .c2).dG_pub (table1Data .c3h).dG_pub (table1Data .c4b).dG_pub =
        (table2Data .p3h_4b_2).dGLinkPub) ∧
    -- Erratum 4 (Tables 1 & 3, Fig. 2): LE discrepancies on 7 (0.2297->0.23 vs 0.22), 6 vs 5,
    --           3b (Table 1 0.32 vs Fig. 2 0.33), 6 Table 1 rows shifted by RT=0.6 vs 298 K,
    --           and identical Ki=27 uM for 3d & 3i yielding distinct dG (-26.0 vs -26.1)
    ((229 / 1000 : ℝ) < ligandEfficiency (table3Data .c7).dG_pub (table3Data .c7).nHA ∧
      (table3Data .c7).le_pub = 22 / 100 ∧
      (275 / 1000 : ℝ) < ligandEfficiency (table3Data .c6).dG_pub (table3Data .c6).nHA ∧
      (table3Data .c6).le_pub = 27 / 100 ∧
      (table1Data .c3b).le_pub ≠ fig2LE_3b ∧
      ligandEfficiency (table1Data .c3c).dG_pub (table1Data .c3c).nHA <
        (table1Data .c3c).le_pub - 5 / 1000 ∧
      ligandEfficiency (table1Data .c3e).dG_pub (table1Data .c3e).nHA <
        (table1Data .c3e).le_pub - 5 / 1000 ∧
      ligandEfficiency (table1Data .c3f).dG_pub (table1Data .c3f).nHA <
        (table1Data .c3f).le_pub - 5 / 1000 ∧
      ligandEfficiency (table1Data .c3g).dG_pub (table1Data .c3g).nHA <
        (table1Data .c3g).le_pub - 5 / 1000 ∧
      ligandEfficiency (table1Data .c3h).dG_pub (table1Data .c3h).nHA <
        (table1Data .c3h).le_pub - 5 / 1000 ∧
      ligandEfficiency (table1Data .c4a).dG_pub (table1Data .c4a).nHA <
        (table1Data .c4a).le_pub - 5 / 1000 ∧
      (table1Data .c3d).ki_uM = (table1Data .c3i).ki_uM ∧
      (table1Data .c3d).dG_pub ≠ (table1Data .c3i).dG_pub) ∧
    -- Erratum 5 (P12): inverted Ki direction on ADE growth (3m->3i->1 and 4c->4a->2 decrease Ki)
    ((table1Data .c1).ki_uM < (table1Data .c3i).ki_uM ∧
      (table1Data .c3i).ki_uM < (table1Data .c3j).ki_uM ∧
      (table1Data .c3j).ki_uM < (table1Data .c3k).ki_uM ∧
      (table1Data .c3k).ki_uM < (table1Data .c3l).ki_uM ∧
      (table1Data .c3l).ki_uM < (table1Data .c3m).ki_uM ∧
      (table1Data .c2).ki_uM < (table1Data .c4a).ki_uM ∧
      (table1Data .c4a).ki_uM < (table1Data .c4b).ki_uM ∧
      (table1Data .c4b).ki_uM = (table1Data .c4c).ki_uM ∧
      (table1Data .c4c).nHA < (table1Data .c4b).nHA ∧
      (table1Data .c4b).nHA < (table1Data .c4a).nHA ∧
      (table1Data .c4a).nHA < (table1Data .c2).nHA) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold foldPotency table3Data cellIC50_nM_c1 cellIC50_nM_c6
    norm_num
  · unfold deltaGLink table2Data
    norm_num
  · unfold deltaGLink p14PrintedDG_c2 table1Data table2Data
    norm_num
  · unfold ligandEfficiency kjPerKcal table3Data table1Data fig2LE_3b
    norm_num
  · unfold table1Data
    norm_num

end

end BioProblems.DualSiteTankyraseLinkerEnergetics
