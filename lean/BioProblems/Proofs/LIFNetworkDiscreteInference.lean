import BioProblems.Statements.LIFNetworkDiscreteInference

/-!
# Proofs for Probabilistic Inference in Discrete Spaces in Networks of LIF Neurons

Complete machine-checked Lean 4 proofs for Dimitri Probst, Mihai A. Petrovici, Ilja Bytschok,
Johannes Bill, Dejan Pecevski, Johannes Schemmel, and Karlheinz Meier (2015),
*Frontiers in Computational Neuroscience* 9:13 (DOI:10.3389/fncom.2015.00013),
arXiv:1410.5212 (`q-bio.NC`).
-/

namespace BioProblems.LIFNetworkDiscreteInference

/-! ### Auxiliary Analysis & Algebra Helpers -/

private lemma tendsto_neg_mul_atBot {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun M : ℝ => -c * M) Filter.atTop Filter.atBot := by
  rw [Filter.tendsto_atTop_atBot]
  intro b
  refine ⟨(-b) / c, fun M hM => ?_⟩
  have h1 : -b ≤ M * c := (div_le_iff₀ hc).mp hM
  linarith

private lemma tendsto_pos_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun M : ℝ => c * M) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨b / c, fun M hM => ?_⟩
  have h1 : b ≤ M * c := (div_le_iff₀ hc).mp hM
  linarith

private lemma tendsto_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun M : ℝ => Real.exp (-c * M)) Filter.atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_neg_mul_atBot hc)

private lemma tendsto_exp_pos_mul_atTop {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun M : ℝ => Real.exp (c * M)) Filter.atTop Filter.atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_pos_mul_atTop hc)

private lemma one_le_prod_of_ge_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hfa : 1 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hft : 1 ≤ ∏ i ∈ t, f i := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma one_lt_prod_of_gt_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 < f i) :
    1 < ∏ i ∈ s, f i := by
  obtain ⟨a, ha⟩ := hs
  rw [← Finset.mul_prod_erase s f ha]
  have hfa : 1 < f a := hf a ha
  have hrest : 1 ≤ ∏ i ∈ s.erase a, f i :=
    one_le_prod_of_ge_one (s.erase a) f fun i hi => le_of_lt (hf i (Finset.mem_of_mem_erase hi))
  nlinarith

private lemma hammingDist_eq_zero_iff {n : ℕ} (Z z : Fin n → Bool) :
    hammingDist Z z = 0 ↔ Z = z := by
  unfold hammingDist
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    funext i
    by_contra hne
    exact h (Finset.mem_univ i) hne
  · intro h i _
    rw [h]
    exact not_not.mpr rfl

private lemma hammingDist_pos_of_ne {n : ℕ} {Z z : Fin n → Bool} (hne : Z ≠ z) :
    0 < hammingDist Z z := by
  exact Nat.pos_of_ne_zero (fun h0 => hne ((hammingDist_eq_zero_iff Z z).mp h0))

private lemma coupling_plus_bias_hamming {n : ℕ} (M : ℝ) (Φ : (Fin n → Bool) → ℝ)
    (Z z : Fin n → Bool) :
    auxCouplingV M (-M) Z z + auxBiasA M Φ z =
      Real.log (Φ z - 1) - (hammingDist Z z : ℝ) * M := by
  unfold auxCouplingV auxBiasA l1Norm hammingDist
  have hterm : ∀ i : Fin n,
      b2r (Z i) * (if z i then M else -M) - b2r (z i) * M =
        -(if Z i ≠ z i then (1 : ℝ) else 0) * M := by
    intro i
    cases Z i <;> cases z i <;> simp [b2r]
  have hsum :
      (∑ i : Fin n, b2r (Z i) * (if z i then M else -M)) -
        (∑ i : Fin n, b2r (z i)) * M =
      -((Finset.univ.filter fun i : Fin n => Z i ≠ z i).card : ℝ) * M := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc ∑ i : Fin n, (b2r (Z i) * (if z i then M else -M) - b2r (z i) * M)
        = ∑ i : Fin n, -(if Z i ≠ z i then (1 : ℝ) else 0) * M := by
            refine Finset.sum_congr rfl fun i _ => hterm i
      _ = -(∑ i : Fin n, (if Z i ≠ z i then (1 : ℝ) else 0)) * M := by
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      _ = -((Finset.univ.filter fun i : Fin n => Z i ≠ z i).card : ℝ) * M := by
            rw [Finset.sum_boole]
  linarith

private lemma logistic_pos (v : ℝ) : 0 < logistic v := by
  unfold logistic
  positivity

private lemma logistic_lt_one (v : ℝ) : logistic v < 1 := by
  unfold logistic
  have hexp : 0 < Real.exp (-v) := Real.exp_pos (-v)
  rw [div_lt_one (by linarith)]
  linarith

private lemma one_sub_logistic (v : ℝ) :
    1 - logistic v = Real.exp (-v) / (1 + Real.exp (-v)) := by
  unfold logistic
  have hden : 1 + Real.exp (-v) ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma hasDerivAt_logistic (v : ℝ) :
    HasDerivAt logistic (logistic v * (1 - logistic v)) v := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-v)) v := by
    have hneg : HasDerivAt (fun x : ℝ => -x) (-1) v := (hasDerivAt_id v).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-v) * (-1)) v :=
      Real.hasDerivAt_exp (-v) |>.comp v hneg
    simpa [mul_neg_one] using hexp.const_add 1
  have hden : 1 + Real.exp (-v) ≠ 0 := by positivity
  have hinv := h1.inv hden
  have hfun : (fun x : ℝ => 1 + Real.exp (-x))⁻¹ = logistic := by
    funext x; simp [logistic]
  rw [hfun] at hinv
  refine hinv.congr_deriv ?_
  unfold logistic
  field_simp [hden]
  ring

private lemma tau_exp_factor_strictMono (τref : ℝ) (hτref : 0 < τref) :
    StrictMonoOn (fun τ : ℝ => τ * (1 - Real.exp (-τref / τ))) (Set.Ioi 0) := by
  have hderiv : ∀ τ : ℝ, 0 < τ →
      HasDerivAt (fun x : ℝ => x * (1 - Real.exp (-τref / x)))
        (1 - (1 + τref / τ) * Real.exp (-τref / τ)) τ := by
    intro τ hτ
    have hτne : τ ≠ 0 := ne_of_gt hτ
    have harg : HasDerivAt (fun x : ℝ => -τref / x) (τref / τ ^ 2) τ := by
      have hdiv := (hasDerivAt_const τ (-τref)).div (hasDerivAt_id τ) hτne
      refine hdiv.congr_deriv ?_
      simp only [id_eq]
      ring
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-τref / x))
        (Real.exp (-τref / τ) * (τref / τ ^ 2)) τ :=
      (Real.hasDerivAt_exp (-τref / τ)).comp τ harg
    have hsub : HasDerivAt (fun x : ℝ => 1 - Real.exp (-τref / x))
        (-(Real.exp (-τref / τ) * (τref / τ ^ 2))) τ :=
      (hexp.const_sub 1).congr_deriv (by ring)
    have hmul := (hasDerivAt_id τ).mul hsub
    refine hmul.congr_deriv ?_
    simp only [id_eq]
    field_simp [hτne]
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro τ hτ
    exact (hderiv τ hτ).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Ioi] at hτ
    rw [(hderiv τ hτ).deriv]
    have hx : 0 < τref / τ := div_pos hτref hτ
    have hlt : 1 + τref / τ < Real.exp (τref / τ) := by
      have h := Real.add_one_lt_exp (ne_of_gt hx)
      linarith
    have hprod : (1 + τref / τ) * Real.exp (-τref / τ) < 1 := by
      have h1 : (1 + τref / τ) * Real.exp (-τref / τ) <
          Real.exp (τref / τ) * Real.exp (-τref / τ) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      have h2 : Real.exp (τref / τ) * Real.exp (-τref / τ) = 1 := by
        rw [← Real.exp_add]
        have hzero : τref / τ + -τref / τ = 0 := by ring
        rw [hzero, Real.exp_zero]
      linarith
    linarith

/-! ### Solution 1: Bayesian-to-Boltzmann Reduction & L138/L150 Errata -/

theorem solution_boltzmann_auxiliary_reduction_and_errata :
    StatementBoltzmannAuxiliaryReductionAndErrata := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Φ hΦ z1 z2
    unfold secondOrderW secondOrderB1 secondOrderB2 b2r
    have h00 : 0 < Φ false false := hΦ false false
    have h01 : 0 < Φ false true := hΦ false true
    have h10 : 0 < Φ true false := hΦ true false
    have h11 : 0 < Φ true true := hΦ true true
    cases z1 <;> cases z2
    · simp [div_self (ne_of_gt h00)]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
      exact Real.exp_log (div_pos h01 h00)
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero]
      exact Real.exp_log (div_pos h10 h00)
    · simp only [↓reduceIte, mul_one]
      rw [Real.exp_add, Real.exp_add,
        Real.exp_log (div_pos (mul_pos h00 h11) (mul_pos h01 h10)),
        Real.exp_log (div_pos h10 h00),
        Real.exp_log (div_pos h01 h00)]
      field_simp [ne_of_gt h00, ne_of_gt h01, ne_of_gt h10]
  · intro n Φ Z
    have hchi_false : ∀ z : Fin n → Bool,
        ∏ i : Fin n, chiConstraint (Z i) (z i) false = 1 := by
      intro z
      refine Finset.prod_eq_one fun i _ => ?_
      simp [chiConstraint, b2r]
    have hchi_true_eq : ∏ i : Fin n, chiConstraint (Z i) (Z i) true = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      simp [chiConstraint, b2r]
    have hchi_true_ne : ∀ z : Fin n → Bool, z ≠ Z →
        ∏ i : Fin n, chiConstraint (Z i) (z i) true = 0 := by
      intro z hne
      have hex : ∃ i : Fin n, Z i ≠ z i := by
        by_contra hall
        push Not at hall
        exact hne (funext fun i => (hall i).symm)
      obtain ⟨i0, hi0⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i0) ?_
      simp [chiConstraint, b2r, hi0]
    have htrue :
        (∏ z : Fin n → Bool,
          ∑ x : Bool, auxPotentialTrue (Φ z) x * ∏ i : Fin n, chiConstraint (Z i) (z i) x) =
          Φ Z := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Z)]
      have hrest :
          ∏ z ∈ Finset.univ.erase Z,
            ∑ x : Bool, auxPotentialTrue (Φ z) x * ∏ i : Fin n, chiConstraint (Z i) (z i) x = 1 := by
        refine Finset.prod_eq_one fun z hz => ?_
        have hne : z ≠ Z := (Finset.mem_erase.mp hz).1
        rw [Fintype.sum_bool, hchi_true_ne z hne, hchi_false z]
        simp [auxPotentialTrue]
      rw [hrest, mul_one, Fintype.sum_bool, hchi_true_eq, hchi_false Z]
      simp [auxPotentialTrue]
    have hL138 :
        (∏ z : Fin n → Bool,
          ∑ x : Bool, auxPotentialPrintedL138 (Φ z) x * ∏ i : Fin n, chiConstraint (Z i) (z i) x) =
          Φ Z + 1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Z)]
      have hrest :
          ∏ z ∈ Finset.univ.erase Z,
            ∑ x : Bool, auxPotentialPrintedL138 (Φ z) x *
              ∏ i : Fin n, chiConstraint (Z i) (z i) x = 1 := by
        refine Finset.prod_eq_one fun z hz => ?_
        have hne : z ≠ Z := (Finset.mem_erase.mp hz).1
        rw [Fintype.sum_bool, hchi_true_ne z hne, hchi_false z]
        simp [auxPotentialPrintedL138]
      rw [hrest, mul_one, Fintype.sum_bool, hchi_true_eq, hchi_false Z]
      simp [auxPotentialPrintedL138]
    exact ⟨htrue, hL138, by linarith⟩
  · intro n M Φ _ Z z
    exact coupling_plus_bias_hamming M Φ Z z
  · intro n Φ hΦ Z
    have hfactor : ∀ M : ℝ,
        auxMarginalTrue M Φ Z =
          Φ Z * ∏ z ∈ Finset.univ.erase Z,
            (1 + (Φ z - 1) * Real.exp (-(hammingDist Z z : ℝ) * M)) := by
      intro M
      unfold auxMarginalTrue
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ Z)]
      have hZ : 1 + Real.exp (auxCouplingV M (-M) Z Z + auxBiasA M Φ Z) = Φ Z := by
        rw [coupling_plus_bias_hamming]
        have hd0 : hammingDist Z Z = 0 := (hammingDist_eq_zero_iff Z Z).mpr rfl
        rw [hd0]
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        rw [Real.exp_log (by linarith [hΦ Z])]
        ring
      rw [hZ]
      congr 1
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [coupling_plus_bias_hamming, sub_eq_add_neg, Real.exp_add,
        Real.exp_log (by linarith [hΦ z])]
      congr 2
      ring
    refine ⟨hfactor, ?_, ?_⟩
    · intro hn M
      rw [hfactor M]
      let z' : Fin n → Bool := fun i => if i = ⟨0, hn⟩ then !Z i else Z i
      have hne : z' ≠ Z := by
        intro heq
        have h0 := congrFun heq ⟨0, hn⟩
        simp only [z', ↓reduceIte] at h0
        cases hZ0 : Z ⟨0, hn⟩ <;> simp [hZ0] at h0
      have hne_set : (Finset.univ.erase Z).Nonempty :=
        ⟨z', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z'⟩⟩
      have hprod_gt : 1 < ∏ z ∈ Finset.univ.erase Z,
          (1 + (Φ z - 1) * Real.exp (-(hammingDist Z z : ℝ) * M)) := by
        refine one_lt_prod_of_gt_one _ hne_set _ fun z _ => ?_
        have hpos : 0 < (Φ z - 1) * Real.exp (-(hammingDist Z z : ℝ) * M) :=
          mul_pos (by linarith [hΦ z]) (Real.exp_pos _)
        linarith
      have hΦZ : 0 < Φ Z := by linarith [hΦ Z]
      nlinarith
    · have hcongr : (fun M : ℝ => auxMarginalTrue M Φ Z) =
          fun M : ℝ => Φ Z * ∏ z ∈ Finset.univ.erase Z,
            (1 + (Φ z - 1) * Real.exp (-(hammingDist Z z : ℝ) * M)) :=
        funext hfactor
      rw [hcongr]
      have hprod_lim :
          Filter.Tendsto
            (fun M : ℝ => ∏ z ∈ Finset.univ.erase Z,
              (1 + (Φ z - 1) * Real.exp (-(hammingDist Z z : ℝ) * M)))
            Filter.atTop (nhds (∏ _z ∈ Finset.univ.erase Z, (1 : ℝ))) := by
        refine tendsto_finsetProd _ fun z hz => ?_
        have hne : Z ≠ z := (Finset.mem_erase.mp hz).1.symm
        have hd_pos : (0 : ℝ) < (hammingDist Z z : ℝ) :=
          Nat.cast_pos.mpr (hammingDist_pos_of_ne hne)
        have hexp0 := tendsto_exp_neg_mul_zero hd_pos
        have hmul := hexp0.const_mul (Φ z - 1)
        have hadd := hmul.const_add 1
        simpa using hadd
      rw [Finset.prod_const_one] at hprod_lim
      simpa using hprod_lim.const_mul (Φ Z)
  · intro n Φ hΦ z hl1
    have hVzz_all : ∀ M : ℝ, auxCouplingV M (-M) z z = l1Norm z * M := by
      intro M
      unfold auxCouplingV l1Norm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases z i <;> simp [b2r]
    have hL150_eq : ∀ M : ℝ,
        auxMatchingFactorPrintedL150 M Φ z =
          1 + (Φ z - 1) * Real.exp (-(1 / 2 : ℝ) * l1Norm z * M) := by
      intro M
      unfold auxMatchingFactorPrintedL150 auxBiasA
      rw [hVzz_all M]
      have harg : (1 / 2 : ℝ) * (l1Norm z * M) + (Real.log (Φ z - 1) - l1Norm z * M) =
          Real.log (Φ z - 1) + (-(1 / 2 : ℝ) * l1Norm z * M) := by ring
      rw [harg, Real.exp_add, Real.exp_log (by linarith [hΦ z])]
    refine ⟨hL150_eq, ?_, ?_, by linarith [hΦ z]⟩
    · intro M hM
      rw [hL150_eq M]
      have hneg : -(1 / 2 : ℝ) * l1Norm z * M < 0 := by nlinarith
      have hexp_lt : Real.exp (-(1 / 2 : ℝ) * l1Norm z * M) < 1 :=
        Real.exp_lt_one_iff.mpr hneg
      have hΦpos : 0 < Φ z - 1 := by linarith [hΦ z]
      nlinarith
    · have hcongr : (fun M : ℝ => auxMatchingFactorPrintedL150 M Φ z) =
          fun M : ℝ => 1 + (Φ z - 1) * Real.exp (-((1 / 2 : ℝ) * l1Norm z) * M) := by
        funext M
        rw [hL150_eq M]
        ring_nf
      rw [hcongr]
      have hc : 0 < (1 / 2 : ℝ) * l1Norm z := by linarith
      have hexp0 := tendsto_exp_neg_mul_zero hc
      simpa using (hexp0.const_mul (Φ z - 1)).const_add 1
  · intro μ Φ Φmin hμ hΦmin hle
    unfold shiftedAuxBiasArg
    have hdiv : 1 ≤ Φ / Φmin := (one_le_div hΦmin).mpr hle
    exact ⟨by linarith, by nlinarith⟩

/-! ### Solution 2: Neural Computability, Refractory Markov Chain & L300 Scaling Erratum -/

theorem solution_neural_computability_and_refractory_markov_chain :
    StatementNeuralComputabilityAndRefractoryMarkovChain := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine ⟨logistic_pos v, logistic_lt_one v, ?_, hasDerivAt_logistic v⟩
    rw [one_sub_logistic v]
    unfold logistic
    have hden : 1 + Real.exp (-v) ≠ 0 := by positivity
    have hrat : (1 / (1 + Real.exp (-v))) / (Real.exp (-v) / (1 + Real.exp (-v))) =
        Real.exp v := by
      rw [Real.exp_neg]
      have hexp : Real.exp v ≠ 0 := ne_of_gt (Real.exp_pos v)
      field_simp [hden, hexp]
    rw [hrat, Real.log_exp]
  · intro K W b hsym hdiag z k
    have hEdiff :
        boltzmannEnergy W b (Function.update z k true) -
          boltzmannEnergy W b (Function.update z k false) =
        b k + ∑ i ∈ Finset.univ.erase k, W k i * b2r (z i) := by
      unfold boltzmannEnergy
      have hlin :
          (∑ i : Fin K, b i * b2r (Function.update z k true i)) -
            (∑ i : Fin K, b i * b2r (Function.update z k false i)) = b k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
            ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hrest :
            ∑ i ∈ Finset.univ.erase k, b i * b2r (Function.update z k true i) =
              ∑ i ∈ Finset.univ.erase k, b i * b2r (Function.update z k false i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ k := (Finset.mem_erase.mp hi).1
          simp [Function.update_of_ne hne]
        rw [hrest]
        simp [b2r]
      have hquad_fn : ∀ (c : Bool),
          ∑ i : Fin K, ∑ j : Fin K,
              W i j * b2r (Function.update z k c i) * b2r (Function.update z k c j) =
            2 * b2r c * (∑ i ∈ Finset.univ.erase k, W k i * b2r (z i)) +
              ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
                W i j * b2r (z i) * b2r (z j) := by
        intro c
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        have hrowk :
            ∑ j : Fin K, W k j * b2r (Function.update z k c k) * b2r (Function.update z k c j) =
              b2r c * ∑ j ∈ Finset.univ.erase k, W k j * b2r (z j) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
          simp only [hdiag k, zero_mul, zero_add, Function.update_self, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : j ≠ k := (Finset.mem_erase.mp hj).1
          simp only [Function.update_of_ne hne]
          ring
        have hother :
            ∑ i ∈ Finset.univ.erase k,
              ∑ j : Fin K, W i j * b2r (Function.update z k c i) * b2r (Function.update z k c j) =
            b2r c * (∑ i ∈ Finset.univ.erase k, W k i * b2r (z i)) +
              ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k,
                W i j * b2r (z i) * b2r (z j) := by
          have hsplit : ∀ i ∈ Finset.univ.erase k,
              ∑ j : Fin K, W i j * b2r (Function.update z k c i) * b2r (Function.update z k c j) =
                b2r c * (W k i * b2r (z i)) +
                  ∑ j ∈ Finset.univ.erase k, W i j * b2r (z i) * b2r (z j) := by
            intro i hi
            have hne_i : i ≠ k := (Finset.mem_erase.mp hi).1
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
            congr 1
            · simp only [Function.update_of_ne hne_i, Function.update_self, hsym i k]
              ring
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hne_j : j ≠ k := (Finset.mem_erase.mp hj).1
              simp only [Function.update_of_ne hne_i, Function.update_of_ne hne_j]
          rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hrowk, hother]
        ring
      rw [hquad_fn true, hquad_fn false]
      have hb1 : b2r true = 1 := rfl
      have hb0 : b2r false = 0 := rfl
      rw [hb1, hb0]
      linarith
    dsimp only
    have hratio : Real.exp (boltzmannEnergy W b (Function.update z k true)) /
        Real.exp (boltzmannEnergy W b (Function.update z k false)) =
        Real.exp (b k + ∑ i ∈ Finset.univ.erase k, W k i * b2r (z i)) := by
      rw [← Real.exp_sub, hEdiff]
    refine ⟨by rw [hratio, Real.log_exp], ?_⟩
    set e1 := Real.exp (boltzmannEnergy W b (Function.update z k true))
    set e0 := Real.exp (boltzmannEnergy W b (Function.update z k false))
    set vk := b k + ∑ i ∈ Finset.univ.erase k, W k i * b2r (z i)
    have he1 : 0 < e1 := Real.exp_pos _
    have he0 : 0 < e0 := Real.exp_pos _
    have he1_eq : e1 = e0 * Real.exp vk := by
      have := congrArg (· * e0) hratio
      rw [div_mul_cancel₀ _ (ne_of_gt he0)] at this
      linarith
    unfold logistic
    rw [he1_eq, Real.exp_neg]
    have hexp : Real.exp vk ≠ 0 := ne_of_gt (Real.exp_pos vk)
    have hden1 : e0 * Real.exp vk + e0 ≠ 0 := by positivity
    have hden2 : 1 + (Real.exp vk)⁻¹ ≠ 0 := by positivity
    field_simp [ne_of_gt he0, hexp, hden1, hden2]
  · intro τ hτ v
    have hτpos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hτne : (τ : ℝ) ≠ 0 := ne_of_gt hτpos
    set q := logistic (v - Real.log (τ : ℝ))
    have hq0 : 0 < q := logistic_pos _
    have hq1 : q < 1 := logistic_lt_one _
    have hq_eq : q = Real.exp v / ((τ : ℝ) + Real.exp v) := by
      dsimp only [q]
      unfold logistic
      have harg : -(v - Real.log (τ : ℝ)) = Real.log (τ : ℝ) + (-v) := by ring
      rw [harg, Real.exp_add, Real.exp_log hτpos, Real.exp_neg]
      have hexp : Real.exp v ≠ 0 := ne_of_gt (Real.exp_pos v)
      have hd1 : 1 + (τ : ℝ) * (Real.exp v)⁻¹ ≠ 0 := by positivity
      have hd2 : (τ : ℝ) + Real.exp v ≠ 0 := by positivity
      field_simp [hexp, hd1, hd2]
      ring
    have hone_sub_q : 1 - q = (τ : ℝ) / ((τ : ℝ) + Real.exp v) := by
      rw [hq_eq]
      have hd : (τ : ℝ) + Real.exp v ≠ 0 := by positivity
      field_simp [hd]
      ring
    have hsig_eq : logistic v = Real.exp v / (1 + Real.exp v) := by
      unfold logistic
      rw [Real.exp_neg]
      have hexp : Real.exp v ≠ 0 := ne_of_gt (Real.exp_pos v)
      have hd1 : 1 + (Real.exp v)⁻¹ ≠ 0 := by positivity
      have hd2 : 1 + Real.exp v ≠ 0 := by positivity
      field_simp [hexp, hd1, hd2]
      ring
    have hone_sub_sig : 1 - logistic v = 1 / (1 + Real.exp v) := by
      rw [hsig_eq]
      have hd : 1 + Real.exp v ≠ 0 := by positivity
      field_simp [hd]
      ring
    let fin0 : Fin (τ + 1) := ⟨0, Nat.succ_pos τ⟩
    let fin1 : Fin (τ + 1) := ⟨1, by omega⟩
    let finT : Fin (τ + 1) := ⟨τ, Nat.lt_succ_self τ⟩
    have h0neT : fin0 ≠ finT := by
      intro h
      have := congrArg Fin.val h
      simp [fin0, finT] at this
      omega
    have h0ne1 : fin0 ≠ fin1 := by
      intro h
      have := congrArg Fin.val h
      simp [fin0, fin1] at this
    have hrow_sum : ∀ i : Fin (τ + 1), ∑ j : Fin (τ + 1), refractoryKernel τ v i j = 1 := by
      intro i
      unfold refractoryKernel
      dsimp only
      by_cases hi : i.1 ≤ 1
      · simp only [hi, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ finT)]
        have hmem0 : fin0 ∈ Finset.univ.erase finT :=
          Finset.mem_erase.mpr ⟨h0neT, Finset.mem_univ fin0⟩
        rw [← Finset.add_sum_erase _ _ hmem0]
        have hrest :
            ∑ j ∈ (Finset.univ.erase finT).erase fin0,
              (if j.1 = τ then q else if j.1 = 0 then 1 - q else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne0 : j ≠ fin0 := (Finset.mem_erase.mp hj).1
          have hneT : j ≠ finT := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hj)).1
          have hj0 : j.1 ≠ 0 := fun h => hne0 (Fin.ext h)
          have hjT : j.1 ≠ τ := fun h => hneT (Fin.ext h)
          simp [hj0, hjT]
        have h0ne_tau : (0 : ℕ) ≠ τ := by omega
        rw [hrest]
        simp [finT, fin0, h0ne_tau]
      · simp only [hi, ↓reduceIte]
        let pred : Fin (τ + 1) := ⟨i.1 - 1, by omega⟩
        rw [Finset.sum_eq_single pred]
        · have hp : pred.1 + 1 = i.1 := by dsimp [pred]; omega
          simp [hp]
        · intro j _ hne
          have hj : j.1 + 1 ≠ i.1 := fun h => hne (Fin.ext (by dsimp [pred]; omega))
          simp [hj]
        · intro hmem
          exact absurd (Finset.mem_univ pred) hmem
    have hact_sum :
        ∑ i ∈ Finset.univ.erase (0 : Fin (τ + 1)), refractoryStationary τ v i = logistic v := by
      have hcongr :
          ∑ i ∈ Finset.univ.erase (0 : Fin (τ + 1)), refractoryStationary τ v i =
            ∑ _i ∈ Finset.univ.erase (0 : Fin (τ + 1)), (logistic v / (τ : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hi0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
        simp [refractoryStationary, hi0]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fin]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hτne]
    have htot_sum : ∑ i : Fin (τ + 1), refractoryStationary τ v i = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (τ + 1))), hact_sum]
      simp [refractoryStationary]
    have hstat : ∀ j : Fin (τ + 1),
        ∑ i : Fin (τ + 1), refractoryStationary τ v i * refractoryKernel τ v i j =
          refractoryStationary τ v j := by
      intro j
      have hpi0_add_pi1 :
          refractoryStationary τ v fin0 + refractoryStationary τ v fin1 =
            ((τ : ℝ) + Real.exp v) / ((τ : ℝ) * (1 + Real.exp v)) := by
        simp only [refractoryStationary, fin0, fin1, ↓reduceIte,
          show (1 : ℕ) ≠ 0 by omega]
        rw [hone_sub_sig, hsig_eq]
        have hd : 1 + Real.exp v ≠ 0 := by positivity
        field_simp [hτne, hd]
      by_cases hj0 : j.1 = 0
      · have hjneT : j.1 ≠ τ := by omega
        have hsum0 :
            ∑ i : Fin (τ + 1), refractoryStationary τ v i * refractoryKernel τ v i j =
              (refractoryStationary τ v fin0 + refractoryStationary τ v fin1) * (1 - q) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ fin0)]
          have hmem1 : fin1 ∈ Finset.univ.erase fin0 :=
            Finset.mem_erase.mpr ⟨h0ne1.symm, Finset.mem_univ fin1⟩
          rw [← Finset.add_sum_erase _ _ hmem1]
          have hrest :
              ∑ i ∈ (Finset.univ.erase fin0).erase fin1,
                refractoryStationary τ v i * refractoryKernel τ v i j = 0 := by
            refine Finset.sum_eq_zero fun i hi => ?_
            have hne1 : i ≠ fin1 := (Finset.mem_erase.mp hi).1
            have hne0 : i ≠ fin0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
            have hi2 : ¬(i.1 ≤ 1) := by
              have h1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
              have h0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
              omega
            have hj1 : j.1 + 1 ≠ i.1 := by omega
            simp [refractoryKernel, hi2, hj1]
          rw [hrest, add_zero]
          have h0ne_tau : (0 : ℕ) ≠ τ := by omega
          have hK0 : refractoryKernel τ v fin0 j = 1 - q := by
            simp [refractoryKernel, fin0, hj0, h0ne_tau, q]
          have hK1 : refractoryKernel τ v fin1 j = 1 - q := by
            simp [refractoryKernel, fin1, hj0, h0ne_tau, q]
          rw [hK0, hK1]
          ring
        rw [hsum0, hpi0_add_pi1, hone_sub_q]
        simp only [refractoryStationary, hj0, ↓reduceIte, hone_sub_sig]
        have hd1 : 1 + Real.exp v ≠ 0 := by positivity
        have hd2 : (τ : ℝ) + Real.exp v ≠ 0 := by positivity
        field_simp [hτne, hd1, hd2]
      · by_cases hjT : j.1 = τ
        · have hsumT :
              ∑ i : Fin (τ + 1), refractoryStationary τ v i * refractoryKernel τ v i j =
                (refractoryStationary τ v fin0 + refractoryStationary τ v fin1) * q := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ fin0)]
            have hmem1 : fin1 ∈ Finset.univ.erase fin0 :=
              Finset.mem_erase.mpr ⟨h0ne1.symm, Finset.mem_univ fin1⟩
            rw [← Finset.add_sum_erase _ _ hmem1]
            have hrest :
                ∑ i ∈ (Finset.univ.erase fin0).erase fin1,
                  refractoryStationary τ v i * refractoryKernel τ v i j = 0 := by
              refine Finset.sum_eq_zero fun i hi => ?_
              have hne1 : i ≠ fin1 := (Finset.mem_erase.mp hi).1
              have hne0 : i ≠ fin0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
              have hi2 : ¬(i.1 ≤ 1) := by
                have h1 : i.1 ≠ 1 := fun h => hne1 (Fin.ext h)
                have h0 : i.1 ≠ 0 := fun h => hne0 (Fin.ext h)
                omega
              have hj1 : j.1 + 1 ≠ i.1 := by omega
              simp [refractoryKernel, hi2, hj1]
            rw [hrest, add_zero]
            have hK0 : refractoryKernel τ v fin0 j = q := by
              simp [refractoryKernel, fin0, hjT, q]
            have hK1 : refractoryKernel τ v fin1 j = q := by
              simp [refractoryKernel, fin1, hjT, q]
            rw [hK0, hK1]
            ring
          rw [hsumT, hpi0_add_pi1, hq_eq]
          simp only [refractoryStationary, hj0, ↓reduceIte, hsig_eq]
          have hd1 : 1 + Real.exp v ≠ 0 := by positivity
          have hd2 : (τ : ℝ) + Real.exp v ≠ 0 := by positivity
          field_simp [hτne, hd1, hd2]
        · -- Middle refractory state 1 ≤ j.1 < τ: unique incoming transition from j + 1
          let succJ : Fin (τ + 1) := ⟨j.1 + 1, by omega⟩
          rw [Finset.sum_eq_single succJ]
          · have hs2 : ¬(succJ.1 ≤ 1) := by dsimp [succJ]; omega
            have hK : refractoryKernel τ v succJ j = 1 := by
              simp [refractoryKernel, succJ, hs2]
            have hs0 : succJ.1 ≠ 0 := by dsimp [succJ]; omega
            rw [hK, mul_one]
            simp [refractoryStationary, hs0, hj0]
          · intro i _ hne
            by_cases hi : i.1 ≤ 1
            · simp [refractoryKernel, hi, hjT, hj0]
            · have hji : j.1 + 1 ≠ i.1 := fun h => hne (Fin.ext (by dsimp [succJ]; omega))
              simp [refractoryKernel, hi, hji]
          · intro hmem
            exact absurd (Finset.mem_univ succJ) hmem
    refine ⟨?_, hrow_sum, ?_, htot_sum, hstat, hact_sum, ?_⟩
    · intro i j
      unfold refractoryKernel
      dsimp only
      split_ifs <;> linarith
    · intro i
      unfold refractoryStationary
      split_ifs
      · linarith [logistic_lt_one v]
      · exact div_pos (logistic_pos v) hτpos
    · intro hτ2
      dsimp only
      set last : Fin (τ + 1) := ⟨τ, Nat.lt_succ_self τ⟩
      set prev : Fin (τ + 1) := ⟨τ - 1, by omega⟩
      have hpi_last : refractoryStationary τ v last = logistic v / (τ : ℝ) := by
        simp [refractoryStationary, last, show τ ≠ 0 by omega]
      have hpi_prev : refractoryStationary τ v prev = logistic v / (τ : ℝ) := by
        simp [refractoryStationary, prev, show τ - 1 ≠ 0 by omega]
      have hpi_pos : 0 < logistic v / (τ : ℝ) := div_pos (logistic_pos v) hτpos
      have hK_lp : refractoryKernel τ v last prev = 1 := by
        have hnot : ¬(last.1 ≤ 1) := by dsimp [last]; omega
        have heq : prev.1 + 1 = last.1 := by dsimp [prev, last]; omega
        simp [refractoryKernel, hnot, heq]
      have hK_pl_lt : refractoryKernel τ v prev last < 1 := by
        by_cases h2 : τ = 2
        · have hle : prev.1 ≤ 1 := by dsimp [prev]; omega
          have heq : last.1 = τ := rfl
          have hval : refractoryKernel τ v prev last = q := by
            simp [refractoryKernel, hle, heq, q]
          rw [hval]
          exact hq1
        · have hnot : ¬(prev.1 ≤ 1) := by dsimp [prev]; omega
          have hne : last.1 + 1 ≠ prev.1 := by dsimp [prev, last]; omega
          have hval : refractoryKernel τ v prev last = 0 := by
            simp [refractoryKernel, hnot, hne]
          rw [hval]
          norm_num
      rw [hpi_prev, hpi_last, hK_lp, mul_one]
      exact mul_lt_of_lt_one_right hpi_pos hK_pl_lt
  · intro N P T τref hτref hP hT hden
    unfold lifBurstActivation
    have hnum_nonneg : 0 ≤ ∑ n : Fin N, ((n.1 + 1 : ℕ) : ℝ) * P n * τref := by
      refine Finset.sum_nonneg fun n _ => ?_
      have hn : (0 : ℝ) ≤ ((n.1 + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have := hP n
      positivity
    have hsplit :
        (∑ n : Fin N, P n * (((n.1 + 1 : ℕ) : ℝ) * τref + T n)) =
          (∑ n : Fin N, ((n.1 + 1 : ℕ) : ℝ) * P n * τref) +
            ∑ n : Fin N, P n * T n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have hTsum : 0 ≤ ∑ n : Fin N, P n * T n :=
      Finset.sum_nonneg fun n _ => mul_nonneg (hP n) (hT n)
    refine ⟨div_nonneg hnum_nonneg (le_of_lt hden), ?_, ?_⟩
    · rw [div_le_one hden]
      linarith
    · intro hTpos
      rw [div_lt_one hden]
      linarith
  · intro α u0 hα
    have hαne : α ≠ 0 := ne_of_gt hα
    have hval : lifSigmoid α u0 u0 = 1 / 2 := by
      unfold lifSigmoid logistic
      simp only [sub_self, zero_div, neg_zero, Real.exp_zero]
      norm_num
    have hderiv : HasDerivAt (lifSigmoid α u0) (1 / (4 * α)) u0 := by
      have hlin : HasDerivAt (fun u : ℝ => (u - u0) / α) (1 / α) u0 := by
        simpa using ((hasDerivAt_id u0).sub_const u0).div_const α
      have hcomp := (hasDerivAt_logistic ((u0 - u0) / α)).comp u0 hlin
      have hfun : (logistic ∘ fun u : ℝ => (u - u0) / α) = lifSigmoid α u0 := rfl
      rw [hfun] at hcomp
      refine hcomp.congr_deriv ?_
      have hlog0 : logistic ((u0 - u0) / α) = 1 / 2 := by
        unfold logistic
        simp only [sub_self, zero_div, neg_zero, Real.exp_zero]
        norm_num
      rw [hlog0]
      field_simp [hαne]
      ring
    refine ⟨hval, hderiv, ?_, ?_, ?_⟩
    · unfold alphaFromSlopeTrue
      field_simp [hαne]
    · unfold alphaFromSlopePrintedL300
      field_simp [hαne]
      ring
    · unfold alphaFromSlopePrintedL300
      have h16 : 4 * (1 / (4 * α))⁻¹ = 16 * α := by
        field_simp [hαne]; ring
      rw [h16]
      linarith

/-! ### Solution 3: Conductance-Based LIF Steady State (L328) & HCS PSP Kernel (L274) -/

theorem solution_conductance_lif_bias_and_synaptic_kernel_errata :
    StatementConductanceLIFBiasAndSynapticKernelErrata := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro gl gExc gInh EExc EInh uEffB hgl hgExc hgInh
    dsimp only
    have hglne : gl ≠ 0 := ne_of_gt hgl
    have hgtot_pos : 0 < gl + gExc + gInh := by linarith
    have hgtot_ne : gl + gExc + gInh ≠ 0 := ne_of_gt hgtot_pos
    refine ⟨?_, ?_, ?_⟩
    · unfold biasLeakTrue
      field_simp [hglne]
      ring
    · unfold lifSteadyStateU biasLeakTrue
      field_simp [hglne, hgtot_ne]
      ring
    · intro hbg hsyn hu
      have hss :
          lifSteadyStateU gl gExc gInh
            (biasLeakPrintedL328 gl (gl + gExc + gInh) uEffB) EExc EInh =
          uEffB * (gl / (gl + gExc + gInh)) ^ 2 := by
        unfold lifSteadyStateU biasLeakPrintedL328
        have hnum : gl * (uEffB * (gl / (gl + gExc + gInh))) + gExc * EExc + gInh * EInh =
            gl * (uEffB * (gl / (gl + gExc + gInh))) := by linarith
        rw [hnum]
        field_simp [hgtot_ne]
      refine ⟨hss, ?_⟩
      rw [hss]
      intro heq
      have hsq : (gl / (gl + gExc + gInh)) ^ 2 = 1 := by
        have h1 : uEffB * ((gl / (gl + gExc + gInh)) ^ 2 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp h1 with hu0 | h2
        · exact absurd hu0 hu
        · linarith
      have hlt : gl / (gl + gExc + gInh) < 1 := (div_lt_one hgtot_pos).mpr (by linarith)
      have hpos : 0 < gl / (gl + gExc + gInh) := div_pos hgl hgtot_pos
      nlinarith
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold biasLeakTrue; norm_num
    · unfold lifSteadyStateU; norm_num
    · unfold biasLeakPrintedL328; norm_num
    · unfold lifSteadyStateU; norm_num
  · intro Cm gTot τsyn w dE hCm hgTot hτsyn τeff hne
    have hτeff_pos : 0 < τeff := div_pos hCm hgTot
    have hCm_ne : Cm ≠ 0 := ne_of_gt hCm
    have hgTot_ne : gTot ≠ 0 := ne_of_gt hgTot
    have hτeff_ne : τeff ≠ 0 := ne_of_gt hτeff_pos
    have hτsyn_ne : τsyn ≠ 0 := ne_of_gt hτsyn
    have hinv_ne : 1 / τsyn - 1 / τeff ≠ 0 := by
      intro h0
      apply hne
      have h1 : 1 / τsyn = 1 / τeff := sub_eq_zero.mp h0
      field_simp [hτsyn_ne, hτeff_ne] at h1
      linarith
    have hderiv_all : ∀ t : ℝ,
        HasDerivAt (condPSP Cm τeff τsyn w dE)
          ((w * dE * synKernelTrue τsyn t - gTot * condPSP Cm τeff τsyn w dE t) / Cm) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x / τeff))
          (Real.exp (-t / τeff) * (-1 / τeff)) t := by
        have harg : HasDerivAt (fun x : ℝ => -x / τeff) (-1 / τeff) t := by
          simpa using (hasDerivAt_id t).neg.div_const τeff
        exact (Real.hasDerivAt_exp (-t / τeff)).comp t harg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / τsyn))
          (Real.exp (-t / τsyn) * (-1 / τsyn)) t := by
        have harg : HasDerivAt (fun x : ℝ => -x / τsyn) (-1 / τsyn) t := by
          simpa using (hasDerivAt_id t).neg.div_const τsyn
        exact (Real.hasDerivAt_exp (-t / τsyn)).comp t harg
      have hsub := (h1.sub h2).const_mul ((w * dE) / (Cm * (1 / τsyn - 1 / τeff)))
      refine hsub.congr_deriv ?_
      unfold condPSP synKernelTrue
      have hgtot_eq : gTot = Cm / τeff := by
        dsimp only [τeff]; field_simp [hgTot_ne]
      rw [hgtot_eq]
      field_simp [hCm_ne, hτeff_ne, hτsyn_ne, hinv_ne]
      ring
    have hpeak_pos : 0 < condPSPPeakTime τeff τsyn := by
      unfold condPSPPeakTime
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hden : 0 < τsyn - τeff := by linarith
        have hlog : 0 < Real.log (τsyn / τeff) := Real.log_pos ((one_lt_div hτeff_pos).mpr hlt)
        exact mul_pos (div_pos (mul_pos hτeff_pos hτsyn) hden) hlog
      · have hden : τsyn - τeff < 0 := by linarith
        have hlog : Real.log (τsyn / τeff) < 0 :=
          Real.log_neg (div_pos hτsyn hτeff_pos) ((div_lt_one hτeff_pos).mpr hgt)
        have hfrac : τeff * τsyn / (τsyn - τeff) < 0 :=
          div_neg_of_pos_of_neg (mul_pos hτeff_pos hτsyn) hden
        exact mul_pos_of_neg_of_neg hfrac hlog
    have hpeak_exp_rel :
        Real.exp (-condPSPPeakTime τeff τsyn / τeff) =
          (τeff / τsyn) * Real.exp (-condPSPPeakTime τeff τsyn / τsyn) := by
      set ts := condPSPPeakTime τeff τsyn
      have hdiff_ne : τsyn - τeff ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have harg : -ts / τeff = -ts / τsyn + Real.log (τeff / τsyn) := by
        dsimp only [ts, condPSPPeakTime]
        have hlog_inv : Real.log (τeff / τsyn) = -Real.log (τsyn / τeff) := by
          rw [← Real.log_inv, inv_div]
        rw [hlog_inv]
        field_simp [hτeff_ne, hτsyn_ne, hdiff_ne]
        ring
      rw [harg, Real.exp_add, Real.exp_log (div_pos hτeff_pos hτsyn)]
      ring
    have hpeak_val :
        condPSP Cm τeff τsyn w dE (condPSPPeakTime τeff τsyn) =
          (w * dE * τeff / Cm) * Real.exp (-condPSPPeakTime τeff τsyn / τsyn) := by
      unfold condPSP
      rw [hpeak_exp_rel]
      have hdiff_ne : τeff - τsyn ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hCm_ne, hτeff_ne, hτsyn_ne, hinv_ne, hdiff_ne]
    refine ⟨by unfold condPSP; simp, hderiv_all, ?_, hpeak_pos, ?_, hpeak_val, ?_⟩
    · intro hwd t ht
      unfold condPSP
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hinv_neg : 1 / τsyn - 1 / τeff < 0 := by
          have : 1 / τsyn < 1 / τeff := one_div_lt_one_div_of_lt hτeff_pos hlt
          linarith
        have hexp_lt : Real.exp (-t / τeff) < Real.exp (-t / τsyn) := by
          apply Real.exp_lt_exp.mpr
          have : t / τsyn < t / τeff := div_lt_div_of_pos_left ht hτeff_pos hlt
          rw [neg_div, neg_div]
          linarith
        have hcoeff_neg : (w * dE) / (Cm * (1 / τsyn - 1 / τeff)) < 0 :=
          div_neg_of_pos_of_neg hwd (mul_neg_of_pos_of_neg hCm hinv_neg)
        exact mul_pos_of_neg_of_neg hcoeff_neg (by linarith)
      · have hinv_pos : 0 < 1 / τsyn - 1 / τeff := by
          have : 1 / τeff < 1 / τsyn := one_div_lt_one_div_of_lt hτsyn hgt
          linarith
        have hexp_gt : Real.exp (-t / τsyn) < Real.exp (-t / τeff) := by
          apply Real.exp_lt_exp.mpr
          have : t / τeff < t / τsyn := div_lt_div_of_pos_left ht hτsyn hgt
          rw [neg_div, neg_div]
          linarith
        have hcoeff_pos : 0 < (w * dE) / (Cm * (1 / τsyn - 1 / τeff)) :=
          div_pos hwd (mul_pos hCm hinv_pos)
        exact mul_pos hcoeff_pos (by linarith)
    · refine (hderiv_all (condPSPPeakTime τeff τsyn)).congr_deriv ?_
      rw [hpeak_val]
      unfold synKernelTrue
      have hgtot_eq : gTot = Cm / τeff := by
        dsimp only [τeff]; field_simp [hgTot_ne]
      rw [hgtot_eq]
      field_simp [hCm_ne, hτeff_ne]
      ring
    · have he1 : Filter.Tendsto (fun t : ℝ => Real.exp (-t / τeff)) Filter.atTop (nhds 0) :=
        (tendsto_exp_neg_mul_zero (one_div_pos.mpr hτeff_pos)).congr fun t => by congr 1; ring
      have he2 : Filter.Tendsto (fun t : ℝ => Real.exp (-t / τsyn)) Filter.atTop (nhds 0) :=
        (tendsto_exp_neg_mul_zero (one_div_pos.mpr hτsyn)).congr fun t => by congr 1; ring
      have hsub : Filter.Tendsto (fun t : ℝ => Real.exp (-t / τeff) - Real.exp (-t / τsyn))
          Filter.atTop (nhds (0 - 0)) := he1.sub he2
      have htot := hsub.const_mul ((w * dE) / (Cm * (1 / τsyn - 1 / τeff)))
      rw [sub_self, mul_zero] at htot
      exact htot
  · intro Cm gTot τsyn w dE hCm hgTot hτsyn τeff hne
    have hτeff_pos : 0 < τeff := div_pos hCm hgTot
    have hCm_ne : Cm ≠ 0 := ne_of_gt hCm
    have hgTot_ne : gTot ≠ 0 := ne_of_gt hgTot
    have hτeff_ne : τeff ≠ 0 := ne_of_gt hτeff_pos
    have hτsyn_ne : τsyn ≠ 0 := ne_of_gt hτsyn
    have hsum_pos : 0 < 1 / τsyn + 1 / τeff := by positivity
    have hsum_ne : 1 / τsyn + 1 / τeff ≠ 0 := ne_of_gt hsum_pos
    have hinv_ne : 1 / τsyn - 1 / τeff ≠ 0 := by
      intro h0
      apply hne
      have h1 : 1 / τsyn = 1 / τeff := sub_eq_zero.mp h0
      field_simp [hτsyn_ne, hτeff_ne] at h1
      linarith
    have hderiv_L274 : ∀ t : ℝ,
        HasDerivAt (condPSPPrintedL274 Cm τeff τsyn w dE)
          ((w * dE * synKernelPrintedL274 τsyn t -
              gTot * condPSPPrintedL274 Cm τeff τsyn w dE t) / Cm) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (x / τsyn))
          (Real.exp (t / τsyn) * (1 / τsyn)) t := by
        have harg : HasDerivAt (fun x : ℝ => x / τsyn) (1 / τsyn) t := by
          simpa using (hasDerivAt_id t).div_const τsyn
        exact (Real.hasDerivAt_exp (t / τsyn)).comp t harg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / τeff))
          (Real.exp (-t / τeff) * (-1 / τeff)) t := by
        have harg : HasDerivAt (fun x : ℝ => -x / τeff) (-1 / τeff) t := by
          simpa using (hasDerivAt_id t).neg.div_const τeff
        exact (Real.hasDerivAt_exp (-t / τeff)).comp t harg
      have hsub := (h1.sub h2).const_mul ((w * dE) / (Cm * (1 / τsyn + 1 / τeff)))
      refine hsub.congr_deriv ?_
      unfold condPSPPrintedL274 synKernelPrintedL274
      have hgtot_eq : gTot = Cm / τeff := by
        dsimp only [τeff]; field_simp [hgTot_ne]
      rw [hgtot_eq]
      field_simp [hCm_ne, hτeff_ne, hτsyn_ne, hsum_ne]
      ring
    have hderiv_true : ∀ t : ℝ,
        HasDerivAt (condPSP Cm τeff τsyn w dE)
          ((w * dE * synKernelTrue τsyn t - gTot * condPSP Cm τeff τsyn w dE t) / Cm) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x / τeff))
          (Real.exp (-t / τeff) * (-1 / τeff)) t := by
        have harg : HasDerivAt (fun x : ℝ => -x / τeff) (-1 / τeff) t := by
          simpa using (hasDerivAt_id t).neg.div_const τeff
        exact (Real.hasDerivAt_exp (-t / τeff)).comp t harg
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / τsyn))
          (Real.exp (-t / τsyn) * (-1 / τsyn)) t := by
        have harg : HasDerivAt (fun x : ℝ => -x / τsyn) (-1 / τsyn) t := by
          simpa using (hasDerivAt_id t).neg.div_const τsyn
        exact (Real.hasDerivAt_exp (-t / τsyn)).comp t harg
      have hsub := (h1.sub h2).const_mul ((w * dE) / (Cm * (1 / τsyn - 1 / τeff)))
      refine hsub.congr_deriv ?_
      unfold condPSP synKernelTrue
      have hgtot_eq : gTot = Cm / τeff := by
        dsimp only [τeff]; field_simp [hgTot_ne]
      rw [hgtot_eq]
      field_simp [hCm_ne, hτeff_ne, hτsyn_ne, hinv_ne]
      ring
    refine ⟨?_, ?_, ?_, hderiv_L274, ?_⟩
    · intro t ht
      unfold synKernelTrue synKernelPrintedL274
      have hpos : 0 < t / τsyn := div_pos ht hτsyn
      exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by rw [neg_div]; linarith),
        Real.one_lt_exp_iff.mpr hpos⟩
    · refine (tendsto_exp_neg_mul_zero (one_div_pos.mpr hτsyn)).congr fun t => ?_
      unfold synKernelTrue; congr 1; ring
    · refine (tendsto_exp_pos_mul_atTop (one_div_pos.mpr hτsyn)).congr fun t => ?_
      unfold synKernelPrintedL274; congr 1; ring
    · intro hwd
      refine ⟨?_, ?_⟩
      · set c : ℝ := (w * dE) / (Cm * (1 / τsyn + 1 / τeff))
        have hc : 0 < c := div_pos hwd (mul_pos hCm hsum_pos)
        rw [Filter.tendsto_atTop_atTop]
        intro B
        have hgrow : Filter.Tendsto (fun t : ℝ => Real.exp (t / τsyn)) Filter.atTop Filter.atTop :=
          (tendsto_exp_pos_mul_atTop (one_div_pos.mpr hτsyn)).congr fun t => by congr 1; ring
        obtain ⟨T, hT⟩ := (Filter.tendsto_atTop_atTop.mp hgrow) (B / c + 1)
        refine ⟨max T 0, fun t ht => ?_⟩
        have htT : T ≤ t := le_trans (le_max_left T 0) ht
        have ht0 : 0 ≤ t := le_trans (le_max_right T 0) ht
        have he1 : B / c + 1 ≤ Real.exp (t / τsyn) := hT t htT
        have he2 : Real.exp (-t / τeff) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hτeff_pos))
        unfold condPSPPrintedL274
        have hdiff : B / c ≤ Real.exp (t / τsyn) - Real.exp (-t / τeff) := by linarith
        have hmul : c * (B / c) ≤ c * (Real.exp (t / τsyn) - Real.exp (-t / τeff)) :=
          mul_le_mul_of_nonneg_left hdiff (le_of_lt hc)
        rw [mul_div_cancel₀ _ (ne_of_gt hc)] at hmul
        exact hmul
      · intro t ht
        let F : ℝ → ℝ := fun x =>
          Real.exp (x / τeff) *
            (condPSPPrintedL274 Cm τeff τsyn w dE x - condPSP Cm τeff τsyn w dE x)
        have hF_deriv : ∀ x : ℝ,
            HasDerivAt F
              (Real.exp (x / τeff) * (w * dE / Cm) *
                (synKernelPrintedL274 τsyn x - synKernelTrue τsyn x)) x := by
          intro x
          have he : HasDerivAt (fun s : ℝ => Real.exp (s / τeff))
              (Real.exp (x / τeff) * (1 / τeff)) x := by
            have harg : HasDerivAt (fun s : ℝ => s / τeff) (1 / τeff) x := by
              simpa using (hasDerivAt_id x).div_const τeff
            exact (Real.hasDerivAt_exp (x / τeff)).comp x harg
          have hd := he.mul ((hderiv_L274 x).sub (hderiv_true x))
          refine hd.congr_deriv ?_
          simp only [Pi.sub_apply]
          have hgtot_eq : gTot = Cm / τeff := by
            dsimp only [τeff]; field_simp [hgTot_ne]
          rw [hgtot_eq]
          field_simp [hCm_ne, hτeff_ne]
          ring
        have hF_mono : StrictMonoOn F (Set.Ici 0) := by
          apply strictMonoOn_of_deriv_pos (convex_Ici 0)
          · intro x _; exact (hF_deriv x).continuousAt.continuousWithinAt
          · intro x hx
            rw [interior_Ici] at hx
            rw [(hF_deriv x).deriv]
            have hk : synKernelTrue τsyn x < synKernelPrintedL274 τsyn x := by
              unfold synKernelTrue synKernelPrintedL274
              apply Real.exp_lt_exp.mpr
              have : 0 < x / τsyn := div_pos hx hτsyn
              rw [neg_div]
              linarith
            exact mul_pos (mul_pos (Real.exp_pos _) (div_pos hwd hCm)) (by linarith)
        have hF0 : F 0 = 0 := by
          simp [F, condPSPPrintedL274, condPSP]
        have hFt : 0 < F t := by
          rw [← hF0]
          exact hF_mono (le_rfl : (0 : ℝ) ≤ 0) (le_of_lt ht) ht
        have hexp_pos : 0 < Real.exp (t / τeff) := Real.exp_pos _
        have hdiff_pos : 0 < condPSPPrintedL274 Cm τeff τsyn w dE t - condPSP Cm τeff τsyn w dE t :=
          pos_of_mul_pos_right hFt (le_of_lt hexp_pos)
        linarith

/-! ### Solution 4: Weight Translation Integral β, HCS Limit, Renewing Synapses, Alpha & mLIF -/

theorem solution_psp_integral_weight_translation_and_renewing_synapses :
    StatementPSPIntegralWeightTranslationAndRenewingSynapses := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α Cm τref τeff τsyn dE W hα hCm hτref hτeff hτsyn hne hdE
    have hmono := tau_exp_factor_strictMono τref hτref
    have hbr_ne :
        τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1) ≠ 0 := by
      intro h0
      have heq : τeff * (1 - Real.exp (-τref / τeff)) =
          τsyn * (1 - Real.exp (-τref / τsyn)) := by linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd heq (ne_of_lt (hmono hτeff hτsyn hlt))
      · exact absurd heq.symm (ne_of_lt (hmono hτsyn hτeff hgt))
    have hαne : α ≠ 0 := ne_of_gt hα
    have hCmne : Cm ≠ 0 := ne_of_gt hCm
    have hτeff_ne : τeff ≠ 0 := ne_of_gt hτeff
    have hτsyn_ne : τsyn ≠ 0 := ne_of_gt hτsyn
    have hinv_ne : 1 / τsyn - 1 / τeff ≠ 0 := by
      intro h0
      apply hne
      have h1 : 1 / τsyn = 1 / τeff := sub_eq_zero.mp h0
      field_simp [hτsyn_ne, hτeff_ne] at h1
      linarith
    have hint :
        (1 / α) * (∫ t in (0 : ℝ)..τref,
          condPSP Cm τeff τsyn (weightTranslationBeta α Cm τref τeff τsyn dE * W) dE t) =
          W * τref := by
      set w := weightTranslationBeta α Cm τref τeff τsyn dE * W
      set A := (w * dE) / (Cm * (1 / τsyn - 1 / τeff))
      let F : ℝ → ℝ := fun t => A * (-τeff * Real.exp (-t / τeff) + τsyn * Real.exp (-t / τsyn))
      have hF : ∀ t ∈ Set.uIcc (0 : ℝ) τref,
          HasDerivAt F (condPSP Cm τeff τsyn w dE t) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x / τeff))
            (Real.exp (-t / τeff) * (-1 / τeff)) t := by
          have harg : HasDerivAt (fun x : ℝ => -x / τeff) (-1 / τeff) t := by
            simpa using (hasDerivAt_id t).neg.div_const τeff
          exact (Real.hasDerivAt_exp (-t / τeff)).comp t harg
        have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x / τsyn))
            (Real.exp (-t / τsyn) * (-1 / τsyn)) t := by
          have harg : HasDerivAt (fun x : ℝ => -x / τsyn) (-1 / τsyn) t := by
            simpa using (hasDerivAt_id t).neg.div_const τsyn
          exact (Real.hasDerivAt_exp (-t / τsyn)).comp t harg
        have hcomb := ((h1.const_mul (-τeff)).add (h2.const_mul τsyn)).const_mul A
        refine hcomb.congr_deriv ?_
        unfold condPSP
        dsimp only [A]
        field_simp [hτeff_ne, hτsyn_ne]
        ring
      have hcont : Continuous (condPSP Cm τeff τsyn w dE) := by
        unfold condPSP
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 τref)]
      dsimp only [F, A, w]
      unfold weightTranslationBeta
      simp only [neg_zero, zero_div, Real.exp_zero, mul_one]
      have hbr_eq :
          -τeff * Real.exp (-τref / τeff) + τsyn * Real.exp (-τref / τsyn) -
            (-τeff + τsyn) =
          τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1) := by ring
      have hsub_eq :
          ((α * Cm * τref * (1 / τsyn - 1 / τeff)) / dE *
              (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹ * W * dE) /
            (Cm * (1 / τsyn - 1 / τeff)) *
            (-τeff * Real.exp (-τref / τeff) + τsyn * Real.exp (-τref / τsyn)) -
          ((α * Cm * τref * (1 / τsyn - 1 / τeff)) / dE *
              (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹ * W * dE) /
            (Cm * (1 / τsyn - 1 / τeff)) * (-τeff + τsyn) =
          ((α * Cm * τref * (1 / τsyn - 1 / τeff)) / dE *
              (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹ * W * dE) /
            (Cm * (1 / τsyn - 1 / τeff)) *
            ((-τeff * Real.exp (-τref / τeff) + τsyn * Real.exp (-τref / τsyn)) - (-τeff + τsyn)) := by
        ring
      rw [hsub_eq, hbr_eq]
      set B := τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1)
      field_simp [hαne, hCmne, hinv_ne, hdE, hbr_ne]
    have hsign_ratio :
        0 < (1 / τsyn - 1 / τeff) *
          (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : 1 / τsyn - 1 / τeff < 0 := by
          have : 1 / τsyn < 1 / τeff := one_div_lt_one_div_of_lt hτeff hlt
          linarith
        have h2 : τsyn * (Real.exp (-τref / τsyn) - 1) -
            τeff * (Real.exp (-τref / τeff) - 1) < 0 := by
          have hm := hmono hτeff hτsyn hlt
          linarith
        exact mul_pos_of_neg_of_neg h1 (inv_neg''.mpr h2)
      · have h1 : 0 < 1 / τsyn - 1 / τeff := by
          have : 1 / τeff < 1 / τsyn := one_div_lt_one_div_of_lt hτsyn hgt
          linarith
        have h2 : 0 < τsyn * (Real.exp (-τref / τsyn) - 1) -
            τeff * (Real.exp (-τref / τeff) - 1) := by
          have hm := hmono hτsyn hτeff hgt
          linarith
        exact mul_pos h1 (inv_pos.mpr h2)
    refine ⟨hbr_ne, hint, ?_, ?_⟩
    · intro hdE_pos
      unfold weightTranslationBeta
      have hrew :
          (α * Cm * τref * (1 / τsyn - 1 / τeff)) / dE *
            (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹ =
          ((α * Cm * τref) / dE) *
            ((1 / τsyn - 1 / τeff) *
              (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹) := by
        ring
      rw [hrew]
      exact mul_pos (div_pos (by positivity) hdE_pos) hsign_ratio
    · intro hdE_neg
      unfold weightTranslationBeta
      have hrew :
          (α * Cm * τref * (1 / τsyn - 1 / τeff)) / dE *
            (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹ =
          ((α * Cm * τref) / dE) *
            ((1 / τsyn - 1 / τeff) *
              (τsyn * (Real.exp (-τref / τsyn) - 1) - τeff * (Real.exp (-τref / τeff) - 1))⁻¹) := by
        ring
      rw [hrew]
      exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg (by positivity) hdE_neg) hsign_ratio
  · intro α gTot τref τsyn dE hα hgTot hτref hτsyn hdE
    have hτsyn_ne : τsyn ≠ 0 := ne_of_gt hτsyn
    have hexp_lt : Real.exp (-τref / τsyn) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith) hτsyn)
    have hden_ne : τsyn * (Real.exp (-τref / τsyn) - 1) ≠ 0 :=
      mul_ne_zero hτsyn_ne (by linarith)
    have hnum_lim :
        Filter.Tendsto (fun x : ℝ => (α * gTot * τref * (x / τsyn - 1)) / dE)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((α * gTot * τref * (0 / τsyn - 1)) / dE)) := by
      have hid : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
      exact ((((hid.div_const τsyn).sub_const 1).const_mul (α * gTot * τref)).div_const dE)
    have htail_lim :
        Filter.Tendsto (fun x : ℝ => x * (Real.exp (-τref / x) - 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hid : Filter.Tendsto (fun x : ℝ => x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
      have hneg : Filter.Tendsto (fun x : ℝ => -x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using hid.neg
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg tendsto_const_nhds ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hpos : 0 < x := hx
        have he : 0 < Real.exp (-τref / x) := Real.exp_pos _
        nlinarith
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hpos : 0 < x := hx
        have he : Real.exp (-τref / x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hpos))
        nlinarith
    have hden_lim :
        Filter.Tendsto
          (fun x : ℝ => (τsyn * (Real.exp (-τref / τsyn) - 1) -
            x * (Real.exp (-τref / x) - 1))⁻¹)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((τsyn * (Real.exp (-τref / τsyn) - 1))⁻¹)) := by
      have hsub : Filter.Tendsto
          (fun x : ℝ => τsyn * (Real.exp (-τref / τsyn) - 1) -
            x * (Real.exp (-τref / x) - 1))
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (τsyn * (Real.exp (-τref / τsyn) - 1) - 0)) :=
        tendsto_const_nhds.sub htail_lim
      rw [sub_zero] at hsub
      exact hsub.inv₀ hden_ne
    have hprod := hnum_lim.mul hden_lim
    have hlim_eq :
        ((α * gTot * τref * (0 / τsyn - 1)) / dE) *
          (τsyn * (Real.exp (-τref / τsyn) - 1))⁻¹ =
        (α * gTot * τref) / (dE * τsyn * (1 - Real.exp (-τref / τsyn))) := by
      have h1 : 1 - Real.exp (-τref / τsyn) ≠ 0 := by linarith
      have hflip : Real.exp (-τref / τsyn) - 1 = -(1 - Real.exp (-τref / τsyn)) := by ring
      rw [hflip]
      field_simp [hdE, hτsyn_ne, h1]
      ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxne : x ≠ 0 := ne_of_gt hx
    unfold weightTranslationBeta
    congr 1
    field_simp [hxne, hτsyn_ne, hdE]
  · intro R dt τsyn
    unfold tmRecovery
    ring
  · intro w τsyn dt n
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [tmConductanceSeq, ih, tmRecovery]
      ring
  · have hbase_le : ∀ s : ℝ, alphaBase s ≤ 1 ∧ (s ≠ 1 → alphaBase s < 1) := by
      intro s
      unfold alphaBase
      have hrew : Real.exp 1 * s * Real.exp (-s) = s * Real.exp (1 - s) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
      rw [hrew]
      have hle : s ≤ Real.exp (s - 1) := by
        have h := Real.add_one_le_exp (s - 1)
        linarith
      have hmul : s * Real.exp (1 - s) ≤ Real.exp (s - 1) * Real.exp (1 - s) :=
        mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos _))
      have heq1 : Real.exp (s - 1) * Real.exp (1 - s) = 1 := by
        rw [← Real.exp_add, show s - 1 + (1 - s) = 0 by ring, Real.exp_zero]
      refine ⟨by linarith, fun hne => ?_⟩
      have hlt : s < Real.exp (s - 1) := by
        have h := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
        linarith
      have hmul' : s * Real.exp (1 - s) < Real.exp (s - 1) * Real.exp (1 - s) :=
        mul_lt_mul_of_pos_right hlt (Real.exp_pos _)
      linarith
    have hbase_one : alphaBase 1 = 1 := by
      unfold alphaBase
      rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hbase_deriv : ∀ s : ℝ,
        HasDerivAt alphaBase (Real.exp 1 * (1 - s) * Real.exp (-s)) s := by
      intro s
      have h1 : HasDerivAt (fun x : ℝ => Real.exp 1 * x) (Real.exp 1) s := by
        simpa using (hasDerivAt_id s).const_mul (Real.exp 1)
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-s)) s :=
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by ring)
    have hmono : StrictMonoOn alphaBase (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      · intro s _; exact (hbase_deriv s).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hbase_deriv s).deriv]
        exact mul_pos (mul_pos (Real.exp_pos 1) (by linarith [hs.2])) (Real.exp_pos _)
    have hanti : StrictAntiOn alphaBase (Set.Ici 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Ici 1)
      · intro s _; exact (hbase_deriv s).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hbase_deriv s).deriv]
        exact mul_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (Real.exp_pos 1) (by linarith [Set.mem_Ioi.mp hs])) (Real.exp_pos _)
    refine ⟨hbase_le, hbase_one, hmono, hanti, ?_⟩
    intro q1 τa t1 t2 hq1 hτa ht1_0 ht1_1 ht2_1 hbt1 hbt2
    have hτa_ne : τa ≠ 0 := ne_of_gt hτa
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold alphaPSP
      simp [hbt1]
    · unfold alphaPSP
      have harg : (t2 - t1) * τa / τa + t1 = t2 := by field_simp [hτa_ne]; ring
      rw [harg, hbt2]
      ring
    · unfold alphaPSP
      have harg : (1 - t1) * τa / τa + t1 = 1 := by field_simp [hτa_ne]; ring
      rw [harg, hbase_one]
      ring
    · intro t ht0 htmax
      unfold alphaPSP
      set s := t / τa + t1
      have hs1 : t1 < s := by
        have : 0 < t / τa := div_pos ht0 hτa
        linarith
      have hs2 : s < t2 := by
        have : t / τa < t2 - t1 := (div_lt_iff₀ hτa).mpr htmax
        linarith
      have hgt_half : 1 / 2 < alphaBase s := by
        rcases le_or_gt s 1 with hs_le | hs_gt
        · rw [← hbt1]
          exact hmono ⟨le_of_lt ht1_0, le_of_lt ht1_1⟩ ⟨by linarith, hs_le⟩ hs1
        · rw [← hbt2]
          exact hanti (le_of_lt hs_gt) (le_of_lt ht2_1) hs2
      have hle_one : alphaBase s ≤ 1 := (hbase_le s).1
      exact ⟨mul_pos hq1 (by linarith), by nlinarith⟩
  · intro m w tArr tLast τsyn hτsyn wLast t
    dsimp only [wLast]
    unfold chainTail
    rw [← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hexp : Real.exp (-(t - tArr j) / τsyn) =
        Real.exp (-(tLast - tArr j) / τsyn) * Real.exp (-(t - tLast) / τsyn) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [hτsyn]
      ring
    rw [hexp]
    ring

/-! ### Solution 5: Knill-Kersten Explaining Away, Normalized KL & Symmetric Dirichlet -/

theorem solution_knill_kersten_explaining_away_and_normalized_kl :
    StatementKnillKerstenExplainingAwayAndNormalizedKL := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p1 p2 q3 q4
    refine ⟨?_, ?_⟩
    · simp only [Fintype.sum_bool, kkJoint, bernProb, ↓reduceIte, Bool.false_eq_true]
      ring
    · intro z1 z4
      simp only [Fintype.sum_bool, kkJoint, bernProb, ↓reduceIte, Bool.false_eq_true]
      cases z1 <;> cases z4 <;> simp <;> ring
  · intro p1 p2 r0 r1 s0 s1 c0 c1 hp1_0 hp1_1 hp2_0 hp2_1
      hr0_0 _ hr1_0 _ hs0_0 _ hs1_0 _ hc0_0 hc0_1 hc1_0 hc1_1
    dsimp only
    let q3 : Bool → Bool → ℝ := fun z1 z2 =>
      if z2 then (if z1 then s1 else s0) else (if z1 then r1 else r0)
    let q4 : Bool → ℝ := fun z2 => if z2 then c1 else c0
    set D0 := (1 - p1) * ((1 - p2) * r0 * (1 - c0) + p2 * s0 * (1 - c1)) +
      p1 * ((1 - p2) * r1 * (1 - c0) + p2 * s1 * (1 - c1))
    set D1 := (1 - p1) * ((1 - p2) * r0 * c0 + p2 * s0 * c1) +
      p1 * ((1 - p2) * r1 * c0 + p2 * s1 * c1)
    have hD0 : 0 < D0 := by
      have h1 : 0 < (1 - p2) * r0 * (1 - c0) := by
        exact mul_pos (mul_pos (by linarith) hr0_0) (by linarith)
      have h2 : 0 < p2 * s0 * (1 - c1) := by
        exact mul_pos (mul_pos hp2_0 hs0_0) (by linarith)
      have h3 : 0 < (1 - p2) * r1 * (1 - c0) := by
        exact mul_pos (mul_pos (by linarith) hr1_0) (by linarith)
      have h4 : 0 < p2 * s1 * (1 - c1) := by
        exact mul_pos (mul_pos hp2_0 hs1_0) (by linarith)
      dsimp only [D0]
      nlinarith
    have hD1 : 0 < D1 := by
      have h1 : 0 < (1 - p2) * r0 * c0 := mul_pos (mul_pos (by linarith) hr0_0) hc0_0
      have h2 : 0 < p2 * s0 * c1 := mul_pos (mul_pos hp2_0 hs0_0) hc1_0
      have h3 : 0 < (1 - p2) * r1 * c0 := mul_pos (mul_pos (by linarith) hr1_0) hc0_0
      have h4 : 0 < p2 * s1 * c1 := mul_pos (mul_pos hp2_0 hs1_0) hc1_0
      dsimp only [D1]
      nlinarith
    have hpost0 :
        kkPosteriorZ1 p1 p2 q3 q4 false =
          (p1 * ((1 - p2) * r1 * (1 - c0) + p2 * s1 * (1 - c1))) / D0 := by
      unfold kkPosteriorZ1 kkJoint bernProb
      simp only [Fintype.sum_bool, q3, q4, ↓reduceIte, Bool.false_eq_true]
      congr 1
      · ring
      · dsimp only [D0]; ring
    have hpost1 :
        kkPosteriorZ1 p1 p2 q3 q4 true =
          (p1 * ((1 - p2) * r1 * c0 + p2 * s1 * c1)) / D1 := by
      unfold kkPosteriorZ1 kkJoint bernProb
      simp only [Fintype.sum_bool, q3, q4, ↓reduceIte, Bool.false_eq_true]
      congr 1
      · ring
      · dsimp only [D1]; ring
    have hdiff :
        kkPosteriorZ1 p1 p2 q3 q4 false - kkPosteriorZ1 p1 p2 q3 q4 true =
          (p1 * (1 - p1) * p2 * (1 - p2) * (c1 - c0) * (r1 * s0 - r0 * s1)) / (D0 * D1) := by
      rw [hpost0, hpost1]
      field_simp [ne_of_gt hD0, ne_of_gt hD1]
      dsimp only [D0, D1]
      ring
    have hpref : 0 < p1 * (1 - p1) * p2 * (1 - p2) :=
      mul_pos (mul_pos (mul_pos hp1_0 (by linarith)) hp2_0) (by linarith)
    constructor
    · intro hgt
      have hpos : 0 < (p1 * (1 - p1) * p2 * (1 - p2) * ((c1 - c0) * (r1 * s0 - r0 * s1))) /
          (D0 * D1) := by
        have h : 0 < kkPosteriorZ1 p1 p2 q3 q4 false - kkPosteriorZ1 p1 p2 q3 q4 true := by linarith
        rw [hdiff] at h
        convert h using 1
        ring
      have hnum : 0 < p1 * (1 - p1) * p2 * (1 - p2) * ((c1 - c0) * (r1 * s0 - r0 * s1)) :=
        (div_pos_iff_of_pos_right (mul_pos hD0 hD1)).mp hpos
      exact pos_of_mul_pos_right hnum (le_of_lt hpref)
    · intro hdet
      have hpos : 0 < kkPosteriorZ1 p1 p2 q3 q4 false - kkPosteriorZ1 p1 p2 q3 q4 true := by
        rw [hdiff]
        have hnum : 0 < p1 * (1 - p1) * p2 * (1 - p2) * (c1 - c0) * (r1 * s0 - r0 * s1) := by
          have : p1 * (1 - p1) * p2 * (1 - p2) * (c1 - c0) * (r1 * s0 - r0 * s1) =
              (p1 * (1 - p1) * p2 * (1 - p2)) * ((c1 - c0) * (r1 * s0 - r0 * s1)) := by ring
          rw [this]
          exact mul_pos hpref hdet
        exact div_pos hnum (mul_pos hD0 hD1)
      linarith
  · intro N hN p q hp hq hp1 hq1
    have hpi_lt_one : ∀ i : Fin N, p i < 1 := by
      intro i
      have hex : ∃ j : Fin N, j ≠ i := by
        by_cases h0 : i.1 = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; simp [h0] at this⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; simp at this; exact h0 this.symm⟩
      obtain ⟨j, hji⟩ := hex
      have hle : p i + p j ≤ ∑ k : Fin N, p k := by
        rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)]
        have hmemj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ p hmemj]
        have hrest : 0 ≤ ∑ k ∈ (Finset.univ.erase i).erase j, p k :=
          Finset.sum_nonneg fun k _ => le_of_lt (hp k)
        linarith
      linarith [hp j]
    have hHpos : 0 < shannonEntropy p := by
      unfold shannonEntropy
      rw [← Finset.sum_neg_distrib]
      have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      refine Finset.sum_pos (fun i _ => ?_) hne
      have hlog : Real.log (p i) < 0 := Real.log_neg (hp i) (hpi_lt_one i)
      have hneg : p i * Real.log (p i) < 0 := mul_neg_of_pos_of_neg (hp i) hlog
      linarith
    have hterm_ge : ∀ i : Fin N, q i - p i ≤ q i * Real.log (q i / p i) := by
      intro i
      have hr_pos : 0 < p i / q i := div_pos (hp i) (hq i)
      have hlog_le : Real.log (p i / q i) ≤ p i / q i - 1 := by
        have h := Real.add_one_le_exp (p i / q i - 1)
        have h1 : p i / q i ≤ Real.exp (p i / q i - 1) := by linarith
        exact (Real.log_le_iff_le_exp hr_pos).mpr h1
      have hlog_flip : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog_flip]
      have hmul : q i * Real.log (p i / q i) ≤ q i * (p i / q i - 1) :=
        mul_le_mul_of_nonneg_left hlog_le (le_of_lt (hq i))
      have hsimp : q i * (p i / q i - 1) = p i - q i := by
        field_simp [ne_of_gt (hq i)]
      linarith
    have hKL_nonneg : 0 ≤ klDiv q p := by
      unfold klDiv
      have hsum : (∑ i : Fin N, (q i - p i)) ≤ ∑ i : Fin N, q i * Real.log (q i / p i) :=
        Finset.sum_le_sum fun i _ => hterm_ge i
      rw [Finset.sum_sub_distrib, hq1, hp1, sub_self] at hsum
      exact hsum
    have hnorm_nonneg : 0 ≤ normKLDiv q p := div_nonneg hKL_nonneg (le_of_lt hHpos)
    refine ⟨hHpos, hKL_nonneg, hnorm_nonneg, ?_⟩
    constructor
    · intro hzero
      have hKL0 : klDiv q p = 0 := by
        unfold normKLDiv at hzero
        exact (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hHpos)
      have hdiff_sum :
          ∑ i : Fin N, (q i * Real.log (q i / p i) - (q i - p i)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq1, hp1, sub_self, sub_zero]
        exact hKL0
      have hall0 : ∀ i : Fin N, q i * Real.log (q i / p i) - (q i - p i) = 0 := by
        have h := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => sub_nonneg.mpr (hterm_ge i))).mp hdiff_sum
        exact fun i => h i (Finset.mem_univ i)
      funext i
      by_contra hne
      have hne_sub : p i / q i - 1 ≠ 0 := by
        intro h0
        apply hne
        have h1 : p i / q i = 1 := sub_eq_zero.mp h0
        have h2 : p i = q i := (div_eq_one_iff_eq (ne_of_gt (hq i))).mp h1
        exact h2.symm
      have hstrict_exp : p i / q i < Real.exp (p i / q i - 1) := by
        have h := Real.add_one_lt_exp hne_sub
        linarith
      have hstrict_log : Real.log (p i / q i) < p i / q i - 1 :=
        (Real.log_lt_iff_lt_exp (div_pos (hp i) (hq i))).mpr hstrict_exp
      have hlog_flip : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [← Real.log_inv, inv_div]
      have hmul : q i * Real.log (p i / q i) < q i * (p i / q i - 1) :=
        mul_lt_mul_of_pos_left hstrict_log (hq i)
      have hsimp : q i * (p i / q i - 1) = p i - q i := by
        field_simp [ne_of_gt (hq i)]
      have hgt : q i - p i < q i * Real.log (q i / p i) := by
        rw [hlog_flip]; linarith
      linarith [hall0 i]
    · intro hqp
      rw [hqp]
      unfold normKLDiv klDiv
      have h0 : ∑ i : Fin N, p i * Real.log (p i / p i) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [div_self (ne_of_gt (hp i)), Real.log_one, mul_zero]
      rw [h0, zero_div]
  · intro η hη
    have hη_ne : η ≠ 0 := ne_of_gt hη
    have h2η_pos : 0 < 2 * η := by linarith
    have h2η_ne : 2 * η ≠ 0 := ne_of_gt h2η_pos
    have hGη : 0 < Real.Gamma η := Real.Gamma_pos_of_pos hη
    have hG2η : 0 < Real.Gamma (2 * η) := Real.Gamma_pos_of_pos h2η_pos
    have hGη_ne : Real.Gamma η ≠ 0 := ne_of_gt hGη
    have hG2η_ne : Real.Gamma (2 * η) ≠ 0 := ne_of_gt hG2η
    have hG_add1 : Real.Gamma (η + 1) = η * Real.Gamma η := Real.Gamma_add_one hη_ne
    have hG_add2 : Real.Gamma (η + 2) = (η + 1) * (η * Real.Gamma η) := by
      have h1 : η + 2 = (η + 1) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith), hG_add1]
    have hG2_add1 : Real.Gamma (η + 1 + η) = (2 * η) * Real.Gamma (2 * η) := by
      have h1 : η + 1 + η = (2 * η) + 1 := by ring
      rw [h1, Real.Gamma_add_one h2η_ne]
    have hG2_add2 : Real.Gamma (η + 2 + η) = (2 * η + 1) * ((2 * η) * Real.Gamma (2 * η)) := by
      have h1 : η + 2 + η = (2 * η + 1) + 1 := by ring
      rw [h1, Real.Gamma_add_one (by linarith), Real.Gamma_add_one h2η_ne]
    have h2sum : η + η = 2 * η := by ring
    have hmean : betaFn (η + 1) η / betaFn η η = 1 / 2 := by
      unfold betaFn
      rw [h2sum, hG_add1, hG2_add1]
      field_simp [hη_ne, hGη_ne, hG2η_ne]
    have hm2 : betaFn (η + 2) η / betaFn η η = (η + 1) / (2 * (2 * η + 1)) := by
      unfold betaFn
      rw [h2sum, hG_add2, hG2_add2]
      have h21 : 2 * η + 1 ≠ 0 := by linarith
      field_simp [hη_ne, h21, hGη_ne, hG2η_ne]
    refine ⟨hmean, hm2, ?_, ?_⟩
    · rw [hmean, hm2]
      have h21 : 2 * η + 1 ≠ 0 := by linarith
      field_simp [h21]
      ring
    · intro η2 hlt
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

end BioProblems.LIFNetworkDiscreteInference
