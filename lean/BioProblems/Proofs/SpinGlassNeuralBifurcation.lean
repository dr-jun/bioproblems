import BioProblems.Statements.SpinGlassNeuralBifurcation

/-!
# Formal Proofs for Optimized Brute-Force Algorithms for the Bifurcation Analysis of a Spin-Glass-Like Neural Network Model

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites and all
4 verbatim-verified mathematical errata (audited directly against `Article.tex`) for:

Diego Fasoli & Stefano Panzeri (2017),
*Optimized brute-force algorithms for the bifurcation analysis of a spin-glass-like neural network model*,
arXiv:1705.05647 (published *Physical Review E* 99, 012316, DOI:10.1103/PhysRevE.99.012316).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.SpinGlassNeuralBifurcation

noncomputable section

open Matrix Finset

/-! ### Auxiliary Lemmas -/

private lemma transitionFactor_paperSgn_eq {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (ν ν' : State N) (j : Fin N) :
    transitionFactor paperSgn net I ν ν' j =
      if ν' j = nextState net I ν j then 1 else 0 := by
  unfold transitionFactor nextState heaviside paperSgn altSign
  set V := membranePotential net I ν j
  set θ := net.theta j
  by_cases h : 0 < V - θ
  · have hlt : θ - V < 0 := by linarith
    cases hν : ν' j
    · simp [h, hlt]
    · simp [h, hlt]; norm_num
  · have hge : ¬ (θ - V < 0) := by linarith
    cases hν : ν' j
    · simp [h, hge]; norm_num
    · simp [h, hge]

private lemma transitionProb_paperSgn_eq {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (ν' ν : State N) :
    transitionProb paperSgn net I ν' ν = if ν' = nextState net I ν then 1 else 0 := by
  unfold transitionProb
  by_cases h : ν' = nextState net I ν
  · rw [if_pos h]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [transitionFactor_paperSgn_eq, h, if_pos rfl]
  · rw [if_neg h]
    have hex : ∃ j : Fin N, ν' j ≠ nextState net I ν j := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨j0, hj0⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j0) ?_
    rw [transitionFactor_paperSgn_eq, if_neg hj0]

private lemma transitionProbEq3_eq {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N)
    (I : Fin N → ℝ) (ν' ν : State N) :
    transitionProbEq3 sgnFn net I ν' ν = transitionProb sgnFn net I ν' ν := by
  unfold transitionProbEq3 transitionProb transitionFactor
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpow : ((1 : ℝ) / 2) ^ N = 1 / (2 : ℝ) ^ N := by
    rw [one_div, inv_pow, one_div]
  rw [hpow]

private lemma transitionProb_sum_one {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N)
    (I : Fin N → ℝ) (ν : State N) :
    ∑ ν' : State N, transitionProb sgnFn net I ν' ν = 1 := by
  unfold transitionProb
  have hps :
      ∏ j : Fin N, (∑ b : Bool,
        ((1 : ℝ) / 2) * (1 + altSign b * sgnFn (net.theta j - membranePotential net I ν j))) =
      ∑ ν' : State N, ∏ j : Fin N, transitionFactor sgnFn net I ν ν' j := by
    simpa [transitionFactor] using
      (Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
        ((1 : ℝ) / 2) * (1 + altSign b * sgnFn (net.theta j - membranePotential net I ν j))))
  rw [← hps]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [Fintype.sum_bool]
  simp [altSign]
  ring

private lemma nextState_coord_iff {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (ν : State N) (j : Fin N) (b : Bool) :
    nextState net I ν j = b ↔
      (b = false → I j ≤ critCurrent net ν j) ∧
      (b = true → critCurrent net ν j < I j) := by
  unfold nextState heaviside membranePotential critCurrent
  cases b
  · simp only [decide_eq_false_iff_not, not_lt, true_imp_iff, Bool.false_eq_true, false_imp_iff,
      and_true]
    constructor <;> intro h <;> linarith
  · simp only [decide_eq_true_eq, Bool.true_eq_false, false_imp_iff, true_imp_iff, true_and]
    constructor <;> intro h <;> linarith

private lemma isStationary_iff_ineq {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (ν : State N) :
    isStationary net I ν ↔
      ∀ j : Fin N,
        (ν j = false → I j ≤ critCurrent net ν j) ∧
        (ν j = true → critCurrent net ν j < I j) := by
  unfold isStationary
  constructor
  · intro h j
    have hj : nextState net I ν j = ν j := congrFun h j
    exact (nextState_coord_iff net I ν j (ν j)).mp hj
  · intro h
    funext j
    exact (nextState_coord_iff net I ν j (ν j)).mpr (h j)

private lemma cyclicNext_bijective {T : ℕ} (hT : 0 < T) :
    Function.Bijective (cyclicNext hT) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro a b h
  have hval : (a.val + 1) % T = (b.val + 1) % T := congrArg Fin.val h
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  by_cases ha1 : a.val + 1 < T <;> by_cases hb1 : b.val + 1 < T
  · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hval; omega
  · have hb_eq : b.val + 1 = T := by omega
    rw [Nat.mod_eq_of_lt ha1, hb_eq, Nat.mod_self] at hval; omega
  · have ha_eq : a.val + 1 = T := by omega
    rw [ha_eq, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hval; omega
  · omega

private lemma cyclicNext_iterate {T : ℕ} (hT : 0 < T) (t : Fin T) (m : ℕ) :
    ((cyclicNext hT)^[m] t).val = (t.val + m) % T := by
  induction m with
  | zero => simp [Nat.mod_eq_of_lt t.isLt]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (((cyclicNext hT)^[k] t).val + 1) % T = (t.val + (k + 1)) % T
    rw [ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

private lemma closedTrajectory_iterate {N T : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (hT : 0 < T) (orbit : Fin T → State N) (hclosed : isClosedTrajectory net I hT orbit)
    (t : Fin T) (m : ℕ) :
    (nextState net I)^[m] (orbit t) = orbit ((cyclicNext hT)^[m] t) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hclosed]

private lemma golesEnergy_diff_symm {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (hSym : ∀ i j, net.J i j = net.J j i) (x y z : State N) :
    golesEnergy net I z x - golesEnergy net I x y =
      -∑ i : Fin N, net.M i * (bitVal (z i) - bitVal (y i)) *
        (membranePotential net I x i - net.theta i) := by
  unfold golesEnergy
  have hswap :
      ∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (x i) * bitVal (y j) =
        ∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (y i) * bitVal (x j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hSym j i]
    ring
  rw [hswap]
  have hquad :
      -(∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (z i) * bitVal (x j)) +
        ∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (y i) * bitVal (x j) =
      -∑ i : Fin N, (bitVal (z i) - bitVal (y i)) * ∑ j : Fin N, net.J i j * bitVal (x j) := by
    have h1 :
        -(∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (z i) * bitVal (x j)) +
          ∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (y i) * bitVal (x j) =
        ∑ i : Fin N,
          (-(∑ j : Fin N, net.J i j * bitVal (z i) * bitVal (x j)) +
            ∑ j : Fin N, net.J i j * bitVal (y i) * bitVal (x j)) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlin :
      (∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (z i) + bitVal (x i))) -
        (∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (x i) + bitVal (y i))) =
      ∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (z i) - bitVal (y i)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hrhs_term : ∀ i : Fin N,
      net.M i * (bitVal (z i) - bitVal (y i)) * (membranePotential net I x i - net.theta i) =
        (bitVal (z i) - bitVal (y i)) * (∑ j : Fin N, net.J i j * bitVal (x j)) -
          net.M i * (net.theta i - I i) * (bitVal (z i) - bitVal (y i)) := by
    intro i
    unfold membranePotential
    have hMne : net.M i ≠ 0 := ne_of_gt (net.M_pos i)
    field_simp [hMne]
    ring
  calc
    (-(∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (z i) * bitVal (x j)) +
        ∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (z i) + bitVal (x i))) -
      (-(∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (y i) * bitVal (x j)) +
        ∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (x i) + bitVal (y i)))
        = (-(∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (z i) * bitVal (x j)) +
            ∑ i : Fin N, ∑ j : Fin N, net.J i j * bitVal (y i) * bitVal (x j)) +
          ((∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (z i) + bitVal (x i))) -
            (∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (x i) + bitVal (y i)))) := by
          ring
    _ = -∑ i : Fin N, (bitVal (z i) - bitVal (y i)) * ∑ j : Fin N, net.J i j * bitVal (x j) +
          ∑ i : Fin N, net.M i * (net.theta i - I i) * (bitVal (z i) - bitVal (y i)) := by
          rw [hquad, hlin]
    _ = -∑ i : Fin N, net.M i * (bitVal (z i) - bitVal (y i)) *
          (membranePotential net I x i - net.theta i) := by
          simp_rw [hrhs_term]
          rw [Finset.sum_sub_distrib]
          ring

private lemma goles_step_term_nonneg {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (x y : State N) (i : Fin N) :
    0 ≤ net.M i * (bitVal (nextState net I x i) - bitVal (y i)) *
      (membranePotential net I x i - net.theta i) := by
  have hM : 0 < net.M i := net.M_pos i
  unfold nextState heaviside
  set d := membranePotential net I x i - net.theta i
  by_cases hd : 0 < d
  · cases hy : y i
    · simp only [decide_eq_true_eq.mpr hd, bitVal, ↓reduceIte, Bool.false_eq_true, sub_zero, mul_one]
      exact mul_nonneg (le_of_lt hM) (le_of_lt hd)
    · simp [decide_eq_true_eq.mpr hd, bitVal]
  · have hle : d ≤ 0 := not_lt.mp hd
    cases hy : y i
    · simp [decide_eq_false_iff_not.mpr hd, bitVal]
    · simp only [decide_eq_false_iff_not.mpr hd, bitVal, Bool.false_eq_true, ↓reduceIte, zero_sub]
      nlinarith

private lemma goles_step_term_pos_of_flip_up {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ)
    (x y : State N) (i : Fin N)
    (hz : nextState net I x i = true) (hy : y i = false) :
    0 < net.M i * (bitVal (nextState net I x i) - bitVal (y i)) *
      (membranePotential net I x i - net.theta i) := by
  have hM : 0 < net.M i := net.M_pos i
  have hd : 0 < membranePotential net I x i - net.theta i := by
    unfold nextState heaviside at hz
    exact decide_eq_true_eq.mp hz
  rw [hz, hy]
  simp only [bitVal, ↓reduceIte, Bool.false_eq_true, sub_zero, mul_one]
  exact mul_pos hM hd

private lemma fact_gt_self_of_ge_four : ∀ n : ℕ, 4 ≤ n → n < Nat.factorial (n - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | n + 5, _ => by
    have ih : n + 4 < Nat.factorial (n + 3) := fact_gt_self_of_ge_four (n + 4) (by omega)
    have hstep : Nat.factorial (n + 4) = (n + 4) * Nat.factorial (n + 3) := Nat.factorial_succ _
    change n + 5 < Nat.factorial (n + 4)
    rw [hstep]
    nlinarith

private lemma oscRatio_index_reversal (calN : ℕ) (hN : 2 ≤ calN) :
    oscRatio calN =
      ∑ j ∈ Finset.range (calN - 1),
        ((calN : ℝ) / ((calN - j : ℕ) : ℝ)) * (1 / ((Nat.factorial j : ℕ) : ℝ)) := by
  unfold oscRatio oscCount
  have hfact_pos : (0 : ℝ) < (Nat.factorial (calN - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_bij (fun k _ => calN - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨calN - j, ?_, ?_⟩
    · rw [Finset.mem_Icc]; omega
    · omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hkj : calN - (calN - k) = k := by omega
    rw [hkj]
    have hk_pos : 0 < k := by omega
    have hkm1 : k = (k - 1) + 1 := by omega
    have hchoose : Nat.choose calN k * Nat.factorial k * Nat.factorial (calN - k) =
        Nat.factorial calN := Nat.choose_mul_factorial_mul_factorial hk.2
    have hfact_k : Nat.factorial k = k * Nat.factorial (k - 1) := by
      conv_lhs => rw [hkm1, Nat.factorial_succ]
      rw [← hkm1]
    have hfact_N : Nat.factorial calN = calN * Nat.factorial (calN - 1) := by
      have hNm1 : calN = (calN - 1) + 1 := by omega
      conv_lhs => rw [hNm1, Nat.factorial_succ]
      rw [← hNm1]
    have hnat :
        (Nat.choose calN k * Nat.factorial (k - 1)) * (k * Nat.factorial (calN - k)) =
          calN * Nat.factorial (calN - 1) := by
      calc
        (Nat.choose calN k * Nat.factorial (k - 1)) * (k * Nat.factorial (calN - k))
            = Nat.choose calN k * (k * Nat.factorial (k - 1)) * Nat.factorial (calN - k) := by ring
        _ = Nat.choose calN k * Nat.factorial k * Nat.factorial (calN - k) := by rw [← hfact_k]
        _ = Nat.factorial calN := hchoose
        _ = calN * Nat.factorial (calN - 1) := hfact_N
    have hreal :
        ((Nat.choose calN k * Nat.factorial (k - 1) : ℕ) : ℝ) *
            ((k : ℝ) * (Nat.factorial (calN - k) : ℝ)) =
          (calN : ℝ) * (Nat.factorial (calN - 1) : ℝ) := by
      exact_mod_cast hnat
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfj_ne : (Nat.factorial (calN - k) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfN_ne : (Nat.factorial (calN - 1) : ℝ) ≠ 0 := ne_of_gt hfact_pos
    field_simp [hk_ne, hfj_ne, hfN_ne]
    linarith

private lemma Q_set_eq_insert {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    Q_set J j = insert j (inNeighbors J j) := by
  ext k
  simp only [Q_set, P_set, inNeighbors, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
    true_and, Finset.mem_insert]
  tauto

private lemma prefixUnion_succ {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    prefixUnion J (j.val + 1) = prefixUnion J j.val ∪ Q_set J j := by
  ext k
  simp only [prefixUnion, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨n, hn, hkn⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | heq
    · exact Or.inl ⟨n, hlt, hkn⟩
    · have hnj : n = j := Fin.ext heq
      subst hnj
      exact Or.inr hkn
  · rintro (⟨n, hlt, hkn⟩ | hkj)
    · exact ⟨n, Nat.lt_succ_of_lt hlt, hkn⟩
    · exact ⟨j, Nat.lt_succ_self j.val, hkj⟩

private lemma prefixUnion_card_succ {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N) :
    (prefixUnion J (j.val + 1)).card = (prefixUnion J j.val).card + deltaExact J j := by
  rw [prefixUnion_succ, deltaExact]
  have hcu := Finset.card_union_add_card_inter (prefixUnion J j.val) (Q_set J j)
  have hinter : prefixUnion J j.val ∩ Q_set J j = R_set J j := by
    rw [Finset.inter_comm]; rfl
  have hle : (R_set J j).card ≤ (Q_set J j).card :=
    Finset.card_le_card Finset.inter_subset_left
  rw [hinter] at hcu
  omega

private lemma sum_deltaExact_eq_prefixUnion_card {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) :
    ∀ m : ℕ, m ≤ N →
      ∑ n ∈ Finset.univ.filter (fun n : Fin N => n.val < m), deltaExact J n =
        (prefixUnion J m).card
  | 0, _ => by simp [prefixUnion]
  | m + 1, hm => by
    have ih := sum_deltaExact_eq_prefixUnion_card J m (by omega)
    set j : Fin N := ⟨m, hm⟩
    have hfilt :
        Finset.univ.filter (fun n : Fin N => n.val < m + 1) =
          insert j (Finset.univ.filter (fun n : Fin N => n.val < m)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, j]
      omega
    have hj_not : j ∉ Finset.univ.filter (fun n : Fin N => n.val < m) := by
      simp [j]
    rw [hfilt, Finset.sum_insert hj_not, ih]
    have hstep := prefixUnion_card_succ J j
    change deltaExact J j + (prefixUnion J j.val).card = (prefixUnion J (j.val + 1)).card
    omega

private lemma fcTwoPop_membranePotential {NE NI : ℕ} (hN : 2 ≤ NE + NI)
    (JEE JEI JIE JII thetaE thetaI IE II : ℝ) (ν : State (NE + NI)) (i : Fin (NE + NI)) :
    membranePotential (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
        (twoPopStimulus NE NI IE II) ν i =
      if i.val < NE then
        (1 / ((NE + NI - 1 : ℕ) : ℝ)) *
          (JEE * ((excActiveCount NE NI ν : ℝ) - bitVal (ν i)) +
            JEI * (inhActiveCount NE NI ν : ℝ)) + IE
      else
        (1 / ((NE + NI - 1 : ℕ) : ℝ)) *
          (JIE * (excActiveCount NE NI ν : ℝ) +
            JII * ((inhActiveCount NE NI ν : ℝ) - bitVal (ν i))) + II := by
  unfold membranePotential fcTwoPopNet fcTwoPopMatrix twoPopStimulus
  have hsum_exc :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE), bitVal (ν j) =
        (excActiveCount NE NI ν : ℝ) := by
    unfold excActiveCount bitVal
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter, Finset.filter_filter]
    simp
  have hsum_inh :
      ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE), bitVal (ν j) =
        (inhActiveCount NE NI ν : ℝ) := by
    unfold inhActiveCount bitVal
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr ?_ (fun _ _ => by simp)
    ext j
    simp [not_lt]
  split_ifs with hi
  · congr 1
    congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (NE + NI))))
      (p := fun j : Fin (NE + NI) => j.val < NE)
      (f := fun j =>
        (if i = j then 0
          else if i.val < NE then if j.val < NE then JEE else JEI
          else if j.val < NE then JIE else JII) * bitVal (ν j))
    rw [← hsplit]
    have hE :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE),
          (if i = j then 0
            else if i.val < NE then if j.val < NE then JEE else JEI
            else if j.val < NE then JIE else JII) * bitVal (ν j) =
        JEE * ((excActiveCount NE NI ν : ℝ) - bitVal (ν i)) := by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE) := by
        simp [hi]
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE),
            (if i = j then 0
              else if i.val < NE then if j.val < NE then JEE else JEI
              else if j.val < NE then JIE else JII) * bitVal (ν j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE),
            (JEE * bitVal (ν j) - if j = i then JEE * bitVal (ν i) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjE : j.val < NE := (Finset.mem_filter.mp hj).2
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, hi, hjE]
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_exc, Finset.sum_ite_eq']
      rw [if_pos hmem]
      ring
    have hI :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE),
          (if i = j then 0
            else if i.val < NE then if j.val < NE then JEE else JEI
            else if j.val < NE then JIE else JII) * bitVal (ν j) =
        JEI * (inhActiveCount NE NI ν : ℝ) := by
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE),
            (if i = j then 0
              else if i.val < NE then if j.val < NE then JEE else JEI
              else if j.val < NE then JIE else JII) * bitVal (ν j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE),
            JEI * bitVal (ν j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjI : ¬ j.val < NE := (Finset.mem_filter.mp hj).2
        have hij : i ≠ j := by intro heq; subst heq; exact hjI hi
        simp [hij, hi, hjI]
      rw [h1, ← Finset.mul_sum, hsum_inh]
    rw [hE, hI]
  · congr 1
    congr 1
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (NE + NI))))
      (p := fun j : Fin (NE + NI) => j.val < NE)
      (f := fun j =>
        (if i = j then 0
          else if i.val < NE then if j.val < NE then JEE else JEI
          else if j.val < NE then JIE else JII) * bitVal (ν j))
    rw [← hsplit]
    have hE :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE),
          (if i = j then 0
            else if i.val < NE then if j.val < NE then JEE else JEI
            else if j.val < NE then JIE else JII) * bitVal (ν j) =
        JIE * (excActiveCount NE NI ν : ℝ) := by
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE),
            (if i = j then 0
              else if i.val < NE then if j.val < NE then JEE else JEI
              else if j.val < NE then JIE else JII) * bitVal (ν j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => j.val < NE),
            JIE * bitVal (ν j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjE : j.val < NE := (Finset.mem_filter.mp hj).2
        have hij : i ≠ j := by intro heq; subst heq; exact hi hjE
        simp [hij, hi, hjE]
      rw [h1, ← Finset.mul_sum, hsum_exc]
    have hI :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE),
          (if i = j then 0
            else if i.val < NE then if j.val < NE then JEE else JEI
            else if j.val < NE then JIE else JII) * bitVal (ν j) =
        JII * ((inhActiveCount NE NI ν : ℝ) - bitVal (ν i)) := by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have h1 :
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE),
            (if i = j then 0
              else if i.val < NE then if j.val < NE then JEE else JEI
              else if j.val < NE then JIE else JII) * bitVal (ν j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin (NE + NI) => ¬ j.val < NE),
            (JII * bitVal (ν j) - if j = i then JII * bitVal (ν i) else 0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjI : ¬ j.val < NE := (Finset.mem_filter.mp hj).2
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, hi, hjI]
      rw [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_inh, Finset.sum_ite_eq']
      rw [if_pos hmem]
      ring
    rw [hE, hI]

/-! ### Theorem Suite 1: Binary Heaviside Dynamics, Markov Kernel `P`, `sgn(0)` Audit & Erratum 4 -/

/-- **Suite 1 (`Eqs. 1-3`; `SubSec. 2.1`, `Fig. 1` caption, `SubSec. 2.3.2`)**:
    Proves:
    (1) Exact algebraic equivalence between verbatim Eq. (3) and the factored transition probability
        matrix `P(nu' | nu)`;
    (2) Exact deterministic Kronecker-delta representation `P(nu' | nu) = 1_{nu' = nextState nu}`
        everywhere including on the threshold boundary `V_j = theta_j`, with `P in {0, 1}`;
    (3) Exact Markov column-stochasticity `sum_{nu' in {0,1}^N} P(nu' | nu) = 1` for EVERY choice
        of sign function `sgnFn` (both `paperSgn` and `stdSgn`);
    (4) Exact boundary `sgn(0)` audit: when `V_j = theta_j`, `paperSgn(0) = +1` is NECESSARY and
        SUFFICIENT for deterministic agreement with `H(0) = 0`, whereas `stdSgn(0) = 0` yields
        `transitionFactor = 1/2 notin {0, 1}` (explicit `N = 1` boundary witness);
    (5) **Verbatim Erratum 4a**: zero incoming degree `M = 0` (included in Fig. 1 caption's
        `M in [0, N-1]`) causes division by zero in Eq. (1), and even under the unique physically
        regularized zero-synapse convention `V_i(t+1) = I_i = 0`, EVERY threshold vector `theta`
        admits a UNIQUE stationary state (`card = 1 != 2`), refuting Fig. 1 caption's claim of
        "two stationary states, `forall M, N`" (whereas for `1 <= M < N` and `0 <= theta < 10`,
        both `allZero` and `allOne` ARE stationary);
    (6) **Verbatim Erratum 4b**: line 524's presynaptic threshold index typo `H(V_j - theta_i)`
        disagrees with Eq. (1)'s `H(V_j - theta_j)` whenever `theta_i != theta_j`. -/
theorem solution_dynamics_markov_kernel_and_boundary_audit :
    (∀ {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N) (I : Fin N → ℝ) (ν' ν : State N),
      transitionProbEq3 sgnFn net I ν' ν = transitionProb sgnFn net I ν' ν ∧
      ∑ μ : State N, transitionProb sgnFn net I μ ν = 1) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (ν' ν : State N),
      transitionProb paperSgn net I ν' ν = (if ν' = nextState net I ν then 1 else 0) ∧
      (transitionProb paperSgn net I ν' ν = 0 ∨ transitionProb paperSgn net I ν' ν = 1)) ∧
    (∀ {N : ℕ} (sgnFn : ℝ → ℝ) (net : SpinGlassNet N) (I : Fin N → ℝ) (ν ν' : State N) (j : Fin N),
      membranePotential net I ν j = net.theta j →
      transitionFactor paperSgn net I ν ν' j = (if ν' j = false then 1 else 0) ∧
      transitionFactor stdSgn net I ν ν' j = (1 : ℝ) / 2 ∧
      (transitionFactor sgnFn net I ν (allZero N) j = 1 ↔ sgnFn 0 = 1)) ∧
    (∃ (net1 : SpinGlassNet 1) (I1 : Fin 1 → ℝ),
      transitionProb paperSgn net1 I1 (allZero 1) (allZero 1) = 1 ∧
      transitionProb stdSgn net1 I1 (allZero 1) (allZero 1) = (1 : ℝ) / 2) ∧
    (∀ {N : ℕ} (θ : Fin N → ℝ),
      (∃! ν : State N, regularizedZeroDegNextState θ (fun _ => 0) ν = ν) ∧
      (Finset.univ.filter (fun ν : State N =>
        regularizedZeroDegNextState θ (fun _ => 0) ν = ν)).card = 1) ∧
    (∀ (N M_deg : ℕ) (hM : 0 < M_deg), M_deg < N →
      ∀ (θ : ℝ), 0 ≤ θ → θ < 10 →
        isStationary (circulantNet N M_deg hM 10 θ) (fun _ => 0) (allZero N) ∧
        isStationary (circulantNet N M_deg hM 10 θ) (fun _ => 0) (allOne N) ∧
        allZero N ≠ allOne N) ∧
    (heaviside ((2 : ℝ) - 1) = true ∧ heaviside ((2 : ℝ) - 3) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N sgnFn net I ν' ν
    exact ⟨transitionProbEq3_eq sgnFn net I ν' ν, transitionProb_sum_one sgnFn net I ν⟩
  · intro N net I ν' ν
    have h := transitionProb_paperSgn_eq net I ν' ν
    refine ⟨h, ?_⟩
    rw [h]
    split_ifs <;> simp
  · intro N sgnFn net I ν ν' j hbd
    refine ⟨?_, ?_, ?_⟩
    · unfold transitionFactor paperSgn altSign
      rw [hbd, sub_self]
      cases hν : ν' j
      · simp; norm_num
      · simp
    · unfold transitionFactor stdSgn altSign
      rw [hbd, sub_self]
      cases hν : ν' j <;> simp
    · unfold transitionFactor allZero altSign
      rw [hbd, sub_self]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      constructor <;> intro h <;> linarith
  · refine ⟨⟨![![0]], ![1], ![1], fun i => by fin_cases i; simp⟩, ![1], ?_, ?_⟩
    · rw [transitionProb_paperSgn_eq]
      have h0 : allZero 1 = nextState ⟨![![0]], ![1], ![1], fun i => by fin_cases i; simp⟩ ![1]
          (allZero 1) := by
        funext i; fin_cases i
        simp [allZero, nextState, membranePotential, heaviside, bitVal]
      rw [if_pos h0]
    · unfold transitionProb transitionFactor stdSgn membranePotential allZero altSign bitVal
      simp
  · intro N θ
    set νStar : State N := fun i => heaviside ((0 : ℝ) - θ i)
    have huniq : ∀ ν : State N, regularizedZeroDegNextState θ (fun _ => 0) ν = ν ↔ ν = νStar := by
      intro ν
      unfold regularizedZeroDegNextState
      constructor <;> intro h
      · exact h.symm
      · rw [h]
    refine ⟨⟨νStar, rfl, fun ν hν => (huniq ν).mp hν⟩, ?_⟩
    have hfilt :
        Finset.univ.filter (fun ν : State N =>
          regularizedZeroDegNextState θ (fun _ => 0) ν = ν) = {νStar} := by
      ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact huniq ν
    rw [hfilt, Finset.card_singleton]
  · intro N M_deg hM hMN θ hθ0 hθ10
    have hNpos : 0 < N := lt_trans hM hMN
    refine ⟨?_, ?_, ?_⟩
    · rw [isStationary_iff_ineq]
      intro j
      refine ⟨fun _ => ?_, fun h => by simp [allZero] at h⟩
      unfold critCurrent circulantNet allZero bitVal
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero]
      exact hθ0
    · rw [isStationary_iff_ineq]
      intro j
      refine ⟨fun h => by simp [allOne] at h, fun _ => ?_⟩
      unfold critCurrent circulantNet circulantMatrix allOne bitVal
      simp only [↓reduceIte, mul_one]
      have hsum :
          ∑ k : Fin N,
            (if 1 ≤ (k.val + N - j.val) % N ∧ (k.val + N - j.val) % N ≤ M_deg then (10 : ℝ) else 0) =
          (M_deg : ℝ) * 10 := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard :
            (Finset.univ.filter (fun k : Fin N =>
              1 ≤ (k.val + N - j.val) % N ∧ (k.val + N - j.val) % N ≤ M_deg)).card = M_deg := by
          have hbij :
              (Finset.univ.filter (fun k : Fin N =>
                1 ≤ (k.val + N - j.val) % N ∧ (k.val + N - j.val) % N ≤ M_deg)).card =
              (Finset.Icc 1 M_deg).card := by
            refine Finset.card_bij
              (fun k _ => (k.val + N - j.val) % N) ?_ ?_ ?_
            · intro k hk
              rw [Finset.mem_filter] at hk
              exact Finset.mem_Icc.mpr hk.2
            · intro k₁ hk₁ k₂ hk₂ heq
              apply Fin.ext
              have h1 := k₁.isLt
              have h2 := k₂.isLt
              have hj := j.isLt
              have hmod1 : (k₁.val + N - j.val) % N =
                  if j.val ≤ k₁.val then k₁.val - j.val else k₁.val + N - j.val := by
                split_ifs with hle
                · have : k₁.val + N - j.val = (k₁.val - j.val) + N := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · exact Nat.mod_eq_of_lt (by omega)
              have hmod2 : (k₂.val + N - j.val) % N =
                  if j.val ≤ k₂.val then k₂.val - j.val else k₂.val + N - j.val := by
                split_ifs with hle
                · have : k₂.val + N - j.val = (k₂.val - j.val) + N := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · exact Nat.mod_eq_of_lt (by omega)
              rw [hmod1, hmod2] at heq
              split_ifs at heq <;> omega
            · intro d hd
              rw [Finset.mem_Icc] at hd
              have hcalc : ((j.val + d) % N + N - j.val) % N = d := by
                have hj := j.isLt
                by_cases hjd : j.val + d < N
                · rw [Nat.mod_eq_of_lt hjd]
                  have : j.val + d + N - j.val = d + N := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                · have hsub : (j.val + d) % N = j.val + d - N := by
                    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
                  rw [hsub]
                  have : j.val + d - N + N - j.val = d := by omega
                  rw [this, Nat.mod_eq_of_lt (by omega)]
              refine ⟨⟨(j.val + d) % N, Nat.mod_lt _ hNpos⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                refine ⟨Finset.mem_univ _, ?_⟩
                change 1 ≤ ((j.val + d) % N + N - j.val) % N ∧
                  ((j.val + d) % N + N - j.val) % N ≤ M_deg
                rw [hcalc]
                exact hd
              · exact hcalc
          rw [hbij, Nat.card_Icc]
          omega
        exact_mod_cast hcard
      rw [hsum]
      have hMne : (M_deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcancel : 1 / (M_deg : ℝ) * ((M_deg : ℝ) * 10) = 10 := by
        field_simp [hMne]
      rw [hcancel]
      linarith
    · intro h
      have h0 := congrFun h ⟨0, hNpos⟩
      simp [allZero, allOne] at h0
  · constructor
    · simp [heaviside]
    · simp [heaviside]; norm_num

/-! ### Theorem Suite 2: Stationary Hypercube Inequalities & Multistability Geometry (Eqs. 4-6) -/

/-- **Suite 2 (`Eqs. 4-6`; `SubSec. 2.2.1`)**:
    Proves:
    (1) Exact inversion equivalence `P(nu | nu) = 1 <-> isStationary net I nu <->
        (nu_j = 0 -> I_j <= I*_j) /\ (nu_j = 1 -> I_j > I*_j)`;
    (2) Every one of the `2^N` binary states has a NON-EMPTY, CONVEX stationary stimulus hypercube
        `S(nu) subset R^N`;
    (3) Exact shared-stimulus range `(Lambda_I, Xi_I]` in `EReal` (handling empty active/silent
        index sets without undefined `max`/`min`), plus exact non-emptiness criterion
        `(exists I_val, groupStationaryAt net nu Gamma I_val) <-> Lambda_I < Xi_I`;
    (4) Exact pairwise multistability coexistence criterion in `R^N`: two states `nu_1, nu_2`
        coexist at some stimulus `I` iff on every disagreeing coordinate `j`, the firing state has
        strictly lower critical current than the silent state;
    (5) Every `M`-fold multistability coexistence region `{I | forall nu in A, isStationary net I nu}`
        is a convex set in `R^N`. -/
theorem solution_stationary_hypercube_and_multistability_geometry :
    (∀ {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (ν : State N),
      (transitionProb paperSgn net I ν ν = 1 ↔ isStationary net I ν) ∧
      (isStationary net I ν ↔
        ∀ j : Fin N,
          (ν j = false → I j ≤ critCurrent net ν j) ∧
          (ν j = true → critCurrent net ν j < I j))) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (ν : State N),
      (stationaryRegion net ν).Nonempty ∧ Convex ℝ (stationaryRegion net ν)) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (ν : State N) (Γ : Finset (Fin N)) (I_val : ℝ),
      (groupStationaryAt net ν Γ I_val ↔
        groupLambdaEReal net ν Γ < (I_val : EReal) ∧
        (I_val : EReal) ≤ groupXiEReal net ν Γ) ∧
      ((∃ x : ℝ, groupStationaryAt net ν Γ x) ↔
        groupLambdaEReal net ν Γ < groupXiEReal net ν Γ)) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (ν₁ ν₂ : State N),
      (∃ I : Fin N → ℝ, isStationary net I ν₁ ∧ isStationary net I ν₂) ↔
        ∀ j : Fin N,
          (ν₁ j = true → ν₂ j = false → critCurrent net ν₁ j < critCurrent net ν₂ j) ∧
          (ν₂ j = true → ν₁ j = false → critCurrent net ν₂ j < critCurrent net ν₁ j)) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (A : Finset (State N)),
      Convex ℝ {I : Fin N → ℝ | ∀ ν ∈ A, isStationary net I ν}) := by
  have hconvex_single : ∀ {N : ℕ} (net : SpinGlassNet N) (ν : State N),
      Convex ℝ (stationaryRegion net ν) := by
    intro N net ν I₁ hI₁ I₂ hI₂ a b ha hb hab
    have hI₁' : isStationary net I₁ ν := hI₁
    have hI₂' : isStationary net I₂ ν := hI₂
    rw [isStationary_iff_ineq] at hI₁' hI₂'
    change isStationary net (a • I₁ + b • I₂) ν
    rw [isStationary_iff_ineq]
    intro j
    have hj1 := hI₁' j
    have hj2 := hI₂' j
    constructor
    · intro h0
      have h1 := mul_le_mul_of_nonneg_left (hj1.1 h0) ha
      have h2 := mul_le_mul_of_nonneg_left (hj2.1 h0) hb
      have hcomb : a * critCurrent net ν j + b * critCurrent net ν j = critCurrent net ν j := by
        rw [← add_mul, hab, one_mul]
      change a * I₁ j + b * I₂ j ≤ critCurrent net ν j
      linarith
    · intro h1
      have h1' := hj1.2 h1
      have h2' := hj2.2 h1
      change critCurrent net ν j < a * I₁ j + b * I₂ j
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by linarith
        rw [ha0, hb1]; linarith
      · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        have hm1 := mul_lt_mul_of_pos_left h1' hapos
        have hm2 := mul_le_mul_of_nonneg_left (le_of_lt h2') hb
        have hcomb : a * critCurrent net ν j + b * critCurrent net ν j = critCurrent net ν j := by
          rw [← add_mul, hab, one_mul]
        linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro N net I ν
    constructor
    · rw [transitionProb_paperSgn_eq]
      unfold isStationary
      split_ifs with h
      · exact ⟨fun _ => h.symm, fun _ => rfl⟩
      · exact ⟨fun h0 => by norm_num at h0, fun h1 => (h h1.symm).elim⟩
    · exact isStationary_iff_ineq net I ν
  · intro N net ν
    refine ⟨?_, hconvex_single net ν⟩
    refine ⟨fun j => critCurrent net ν j + (if ν j then 1 else 0), ?_⟩
    change isStationary net _ ν
    rw [isStationary_iff_ineq]
    intro j
    cases ν j <;> simp
  · intro N net ν Γ I_val
    have hiff : ∀ x : ℝ, groupStationaryAt net ν Γ x ↔
        groupLambdaEReal net ν Γ < (x : EReal) ∧ (x : EReal) ≤ groupXiEReal net ν Γ := by
      intro x
      unfold groupStationaryAt groupLambdaEReal groupXiEReal
      rw [Finset.sup_lt_iff (EReal.bot_lt_coe x), Finset.le_inf_iff]
      constructor
      · rintro ⟨h1, h0⟩
        refine ⟨fun j hj => ?_, fun j hj => ?_⟩
        · rw [Finset.mem_filter] at hj
          exact EReal.coe_lt_coe_iff.mpr (h1 j hj.1 hj.2)
        · rw [Finset.mem_filter] at hj
          exact EReal.coe_le_coe_iff.mpr (h0 j hj.1 hj.2)
      · rintro ⟨h1, h0⟩
        refine ⟨fun j hj htrue => ?_, fun j hj hfalse => ?_⟩
        · exact EReal.coe_lt_coe_iff.mp (h1 j (Finset.mem_filter.mpr ⟨hj, htrue⟩))
        · exact EReal.coe_le_coe_iff.mp (h0 j (Finset.mem_filter.mpr ⟨hj, hfalse⟩))
    refine ⟨hiff I_val, ?_⟩
    constructor
    · rintro ⟨x, hx⟩
      have h := (hiff x).mp hx
      exact lt_of_lt_of_le h.1 h.2
    · intro hlt
      set S1 := Γ.filter (fun j => ν j = true)
      set S0 := Γ.filter (fun j => ν j = false)
      by_cases h0 : S0.Nonempty
      · set x : ℝ := S0.inf' h0 (fun j => critCurrent net ν j)
        have hx_eq : groupXiEReal net ν Γ = (x : EReal) := by
          unfold groupXiEReal
          change S0.inf (fun j => (critCurrent net ν j : EReal)) = (x : EReal)
          apply le_antisymm
          · obtain ⟨j0, hj0, hxj0⟩ := Finset.exists_mem_eq_inf' h0 (fun j => critCurrent net ν j)
            dsimp only [x]
            rw [hxj0]
            exact Finset.inf_le hj0
          · rw [Finset.le_inf_iff]
            intro j hj
            exact EReal.coe_le_coe_iff.mpr (Finset.inf'_le (fun j => critCurrent net ν j) hj)
        refine ⟨x, (hiff x).mpr ?_⟩
        rw [hx_eq] at hlt ⊢
        exact ⟨hlt, le_rfl⟩
      · have hS0_empty : S0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
        have hXi_top : groupXiEReal net ν Γ = ⊤ := by
          unfold groupXiEReal
          change S0.inf (fun j => (critCurrent net ν j : EReal)) = ⊤
          rw [hS0_empty, Finset.inf_empty]
        by_cases h1 : S1.Nonempty
        · set y : ℝ := S1.sup' h1 (fun j => critCurrent net ν j)
          have hy_eq : groupLambdaEReal net ν Γ = (y : EReal) := by
            unfold groupLambdaEReal
            change S1.sup (fun j => (critCurrent net ν j : EReal)) = (y : EReal)
            apply le_antisymm
            · rw [Finset.sup_le_iff]
              intro j hj
              exact EReal.coe_le_coe_iff.mpr (Finset.le_sup' (fun j => critCurrent net ν j) hj)
            · obtain ⟨j1, hj1, hyj1⟩ := Finset.exists_mem_eq_sup' h1 (fun j => critCurrent net ν j)
              dsimp only [y]
              rw [hyj1]
              exact Finset.le_sup (f := fun j => (critCurrent net ν j : EReal)) hj1
          refine ⟨y + 1, (hiff (y + 1)).mpr ?_⟩
          rw [hy_eq, hXi_top]
          exact ⟨EReal.coe_lt_coe_iff.mpr (by linarith), le_top⟩
        · have hS1_empty : S1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
          have hLam_bot : groupLambdaEReal net ν Γ = ⊥ := by
            unfold groupLambdaEReal
            change S1.sup (fun j => (critCurrent net ν j : EReal)) = ⊥
            rw [hS1_empty, Finset.sup_empty]
          refine ⟨0, (hiff 0).mpr ?_⟩
          rw [hLam_bot, hXi_top]
          exact ⟨EReal.bot_lt_coe 0, le_top⟩
  · intro N net ν₁ ν₂
    constructor
    · rintro ⟨I, h1, h2⟩ j
      rw [isStationary_iff_ineq] at h1 h2
      refine ⟨fun ht hf => ?_, fun ht hf => ?_⟩
      · exact lt_of_lt_of_le ((h1 j).2 ht) ((h2 j).1 hf)
      · exact lt_of_lt_of_le ((h2 j).2 ht) ((h1 j).1 hf)
    · intro hcond
      refine ⟨fun j =>
        match ν₁ j, ν₂ j with
        | false, false => min (critCurrent net ν₁ j) (critCurrent net ν₂ j)
        | true, true => max (critCurrent net ν₁ j) (critCurrent net ν₂ j) + 1
        | true, false => critCurrent net ν₂ j
        | false, true => critCurrent net ν₁ j, ?_, ?_⟩
      · rw [isStationary_iff_ineq]
        intro j
        have hj := hcond j
        cases h1 : ν₁ j <;> cases h2 : ν₂ j
        · simp
        · simp
        · simp only [Bool.true_eq_false, false_imp_iff, true_imp_iff, true_and]
          exact hj.1 h1 h2
        · simp only [Bool.true_eq_false, false_imp_iff, true_imp_iff, true_and]
          linarith [le_max_left (critCurrent net ν₁ j) (critCurrent net ν₂ j)]
      · rw [isStationary_iff_ineq]
        intro j
        have hj := hcond j
        cases h1 : ν₁ j <;> cases h2 : ν₂ j
        · simp
        · simp only [Bool.true_eq_false, false_imp_iff, true_imp_iff, true_and]
          exact hj.2 h2 h1
        · simp
        · simp only [Bool.true_eq_false, false_imp_iff, true_imp_iff, true_and]
          linarith [le_max_right (critCurrent net ν₁ j) (critCurrent net ν₂ j)]
  · intro N net A I₁ hI₁ I₂ hI₂ a b ha hb hab ν hν
    exact hconvex_single net ν (hI₁ ν hν) (hI₂ ν hν) ha hb hab

/-! ### Theorem Suite 3: Periodic Orbits, Goles-Chacc Symmetric Bound & Verbatim Erratum 2 -/

/-- **Suite 3 (`Eq. 7`; `SubSec. 2.2.2`, `2.4.2`, `4.2`, `[GolesChacc1985]`)**:
    Proves:
    (1) Exact Eq. (7) inversion equivalence for closed trajectories of length `T >= 1` and exact
        extended-real shared-stimulus interval `(Phi_I, Psi_I]` with monotonic shrinkage under
        added orbit constraints (formalizing `SubSec. 4.2` lines 1427-1434);
    (2) Universal period bound `T <= 2^N` for primitive oscillations and deterministic
        equivalence `Function.Injective orbit <-> forall t != 0, orbit t != orbit 0`;
    (3) **Goles-Chacc (1985) Symmetric Network Period-<=2 Theorem (`line 1304`)**: for ANY
        symmetric weight matrix (`J_{ij} = J_{ji}`, `M_i > 0`), the Lyapunov energy
        `golesEnergy` decreases monotonically along trajectories, every closed trajectory satisfies
        `orbit (t + 2 mod T) = orbit t`, and every primitive oscillation MUST have period `T = 2`;
    (4) **Verbatim Erratum 2**: omitting pairwise distinctness in Eq. (7) & `SubSec. 2.4.2`
        admits both repeated stationary states (`constOrbit T nu` for any `T >= 2`) and doubled
        sub-period cycles (`doubledPeriod2Orbit a b` for `T = 4`) as false period-`T` solutions. -/
theorem solution_oscillatory_orbits_and_erratum2 :
    (∀ {N T : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (hT : 0 < T) (orbit : Fin T → State N),
      ((∀ t : Fin T, transitionProb paperSgn net I (orbit (cyclicNext hT t)) (orbit t) = 1) ↔
        isClosedTrajectory net I hT orbit) ∧
      (isClosedTrajectory net I hT orbit ↔
        ∀ (t : Fin T) (j : Fin N),
          (orbit (cyclicNext hT t) j = false → I j ≤ critCurrent net (orbit t) j) ∧
          (orbit (cyclicNext hT t) j = true → critCurrent net (orbit t) j < I j))) ∧
    (∀ {N T : ℕ} (net : SpinGlassNet N) (hT : 0 < T) (orbit : Fin T → State N)
      (Γ : Finset (Fin N)) (I_val : ℝ),
      (oscGroupFeasibleOn net hT orbit Γ Finset.univ I_val ↔
        oscPhiEReal net hT orbit Γ < (I_val : EReal) ∧
        (I_val : EReal) ≤ oscPsiEReal net hT orbit Γ) ∧
      (∀ S₁ S₂ : Finset (Fin T), S₁ ⊆ S₂ →
        oscGroupFeasibleOn net hT orbit Γ S₂ I_val →
        oscGroupFeasibleOn net hT orbit Γ S₁ I_val)) ∧
    (∀ {N T : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (hT : 2 ≤ T) (orbit : Fin T → State N),
      (isPrimitiveOscillation net I hT orbit → T ≤ 2 ^ N) ∧
      (isClosedTrajectory net I (by omega) orbit →
        (Function.Injective orbit ↔
          ∀ t : Fin T, t.val ≠ 0 → orbit t ≠ orbit ⟨0, by omega⟩))) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ),
      (∀ i j, net.J i j = net.J j i) →
      (∀ x y : State N,
        golesEnergy net I (nextState net I x) x ≤ golesEnergy net I x y) ∧
      (∀ {T : ℕ} (hT : 0 < T) (orbit : Fin T → State N),
        isClosedTrajectory net I hT orbit →
        ∀ t : Fin T, orbit (cyclicNext2 hT t) = orbit t) ∧
      (∀ {T : ℕ} (hT : 2 ≤ T) (orbit : Fin T → State N),
        isPrimitiveOscillation net I hT orbit → T = 2)) ∧
    (∀ {N T : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (hT : 2 ≤ T) (ν : State N),
      isStationary net I ν →
      isClosedTrajectory net I (by omega) (constOrbit T ν) ∧
      (∀ t : Fin T,
        transitionProb paperSgn net I (constOrbit T ν (cyclicNext (by omega) t))
          (constOrbit T ν t) = 1) ∧
      ¬ Function.Injective (constOrbit T ν)) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (a b : State N),
      nextState net I a = b → nextState net I b = a → a ≠ b →
      isClosedTrajectory net I (by omega : 0 < 4) (doubledPeriod2Orbit a b) ∧
      ¬ Function.Injective (doubledPeriod2Orbit a b)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N T net I hT orbit
    constructor
    · constructor
      · intro h t
        have ht := h t
        rw [transitionProb_paperSgn_eq] at ht
        split_ifs at ht with heq
        · exact heq.symm
        · norm_num at ht
      · intro h t
        rw [transitionProb_paperSgn_eq, if_pos (h t).symm]
    · unfold isClosedTrajectory
      constructor
      · intro h t j
        exact (nextState_coord_iff net I (orbit t) j (orbit (cyclicNext hT t) j)).mp
          (congrFun (h t) j)
      · intro h t
        funext j
        exact (nextState_coord_iff net I (orbit t) j (orbit (cyclicNext hT t) j)).mpr (h t j)
  · intro N T net hT orbit Γ I_val
    refine ⟨?_, fun S₁ S₂ hsub h2 t ht => h2 t (hsub ht)⟩
    unfold oscGroupFeasibleOn oscPhiEReal oscPsiEReal
    rw [Finset.sup_lt_iff (EReal.bot_lt_coe I_val), Finset.le_inf_iff]
    constructor
    · intro h
      refine ⟨fun t _ => ?_, fun t _ => ?_⟩
      · rw [Finset.sup_lt_iff (EReal.bot_lt_coe I_val)]
        intro j hj
        rw [Finset.mem_filter] at hj
        exact EReal.coe_lt_coe_iff.mpr ((h t (Finset.mem_univ t)).1 j hj.1 hj.2)
      · rw [Finset.le_inf_iff]
        intro j hj
        rw [Finset.mem_filter] at hj
        exact EReal.coe_le_coe_iff.mpr ((h t (Finset.mem_univ t)).2 j hj.1 hj.2)
    · rintro ⟨hphi, hpsi⟩ t _
      have hpt := (Finset.sup_lt_iff (EReal.bot_lt_coe I_val)).mp (hphi t (Finset.mem_univ t))
      have hst := Finset.le_inf_iff.mp (hpsi t (Finset.mem_univ t))
      refine ⟨fun j hj htrue => ?_, fun j hj hfalse => ?_⟩
      · exact EReal.coe_lt_coe_iff.mp (hpt j (Finset.mem_filter.mpr ⟨hj, htrue⟩))
      · exact EReal.coe_le_coe_iff.mp (hst j (Finset.mem_filter.mpr ⟨hj, hfalse⟩))
  · intro N T net I hT orbit
    constructor
    · rintro ⟨_, hinj⟩
      have hcard := Fintype.card_le_of_injective orbit hinj
      simpa [State] using hcard
    · intro hclosed
      constructor
      · intro hinj t ht0 heq
        have hfin : t = ⟨0, by omega⟩ := hinj heq
        exact ht0 (congrArg Fin.val hfin)
      · intro hno0 t₁ t₂ heq
        have hlt_absurd : ∀ a b : Fin T, a.val < b.val → orbit a = orbit b → False := by
          intro a b hlt hab
          set m := T - b.val
          have hstep1 := closedTrajectory_iterate net I (by omega) orbit hclosed a m
          have hstep2 := closedTrajectory_iterate net I (by omega) orbit hclosed b m
          rw [hab] at hstep1
          have heq_orb : orbit ((cyclicNext (by omega : 0 < T))^[m] a) =
              orbit ((cyclicNext (by omega : 0 < T))^[m] b) := by
            rw [← hstep1, hstep2]
          have hv2 : ((cyclicNext (by omega : 0 < T))^[m] b).val = 0 := by
            rw [cyclicNext_iterate]
            have : b.val + m = T := by omega
            rw [this, Nat.mod_self]
          have hv1 : ((cyclicNext (by omega : 0 < T))^[m] a).val = a.val + T - b.val := by
            rw [cyclicNext_iterate]
            have hltT : a.val + m < T := by omega
            rw [Nat.mod_eq_of_lt hltT]
            omega
          have hb_zero : (cyclicNext (by omega : 0 < T))^[m] b = ⟨0, by omega⟩ := Fin.ext hv2
          rw [hb_zero] at heq_orb
          exact hno0 ((cyclicNext (by omega : 0 < T))^[m] a) (by omega) heq_orb
        by_contra hne
        have hval_ne : t₁.val ≠ t₂.val := fun h => hne (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hval_ne with hlt | hgt
        · exact hlt_absurd t₁ t₂ hlt heq
        · exact hlt_absurd t₂ t₁ hgt heq.symm
  · intro N net I hSym
    have hmono : ∀ x y : State N,
        golesEnergy net I (nextState net I x) x ≤ golesEnergy net I x y := by
      intro x y
      have hdiff := golesEnergy_diff_symm net I hSym x y (nextState net I x)
      have hsum_nn :
          0 ≤ ∑ i : Fin N, net.M i * (bitVal (nextState net I x i) - bitVal (y i)) *
            (membranePotential net I x i - net.theta i) :=
        Finset.sum_nonneg fun i _ => goles_step_term_nonneg net I x y i
      linarith
    have hper2 : ∀ {T : ℕ} (hT : 0 < T) (orbit : Fin T → State N),
        isClosedTrajectory net I hT orbit →
        ∀ t : Fin T, orbit (cyclicNext2 hT t) = orbit t := by
      intro T hT orbit hclosed
      have hbij1 := cyclicNext_bijective hT
      have hbij2 : Function.Bijective (cyclicNext2 hT) := hbij1.comp hbij1
      -- Sum of energy differences around the full cycle is 0
      have hsum_zero :
          ∑ t : Fin T,
            (golesEnergy net I (orbit (cyclicNext2 hT t)) (orbit (cyclicNext hT t)) -
              golesEnergy net I (orbit (cyclicNext hT t)) (orbit t)) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hshift :
            ∑ t : Fin T, golesEnergy net I (orbit (cyclicNext2 hT t)) (orbit (cyclicNext hT t)) =
              ∑ t : Fin T, golesEnergy net I (orbit (cyclicNext hT t)) (orbit t) :=
          Fintype.sum_bijective (cyclicNext hT) hbij1 _ _ (fun _ => rfl)
        rw [hshift, sub_self]
      -- Each term equals -sum_i term(t, i) <= 0
      have hsum_terms :
          ∑ t : Fin T, ∑ i : Fin N,
            net.M i * (bitVal (orbit (cyclicNext2 hT t) i) - bitVal (orbit t i)) *
              (membranePotential net I (orbit (cyclicNext hT t)) i - net.theta i) = 0 := by
        have hrew : ∀ t : Fin T,
            golesEnergy net I (orbit (cyclicNext2 hT t)) (orbit (cyclicNext hT t)) -
              golesEnergy net I (orbit (cyclicNext hT t)) (orbit t) =
            -∑ i : Fin N,
              net.M i * (bitVal (orbit (cyclicNext2 hT t) i) - bitVal (orbit t i)) *
                (membranePotential net I (orbit (cyclicNext hT t)) i - net.theta i) := by
          intro t
          exact golesEnergy_diff_symm net I hSym
            (orbit (cyclicNext hT t)) (orbit t) (orbit (cyclicNext2 hT t))
        simp_rw [hrew, Finset.sum_neg_distrib] at hsum_zero
        linarith
      -- No (t, i) can flip from false to true across 2 steps
      have hno_up : ∀ (t : Fin T) (i : Fin N),
          ¬ (orbit (cyclicNext2 hT t) i = true ∧ orbit t i = false) := by
        intro t0 i0 ⟨htrue, hfalse⟩
        have hpos_i0 :
            0 < net.M i0 * (bitVal (orbit (cyclicNext2 hT t0) i0) - bitVal (orbit t0 i0)) *
              (membranePotential net I (orbit (cyclicNext hT t0)) i0 - net.theta i0) := by
          have hnxt : orbit (cyclicNext2 hT t0) = nextState net I (orbit (cyclicNext hT t0)) :=
            (hclosed (cyclicNext hT t0)).symm
          rw [hnxt] at htrue ⊢
          exact goles_step_term_pos_of_flip_up net I (orbit (cyclicNext hT t0)) (orbit t0) i0
            htrue hfalse
        have hinner_nn : ∀ t : Fin T, ∀ i : Fin N,
            0 ≤ net.M i * (bitVal (orbit (cyclicNext2 hT t) i) - bitVal (orbit t i)) *
              (membranePotential net I (orbit (cyclicNext hT t)) i - net.theta i) := by
          intro t i
          have hnxt : orbit (cyclicNext2 hT t) = nextState net I (orbit (cyclicNext hT t)) :=
            (hclosed (cyclicNext hT t)).symm
          rw [hnxt]
          exact goles_step_term_nonneg net I (orbit (cyclicNext hT t)) (orbit t) i
        have hpos_t0 :
            0 < ∑ i : Fin N,
              net.M i * (bitVal (orbit (cyclicNext2 hT t0) i) - bitVal (orbit t0 i)) *
                (membranePotential net I (orbit (cyclicNext hT t0)) i - net.theta i) :=
          Finset.sum_pos' (fun i _ => hinner_nn t0 i) ⟨i0, Finset.mem_univ i0, hpos_i0⟩
        have hpos_all :
            0 < ∑ t : Fin T, ∑ i : Fin N,
              net.M i * (bitVal (orbit (cyclicNext2 hT t) i) - bitVal (orbit t i)) *
                (membranePotential net I (orbit (cyclicNext hT t)) i - net.theta i) :=
          Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun i _ => hinner_nn t i)
            ⟨t0, Finset.mem_univ t0, hpos_t0⟩
        linarith
      -- Therefore bitVal(orbit (t+2) i) <= bitVal(orbit t i) for all t, i, and sums are equal
      intro t
      funext i
      have hle_all : ∀ s : Fin T, bitVal (orbit (cyclicNext2 hT s) i) ≤ bitVal (orbit s i) := by
        intro s
        cases h1 : orbit (cyclicNext2 hT s) i <;> cases h2 : orbit s i
        · simp [bitVal]
        · simp [bitVal]
        · exact (hno_up s i ⟨h1, h2⟩).elim
        · simp [bitVal]
      have hsum_eq :
          ∑ s : Fin T, bitVal (orbit (cyclicNext2 hT s) i) =
            ∑ s : Fin T, bitVal (orbit s i) :=
        Fintype.sum_bijective (cyclicNext2 hT) hbij2 _ _ (fun _ => rfl)
      have hdiff_sum :
          ∑ s : Fin T, (bitVal (orbit s i) - bitVal (orbit (cyclicNext2 hT s) i)) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
      have heq_bit : bitVal (orbit t i) - bitVal (orbit (cyclicNext2 hT t) i) = 0 := by
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sub_nonneg.mpr (hle_all s))).mp
          hdiff_sum t (Finset.mem_univ t)
      cases h1 : orbit (cyclicNext2 hT t) i <;> cases h2 : orbit t i
      · rfl
      · simp [h1, h2, bitVal] at heq_bit
      · simp [h1, h2, bitVal] at heq_bit
      · rfl
    refine ⟨hmono, hper2, ?_⟩
    intro T hT orbit ⟨hclosed, hinj⟩
    have h0 := hper2 (by omega) orbit hclosed ⟨0, by omega⟩
    have hfin : cyclicNext2 (by omega : 0 < T) ⟨0, by omega⟩ = ⟨0, by omega⟩ := hinj h0
    have hval : ((0 + 1) % T + 1) % T = 0 := congrArg Fin.val hfin
    by_cases hT2 : T = 2
    · exact hT2
    · have hgt2 : 2 < T := by omega
      have h1 : (0 + 1) % T = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, Nat.mod_eq_of_lt hgt2] at hval
      omega
  · intro N T net I hT ν hstat
    refine ⟨?_, ?_, ?_⟩
    · intro t
      exact hstat
    · intro t
      rw [transitionProb_paperSgn_eq]
      change (if ν = nextState net I ν then 1 else 0) = 1
      rw [if_pos hstat.symm]
    · intro hinj
      have h01 : (⟨0, by omega⟩ : Fin T) = ⟨1, by omega⟩ := hinj rfl
      have : (0 : ℕ) = 1 := congrArg Fin.val h01
      omega
  · intro N net I a b hab hba hne
    refine ⟨?_, ?_⟩
    · intro t
      fin_cases t <;> simp [doubledPeriod2Orbit, cyclicNext, hab, hba]
    · intro hinj
      have h02 : (0 : Fin 4) = 2 := hinj (by simp [doubledPeriod2Orbit])
      have : (0 : ℕ) = 2 := congrArg Fin.val h02
      omega

/-! ### Theorem Suite 4: Oscillation Combinatorics & Verbatim Erratum 1 (Appendix A) -/

/-- **Suite 4 (`Appx. A`, `Sec. 1`, `SubSec. 2.3.2`, `SubSec. 4.2`)**:
    Proves:
    (1) Exact small-network oscillation counts `n_O(2) = 1`, `n_O(4) = 20`, `n_O(8) = 16064`,
        `n_O(16) = 3809950976992`;
    (2) Exact Appendix A generating-function algebraic identity
        `sum_{k=2}^M C(M, k) x^{k-1} = ((1 + x)^M - M x - 1) / x` (line 1539);
    (3) Exact index-reversal formula `oscRatio M = sum_{j=0}^{M-2} (M / (M - j)) * (1 / j!)`;
    (4) Elementary refutation bound `2 * (M - 1)! < oscCount M` for all `M >= 3`;
    (5) Sharp non-asymptotic two-sided sandwich for ALL `M >= 4` (i.e., ALL `N >= 2`!):
        `exp(1) < oscRatio M <= exp(1) + 1 / (M - 1) + exp(1) / (M - 2)`;
    (6) **Verbatim Erratum 1 (Appendix A)**: exact limit
        `Filter.Tendsto oscRatio Filter.atTop (nhds (Real.exp 1))`, proving
        `n_O(M) ~ e * (M - 1)!` and formally refuting Appendix A's headline claim
        `n_O(M) ~ (M - 1)!` (`not Tendsto oscRatio atTop (nhds 1)`). -/
theorem solution_oscillation_combinatorics_and_erratum1 :
    (oscCount 2 = 1 ∧ oscCount 4 = 20 ∧ oscCount 8 = 16064 ∧
      oscCount 16 = 3809950976992) ∧
    (∀ (calN : ℕ) (x : ℝ), x ≠ 0 →
      ∑ k ∈ Finset.Icc 2 calN, (Nat.choose calN k : ℝ) * x ^ (k - 1) =
        ((1 + x) ^ calN - (calN : ℝ) * x - 1) / x) ∧
    (∀ calN : ℕ, 2 ≤ calN →
      oscRatio calN =
        ∑ j ∈ Finset.range (calN - 1),
          ((calN : ℝ) / ((calN - j : ℕ) : ℝ)) * (1 / ((Nat.factorial j : ℕ) : ℝ))) ∧
    (∀ calN : ℕ, 3 ≤ calN → 2 * Nat.factorial (calN - 1) < oscCount calN) ∧
    (∀ calN : ℕ, 4 ≤ calN →
      Real.exp 1 < oscRatio calN ∧
      oscRatio calN ≤
        Real.exp 1 + 1 / ((calN : ℝ) - 1) + Real.exp 1 / ((calN : ℝ) - 2)) ∧
    Filter.Tendsto oscRatio Filter.atTop (nhds (Real.exp 1)) ∧
    ¬ Filter.Tendsto oscRatio Filter.atTop (nhds (1 : ℝ)) := by
  have hsandwich : ∀ calN : ℕ, 4 ≤ calN →
      Real.exp 1 < oscRatio calN ∧
      oscRatio calN ≤
        Real.exp 1 + 1 / ((calN : ℝ) - 1) + Real.exp 1 / ((calN : ℝ) - 2) := by
    intro calN hN
    rw [oscRatio_index_reversal calN (by omega)]
    -- Decompose each term as 1/j! + j/((calN - j) * j!)
    have hsplit_term : ∀ j ∈ Finset.range (calN - 1),
        ((calN : ℝ) / ((calN - j : ℕ) : ℝ)) * (1 / ((Nat.factorial j : ℕ) : ℝ)) =
          1 / ((Nat.factorial j : ℕ) : ℝ) +
          (j : ℝ) / (((calN - j : ℕ) : ℝ) * ((Nat.factorial j : ℕ) : ℝ)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hNj_pos : (0 : ℝ) < ((calN - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfj_pos : (0 : ℝ) < (Nat.factorial j : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
      have hcast : ((calN - j : ℕ) : ℝ) = (calN : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      rw [hcast] at hNj_pos ⊢
      field_simp [ne_of_gt hNj_pos, ne_of_gt hfj_pos]
      ring
    rw [Finset.sum_congr rfl hsplit_term, Finset.sum_add_distrib]
    set S_main := ∑ j ∈ Finset.range (calN - 1), (1 : ℝ) / (Nat.factorial j : ℝ)
    set S_rem := ∑ j ∈ Finset.range (calN - 1),
      (j : ℝ) / (((calN - j : ℕ) : ℝ) * (Nat.factorial j : ℝ))
    constructor
    · -- Lower bound: Real.exp 1 < S_main + S_rem
      have hbound := Real.exp_bound (x := (1 : ℝ)) (n := calN - 1) (by norm_num) (by omega)
      have hsum_eq : (∑ m ∈ Finset.range (calN - 1), (1 : ℝ) ^ m / (Nat.factorial m : ℝ)) = S_main := by
        refine Finset.sum_congr rfl fun m _ => by simp
      rw [hsum_eq] at hbound
      have hexp_le : Real.exp 1 - S_main ≤
          ((calN - 1 : ℕ) + 1 : ℝ) / (((Nat.factorial (calN - 1) : ℕ) : ℝ) * ((calN - 1 : ℕ) : ℝ)) := by
        have h1 := (abs_le.mp hbound).2
        simpa using h1
      have h1_mem : (1 : ℕ) ∈ Finset.range (calN - 1) := Finset.mem_range.mpr (by omega)
      have hrem_ge : (1 : ℝ) / (((calN - 1 : ℕ) : ℝ)) ≤ S_rem := by
        have hsingle :
            ((1 : ℕ) : ℝ) / (((calN - 1 : ℕ) : ℝ) * (Nat.factorial 1 : ℝ)) ≤ S_rem :=
          Finset.single_le_sum
            (f := fun j : ℕ => (j : ℝ) / (((calN - j : ℕ) : ℝ) * (Nat.factorial j : ℝ)))
            (fun j _ => by positivity) h1_mem
        simpa using hsingle
      have hfact_gt : (calN : ℝ) < (Nat.factorial (calN - 1) : ℝ) := by
        exact_mod_cast fact_gt_self_of_ge_four calN hN
      have hNm1_pos : (0 : ℝ) < ((calN - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnum_eq : ((calN - 1 : ℕ) + 1 : ℝ) = (calN : ℝ) := by
        exact_mod_cast (show (calN - 1) + 1 = calN by omega)
      rw [hnum_eq] at hexp_le
      have hstrict :
          (calN : ℝ) / (((Nat.factorial (calN - 1) : ℕ) : ℝ) * ((calN - 1 : ℕ) : ℝ)) <
            (1 : ℝ) / ((calN - 1 : ℕ) : ℝ) := by
        have hf_pos : (0 : ℝ) < (Nat.factorial (calN - 1) : ℝ) :=
          Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_lt_div_iff₀ (mul_pos hf_pos hNm1_pos) hNm1_pos]
        nlinarith
      linarith
    · -- Upper bound: S_main + S_rem <= Real.exp 1 + 1/(calN - 1) + Real.exp 1 / (calN - 2)
      have hmain_le : S_main ≤ Real.exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) (calN - 1)
        simpa [S_main] using h
      have hrange_split :
          S_rem =
            (1 : ℝ) / ((calN : ℝ) - 1) +
            ∑ j ∈ Finset.Ico 2 (calN - 1),
              (j : ℝ) / (((calN - j : ℕ) : ℝ) * (Nat.factorial j : ℝ)) := by
        unfold S_rem
        have hdecomp : Finset.range (calN - 1) =
            insert 0 (insert 1 (Finset.Ico 2 (calN - 1))) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hdecomp]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hc : ((calN - 1 : ℕ) : ℝ) = (calN : ℝ) - 1 := by
          simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ calN by omega)
        simp [hc]
      have htail_le :
          ∑ j ∈ Finset.Ico 2 (calN - 1),
              (j : ℝ) / (((calN - j : ℕ) : ℝ) * (Nat.factorial j : ℝ)) ≤
            Real.exp 1 / ((calN : ℝ) - 2) := by
        have hterm_le : ∀ j ∈ Finset.Ico 2 (calN - 1),
            (j : ℝ) / (((calN - j : ℕ) : ℝ) * (Nat.factorial j : ℝ)) ≤
              (1 / ((calN : ℝ) - 2)) * (1 / (Nat.factorial (j - 2) : ℝ)) := by
          intro j hj
          rw [Finset.mem_Ico] at hj
          have hj_eq : j = (j - 1) + 1 := by omega
          have hjm1_eq : j - 1 = (j - 2) + 1 := by omega
          have hfj : Nat.factorial j = j * ((j - 1) * Nat.factorial (j - 2)) := by
            calc
              Nat.factorial j = j * Nat.factorial (j - 1) := by
                conv_lhs => rw [hj_eq, Nat.factorial_succ]
                rw [← hj_eq]
              _ = j * ((j - 1) * Nat.factorial (j - 2)) := by
                congr 1
                conv_lhs => rw [hjm1_eq, Nat.factorial_succ]
                rw [← hjm1_eq]
          have hfj_r : (Nat.factorial j : ℝ) =
              (j : ℝ) * (((j - 1 : ℕ) : ℝ) * (Nat.factorial (j - 2) : ℝ)) := by
            exact_mod_cast hfj
          have hquad_nat : calN - 2 ≤ (j - 1) * (calN - j) := by
            have h1z : (((j - 1) * (calN - j) : ℕ) : ℤ) =
                (((calN - 2) + (j - 2) * (calN - 1 - j) : ℕ) : ℤ) := by
              have h1j : 1 ≤ j := by omega
              have h2j : 2 ≤ j := by omega
              have hjN : j ≤ calN := by omega
              have h2N : 2 ≤ calN := by omega
              have hjN1 : j ≤ calN - 1 := by omega
              have h1N : 1 ≤ calN := by omega
              simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h1j, Nat.cast_sub h2j,
                Nat.cast_sub hjN, Nat.cast_sub h2N, Nat.cast_sub hjN1, Nat.cast_sub h1N,
                Nat.cast_one, Nat.cast_ofNat]
              ring
            have h1 : (j - 1) * (calN - j) = (calN - 2) + (j - 2) * (calN - 1 - j) := by
              exact_mod_cast h1z
            omega
          have hquad_r : (calN : ℝ) - 2 ≤ ((j - 1 : ℕ) : ℝ) * ((calN - j : ℕ) : ℝ) := by
            have hq : ((calN - 2 : ℕ) : ℝ) ≤ ((j - 1 : ℕ) : ℝ) * ((calN - j : ℕ) : ℝ) := by
              exact_mod_cast hquad_nat
            have hc2 : ((calN - 2 : ℕ) : ℝ) = (calN : ℝ) - 2 := Nat.cast_sub (by omega)
            rwa [hc2] at hq
          rw [hfj_r]
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hNj_pos : (0 : ℝ) < ((calN - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hfj2_pos : (0 : ℝ) < (Nat.factorial (j - 2) : ℝ) :=
            Nat.cast_pos.mpr (Nat.factorial_pos _)
          have hN2_pos : (0 : ℝ) < (calN : ℝ) - 2 := by
            have : (4 : ℝ) ≤ (calN : ℝ) := by exact_mod_cast hN
            linarith
          have hlhs_simp :
              (j : ℝ) / (((calN - j : ℕ) : ℝ) * ((j : ℝ) * (((j - 1 : ℕ) : ℝ) * (Nat.factorial (j - 2) : ℝ)))) =
                1 / ((((j - 1 : ℕ) : ℝ) * ((calN - j : ℕ) : ℝ)) * (Nat.factorial (j - 2) : ℝ)) := by
            field_simp [ne_of_gt hj_pos, ne_of_gt hNj_pos, ne_of_gt hjm1_pos, ne_of_gt hfj2_pos]
          rw [hlhs_simp, one_div_mul_one_div]
          exact one_div_le_one_div_of_le (mul_pos hN2_pos hfj2_pos)
            (mul_le_mul_of_nonneg_right hquad_r (le_of_lt hfj2_pos))
        calc
          ∑ j ∈ Finset.Ico 2 (calN - 1),
              (j : ℝ) / (((calN - j : ℕ) : ℝ) * (Nat.factorial j : ℝ))
              ≤ ∑ j ∈ Finset.Ico 2 (calN - 1),
                  (1 / ((calN : ℝ) - 2)) * (1 / (Nat.factorial (j - 2) : ℝ)) :=
            Finset.sum_le_sum hterm_le
          _ = (1 / ((calN : ℝ) - 2)) *
                ∑ j ∈ Finset.Ico 2 (calN - 1), (1 / (Nat.factorial (j - 2) : ℝ)) := by
            rw [← Finset.mul_sum]
          _ = (1 / ((calN : ℝ) - 2)) *
                ∑ m ∈ Finset.range (calN - 3), (1 : ℝ) ^ m / (Nat.factorial m : ℝ) := by
            congr 1
            refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
            · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
            · intro j₁ hj₁ j₂ hj₂ h; rw [Finset.mem_Ico] at hj₁ hj₂; omega
            · intro m hm; rw [Finset.mem_range] at hm
              exact ⟨m + 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j _; simp
          _ ≤ (1 / ((calN : ℝ) - 2)) * Real.exp 1 := by
            have hN2_pos : (0 : ℝ) < (calN : ℝ) - 2 := by
              have : (4 : ℝ) ≤ (calN : ℝ) := by exact_mod_cast hN
              linarith
            exact mul_le_mul_of_nonneg_left
              (Real.sum_le_exp_of_nonneg (by norm_num) (calN - 3)) (by positivity)
          _ = Real.exp 1 / ((calN : ℝ) - 2) := by ring
      linarith
  have htendsto : Filter.Tendsto oscRatio Filter.atTop (nhds (Real.exp 1)) := by
    have hlo : Filter.Tendsto (fun _ : ℕ => Real.exp 1) Filter.atTop (nhds (Real.exp 1)) :=
      tendsto_const_nhds
    have hhi : Filter.Tendsto
        (fun calN : ℕ => Real.exp 1 + 1 / ((calN : ℝ) - 1) + Real.exp 1 / ((calN : ℝ) - 2))
        Filter.atTop (nhds (Real.exp 1)) := by
      have h1 : Filter.Tendsto (fun calN : ℕ => (1 : ℝ) / ((calN : ℝ) - 1)) Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun calN : ℕ => (calN : ℝ) - 1) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hsub
      have h2 : Filter.Tendsto (fun calN : ℕ => Real.exp 1 / ((calN : ℝ) - 2)) Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun calN : ℕ => (calN : ℝ) - 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hsub
      simpa using (tendsto_const_nhds.add h1).add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 4] with calN hN
      exact le_of_lt (hsandwich calN hN).1
    · filter_upwards [Filter.eventually_ge_atTop 4] with calN hN
      exact (hsandwich calN hN).2
  refine ⟨?_, ?_, oscRatio_index_reversal, ?_, hsandwich, htendsto, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_⟩
    unfold oscCount
    norm_num [Finset.sum_Icc_succ_top, Nat.choose, Nat.factorial]
  · intro calN x hx
    have hbinom := add_pow x 1 calN
    rw [add_comm] at hbinom
    have hmul :
        x * ∑ k ∈ Finset.Icc 2 calN, (Nat.choose calN k : ℝ) * x ^ (k - 1) =
          (1 + x) ^ calN - (calN : ℝ) * x - 1 := by
      rw [Finset.mul_sum]
      have hrew : ∀ k ∈ Finset.Icc 2 calN,
          x * ((Nat.choose calN k : ℝ) * x ^ (k - 1)) = (Nat.choose calN k : ℝ) * x ^ k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkm : k = (k - 1) + 1 := by omega
        calc
          x * ((Nat.choose calN k : ℝ) * x ^ (k - 1)) =
              (Nat.choose calN k : ℝ) * (x ^ (k - 1) * x) := by ring
          _ = (Nat.choose calN k : ℝ) * x ^ ((k - 1) + 1) := by rw [pow_succ]
          _ = (Nat.choose calN k : ℝ) * x ^ k := by rw [← hkm]
      rw [Finset.sum_congr rfl hrew]
      cases calN with
      | zero => simp
      | succ m =>
        cases m with
        | zero => simp
        | succ r =>
          have hdecomp : Finset.range (r + 3) = insert 0 (insert 1 (Finset.Icc 2 (r + 2))) := by
            ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          have hb : (1 + x) ^ (r + 2) =
              ∑ k ∈ Finset.range (r + 3), (Nat.choose (r + 2) k : ℝ) * x ^ k := by
            simpa [mul_comm] using hbinom
          rw [hb, hdecomp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
          simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
            Nat.choose_one_right, pow_one, Nat.cast_add, Nat.cast_ofNat]
          ring
    rw [eq_div_iff hx, mul_comm]
    exact hmul
  · intro calN hN
    have hmemN : calN ∈ Finset.Icc 2 calN := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hmemNm1 : calN - 1 ∈ Finset.Icc 2 calN := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hne : calN ≠ calN - 1 := by omega
    have hsub : ({calN, calN - 1} : Finset ℕ) ⊆ Finset.Icc 2 calN := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hmemN
      · exact hmemNm1
    have hle := Finset.sum_le_sum_of_subset (f := fun k => Nat.choose calN k * Nat.factorial (k - 1))
      hsub
    rw [Finset.sum_pair hne] at hle
    have h1 : Nat.choose calN calN * Nat.factorial (calN - 1) = Nat.factorial (calN - 1) := by
      simp
    have h2 : Nat.choose calN (calN - 1) * Nat.factorial (calN - 1 - 1) =
        calN * Nat.factorial (calN - 2) := by
      have hc : Nat.choose calN (calN - 1) = calN := by
        rw [← Nat.choose_symm (show calN - 1 ≤ calN by omega)]
        have : calN - (calN - 1) = 1 := by omega
        rw [this, Nat.choose_one_right]
      have hsub2 : calN - 1 - 1 = calN - 2 := by omega
      rw [hc, hsub2]
    have hfact_lt : Nat.factorial (calN - 1) < calN * Nat.factorial (calN - 2) := by
      have hfac : Nat.factorial (calN - 1) = (calN - 1) * Nat.factorial (calN - 2) := by
        have h : calN - 1 = (calN - 2) + 1 := by omega
        conv_lhs => rw [h, Nat.factorial_succ]
        rw [← h]
      rw [hfac]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
    unfold oscCount
    omega
  · intro h1
    have heq : Real.exp 1 = 1 := tendsto_nhds_unique htendsto h1
    have hgt : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    linarith

/-! ### Theorem Suite 5: Sparse Backtracking/Pruning Algorithm & Verbatim Erratum 3 (SubSec. 2.4) -/

/-- **Suite 5 (`SubSec. 2.4.1-2.4.2`, `Fig. 1-2`, `Sec. 4`)**:
    Proves:
    (1) Exact characterization `Q_j = insert j (inNeighbors J j)` showing `j in Q_j` and
        `|Q_j| >= 1` ALWAYS (refuting line 640's "when `Q_1` is empty"), plus line 611's exact
        cardinality dichotomy `|Q_j| = M_j` if `J_{jj} != 0` else `M_j + 1`;
    (2) Exact partial-state length identity `L_j = |Union_{n <= j} Q_n|` (line 656) with
        `L_{N-1} = N` ALWAYS;
    (3) Locality soundness of the sparse check at neuron `j` (depending ONLY on `Q_j`) and exact
        combinatorial pruning / completion cardinality `2^(N - |U|)` (lines 677, 783);
    (4) Guaranteed positivity `1 <= max_j (|Q_j| - |R_j|) <= N`, proving `Z_exact = N / max_j Delta_j`
        is always finite in `[1, N]`;
    (5) **Verbatim Erratum 3a (Feedforward DAG division by zero)**: for ANY strictly lower-triangular
        DAG (`J_{jk} != 0 -> k < j`, instantiated on `chainMatrix N` for `N >= 2`), EVERY step has
        exact `|Q_j| - |R_j| = 1` (`Z_exact = N`) whereas `M_j - |R_j| = 0` for ALL `j`, so
        `max_j (M_j - |R_j|) = 0` and the paper's `Z = N / max_j (M_j - |R_j|)` divides by zero;
    (6) **Verbatim Erratum 3b (Directed Ring 2x error & negative step exponent)**: on the paper's
        own directed ring (`N >= 3`, lines 658-662), `|Q_n| = 2`, `|R_0| = 0`, `|R_n| = 1`
        (`1 <= n <= N - 2`), `|R_{N-1}| = 2`, yielding exact `Z_exact = N / 2`, whereas the
        paper's approximation produces negative `M_{N-1} - |R_{N-1}| = -1 < 0` and `Z_paper = N = 2 * Z_exact`. -/
theorem solution_sparse_pruning_algorithm_and_erratum3 :
    (∀ {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N),
      Q_set J j = insert j (inNeighbors J j) ∧
      j ∈ Q_set J j ∧
      Q_set J j ≠ ∅ ∧
      1 ≤ (Q_set J j).card ∧
      (Q_set J j).card = if J j j ≠ 0 then inDegree J j else inDegree J j + 1) ∧
    (∀ {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (j : Fin N),
      L_seq J j = (prefixUnion J (j.val + 1)).card ∧
      (prefixUnion J N = Finset.univ)) ∧
    (∀ {N : ℕ} (net : SpinGlassNet N) (I : Fin N → ℝ) (j : Fin N) (ν₁ ν₂ : State N),
      (∀ k ∈ Q_set net.J j, ν₁ k = ν₂ k) →
      (nextState net I ν₁ j = ν₁ j ↔ nextState net I ν₂ j = ν₂ j)) ∧
    (∀ {N : ℕ} (U : Finset (Fin N)) (p : {k : Fin N // k ∈ U} → Bool),
      (Finset.univ.filter (fun ν : State N => ∀ k : {k : Fin N // k ∈ U}, ν k.val = p k)).card =
        2 ^ (N - U.card)) ∧
    (∀ {N : ℕ}, 0 < N → ∀ (J : Matrix (Fin N) (Fin N) ℝ),
      1 ≤ maxDeltaExact J ∧ maxDeltaExact J ≤ N ∧
      1 ≤ zExact J ∧ zExact J ≤ (N : ℝ)) ∧
    (∀ {N : ℕ} (hN : 0 < N) (J : Matrix (Fin N) (Fin N) ℝ),
      (∀ j k : Fin N, J j k ≠ 0 → k.val < j.val) →
      (∀ j : Fin N, deltaExact J j = 1 ∧ deltaPaperApprox J j = 0) ∧
      maxDeltaExact J = 1 ∧ zExact J = (N : ℝ) ∧ maxDeltaPaper hN J = 0) ∧
    (∀ (N : ℕ) (hN : 3 ≤ N),
      (∀ n : Fin N, inDegree (ringMatrix N) n = 1 ∧ (Q_set (ringMatrix N) n).card = 2) ∧
      (R_set (ringMatrix N) ⟨0, by omega⟩).card = 0 ∧
      (∀ n : Fin N, 1 ≤ n.val → n.val ≤ N - 2 → (R_set (ringMatrix N) n).card = 1) ∧
      (R_set (ringMatrix N) ⟨N - 1, by omega⟩).card = 2 ∧
      deltaPaperApprox (ringMatrix N) ⟨N - 1, by omega⟩ = -1 ∧
      maxDeltaExact (ringMatrix N) = 2 ∧
      maxDeltaPaper (by omega) (ringMatrix N) = 1 ∧
      zExact (ringMatrix N) = (N : ℝ) / 2 ∧
      zPaper (by omega) (ringMatrix N) = 2 * zExact (ringMatrix N)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N J j
    have hQ := Q_set_eq_insert J j
    have hj : j ∈ Q_set J j := by rw [hQ]; exact Finset.mem_insert_self j _
    refine ⟨hQ, hj, Finset.nonempty_iff_ne_empty.mp ⟨j, hj⟩, Finset.card_pos.mpr ⟨j, hj⟩, ?_⟩
    rw [hQ]
    unfold inDegree
    by_cases hdiag : J j j ≠ 0
    · rw [if_pos hdiag, Finset.insert_eq_of_mem]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hdiag⟩
    · rw [if_neg hdiag, Finset.card_insert_of_notMem]
      simp [inNeighbors, hdiag]
  · intro N J j
    constructor
    · unfold L_seq
      have hfilt :
          Finset.univ.filter (fun n : Fin N => n.val ≤ j.val) =
            Finset.univ.filter (fun n : Fin N => n.val < j.val + 1) := by
        ext n; simp
      rw [hfilt]
      exact sum_deltaExact_eq_prefixUnion_card J (j.val + 1) j.isLt
    · ext k
      simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      refine ⟨k, k.isLt, ?_⟩
      rw [Q_set_eq_insert]
      exact Finset.mem_insert_self k _
  · intro N net I j ν₁ ν₂ hagree
    have hj_eq : ν₁ j = ν₂ j := hagree j (by rw [Q_set_eq_insert]; exact Finset.mem_insert_self j _)
    have hpot_eq : membranePotential net I ν₁ j = membranePotential net I ν₂ j := by
      unfold membranePotential
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hJ : net.J j k = 0
      · simp [hJ]
      · have hkQ : k ∈ Q_set net.J j := by
          rw [Q_set_eq_insert]
          exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hJ⟩)
        rw [hagree k hkQ]
    simp only [nextState, hpot_eq, hj_eq]
  · intro N U p
    set Uc := (Finset.univ \ U : Finset (Fin N))
    have hcard_Uc : Uc.card = N - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    have hbij :
        (Finset.univ.filter (fun ν : State N => ∀ k : {k : Fin N // k ∈ U}, ν k.val = p k)).card =
          (Finset.univ : Finset ({k : Fin N // k ∈ Uc} → Bool)).card := by
      refine Finset.card_bij (fun ν _ => fun k => ν k.val) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ν₁ h1 ν₂ h2 heq
        rw [Finset.mem_filter] at h1 h2
        funext k
        by_cases hkU : k ∈ U
        · rw [h1.2 ⟨k, hkU⟩, h2.2 ⟨k, hkU⟩]
        · have hkUc : k ∈ Uc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkU⟩
          exact congrFun heq ⟨k, hkUc⟩
      · intro q _
        refine ⟨fun k => if hkU : k ∈ U then p ⟨k, hkU⟩ else q ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hkU⟩⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun k => ?_⟩
          simp [k.property]
        · funext k
          have hnotU : k.val ∉ U := (Finset.mem_sdiff.mp k.property).2
          simp [hnotU]
    rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcard_Uc]
  · intro N hN J
    have h0_pos : 1 ≤ deltaExact J ⟨0, hN⟩ := by
      unfold deltaExact
      have hR0 : R_set J ⟨0, hN⟩ = ∅ := by simp [R_set, prefixUnion]
      rw [hR0, Finset.card_empty, Nat.sub_zero, Q_set_eq_insert]
      exact Finset.card_pos.mpr ⟨⟨0, hN⟩, Finset.mem_insert_self _ _⟩
    have h1 : 1 ≤ maxDeltaExact J :=
      le_trans h0_pos (Finset.le_sup (f := deltaExact J) (Finset.mem_univ (⟨0, hN⟩ : Fin N)))
    have h2 : maxDeltaExact J ≤ N := by
      unfold maxDeltaExact
      rw [Finset.sup_le_iff]
      intro j _
      have hQle : (Q_set J j).card ≤ N := by
        calc
          (Q_set J j).card ≤ (Finset.univ : Finset (Fin N)).card :=
            Finset.card_le_card (Finset.subset_univ _)
          _ = N := by simp
      unfold deltaExact
      omega
    have h1_r : (1 : ℝ) ≤ (maxDeltaExact J : ℝ) := by exact_mod_cast h1
    have h2_r : (maxDeltaExact J : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    have hpos_r : (0 : ℝ) < (maxDeltaExact J : ℝ) := by linarith
    refine ⟨h1, h2, ?_, ?_⟩
    · unfold zExact
      rw [one_le_div hpos_r]
      exact h2_r
    · unfold zExact
      exact div_le_self (Nat.cast_nonneg N) h1_r
  · intro N hN J hdag
    have hpref : ∀ m : ℕ, m ≤ N → prefixUnion J m = Finset.univ.filter (fun k : Fin N => k.val < m) := by
      intro m _
      ext k
      simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, hnm, hkn⟩
        rw [Q_set_eq_insert, Finset.mem_insert] at hkn
        rcases hkn with rfl | hmem
        · exact hnm
        · have hlt := hdag n k (Finset.mem_filter.mp hmem).2
          omega
      · intro hkm
        exact ⟨k, hkm, by rw [Q_set_eq_insert]; exact Finset.mem_insert_self k _⟩
    have hstep : ∀ j : Fin N, deltaExact J j = 1 ∧ deltaPaperApprox J j = 0 := by
      intro j
      have hdiag : J j j = 0 := by
        by_contra hne
        have := hdag j j hne
        omega
      have hQcard : (Q_set J j).card = inDegree J j + 1 := by
        rw [Q_set_eq_insert, Finset.card_insert_of_notMem]
        · rfl
        · simp [inNeighbors, hdiag]
      have hR_eq : R_set J j = inNeighbors J j := by
        ext k
        simp only [R_set, Finset.mem_inter, Q_set_eq_insert, Finset.mem_insert,
          hpref j.val (le_of_lt j.isLt), Finset.mem_filter, Finset.mem_univ, true_and, inNeighbors]
        constructor
        · rintro ⟨rfl | hne, hlt⟩
          · omega
          · exact hne
        · intro hne
          exact ⟨Or.inr hne, hdag j k hne⟩
      have hRcard : (R_set J j).card = inDegree J j := by
        rw [hR_eq]; rfl
      constructor
      · unfold deltaExact; omega
      · unfold deltaPaperApprox; rw [hRcard]; omega
    have hmaxE : maxDeltaExact J = 1 := by
      unfold maxDeltaExact
      apply le_antisymm
      · rw [Finset.sup_le_iff]; intro j _; exact le_of_eq (hstep j).1
      · have := Finset.le_sup (f := deltaExact J) (Finset.mem_univ ⟨0, hN⟩)
        rwa [(hstep ⟨0, hN⟩).1] at this
    have hmaxP : maxDeltaPaper hN J = 0 := by
      unfold maxDeltaPaper
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun j _ => le_of_eq (hstep j).2
      · have hle : deltaPaperApprox J (⟨0, hN⟩ : Fin N) ≤
            Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (deltaPaperApprox J) :=
          Finset.le_sup' (deltaPaperApprox J) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
        rwa [(hstep ⟨0, hN⟩).2] at hle
    refine ⟨hstep, hmaxE, ?_, hmaxP⟩
    unfold zExact
    rw [hmaxE]
    simp
  · intro N hN
    set J := ringMatrix N
    have hprev_fn : ∀ n : Fin N, ∃ p : Fin N, inNeighbors J n = {p} ∧
        p.val = (if n.val = 0 then N - 1 else n.val - 1) ∧ p ≠ n := by
      intro n
      set pv : ℕ := if n.val = 0 then N - 1 else n.val - 1
      have hpv_lt : pv < N := by dsimp [pv]; split_ifs <;> omega
      refine ⟨⟨pv, hpv_lt⟩, ?_, rfl, ?_⟩
      · ext k
        simp only [inNeighbors, J, ringMatrix, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff]
        have hne10 : (1 : ℝ) ≠ 0 := one_ne_zero
        simp only [ne_eq, ite_eq_right_iff, hne10, imp_false, Decidable.not_not]
        have hk := k.isLt
        have hn := n.isLt
        dsimp [pv]
        split_ifs with hn0
        · constructor
          · intro hmod
            by_cases hk1 : k.val + 1 < N
            · rw [Nat.mod_eq_of_lt hk1] at hmod; omega
            · omega
          · intro hkN
            rw [hkN]
            have : N - 1 + 1 = N := by omega
            rw [this, Nat.mod_self, hn0]
        · constructor
          · intro hmod
            by_cases hk1 : k.val + 1 < N
            · rw [Nat.mod_eq_of_lt hk1] at hmod; omega
            · have : k.val + 1 = N := by omega
              rw [this, Nat.mod_self] at hmod; omega
          · intro hkn
            have h1 : k.val + 1 = n.val := by omega
            rw [h1, Nat.mod_eq_of_lt hn]
      · intro heq
        have hval := congrArg Fin.val heq
        dsimp [pv] at hval
        split_ifs at hval <;> omega
    have hdegQ : ∀ n : Fin N, inDegree J n = 1 ∧ (Q_set J n).card = 2 := by
      intro n
      obtain ⟨p, hp_eq, _, hp_ne⟩ := hprev_fn n
      constructor
      · unfold inDegree; rw [hp_eq, Finset.card_singleton]
      · rw [Q_set_eq_insert, hp_eq, Finset.card_pair hp_ne.symm]
    have hpref_ring : ∀ m : ℕ, 1 ≤ m → m ≤ N - 1 →
        prefixUnion J m = Finset.univ.filter (fun k : Fin N => k.val < m ∨ k.val = N - 1) := by
      intro m hm1 hmN
      ext k
      simp only [prefixUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, hnm, hkn⟩
        obtain ⟨p, hp_eq, hp_val, _⟩ := hprev_fn n
        rw [Q_set_eq_insert, hp_eq, Finset.mem_insert, Finset.mem_singleton] at hkn
        rcases hkn with rfl | rfl
        · exact Or.inl hnm
        · rw [hp_val]
          split_ifs <;> omega
      · rintro (hkm | hkN)
        · exact ⟨k, hkm, by rw [Q_set_eq_insert]; exact Finset.mem_insert_self k _⟩
        · refine ⟨⟨0, by omega⟩, hm1, ?_⟩
          obtain ⟨p, hp_eq, hp_val, _⟩ := hprev_fn ⟨0, by omega⟩
          rw [Q_set_eq_insert, hp_eq, Finset.mem_insert, Finset.mem_singleton]
          refine Or.inr (Fin.ext ?_)
          simp only [↓reduceIte] at hp_val
          omega
    have hR0 : (R_set J ⟨0, by omega⟩).card = 0 := by
      have : R_set J ⟨0, by omega⟩ = ∅ := by simp [R_set, prefixUnion]
      rw [this, Finset.card_empty]
    have hRmid : ∀ n : Fin N, 1 ≤ n.val → n.val ≤ N - 2 → (R_set J n).card = 1 := by
      intro n hn1 hn2
      obtain ⟨p, hp_eq, hp_val, hp_ne⟩ := hprev_fn n
      have hReq : R_set J n = {p} := by
        ext k
        simp only [R_set, Finset.mem_inter, Q_set_eq_insert, hp_eq, Finset.mem_insert,
          Finset.mem_singleton, hpref_ring n.val hn1 (by omega), Finset.mem_filter, Finset.mem_univ,
          true_and]
        have hpv : p.val = n.val - 1 := by
          rw [hp_val]; split_ifs <;> omega
        constructor
        · rintro ⟨rfl | rfl, hlt | heq⟩
          · omega
          · omega
          · rfl
          · rfl
        · rintro rfl
          exact ⟨Or.inr rfl, Or.inl (by omega)⟩
      rw [hReq, Finset.card_singleton]
    have hRlast : (R_set J ⟨N - 1, by omega⟩).card = 2 := by
      obtain ⟨p, hp_eq, hp_val, hp_ne⟩ := hprev_fn ⟨N - 1, by omega⟩
      have hReq : R_set J ⟨N - 1, by omega⟩ = Q_set J ⟨N - 1, by omega⟩ := by
        rw [R_set, Finset.inter_eq_left]
        intro k hk
        rw [hpref_ring (N - 1) (by omega) le_rfl, Finset.mem_filter]
        refine ⟨Finset.mem_univ k, ?_⟩
        rw [Q_set_eq_insert, hp_eq, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact Or.inr rfl
        · rw [hp_val]; split_ifs <;> omega
      rw [hReq, (hdegQ ⟨N - 1, by omega⟩).2]
    have hdp_last : deltaPaperApprox J ⟨N - 1, by omega⟩ = -1 := by
      unfold deltaPaperApprox
      rw [(hdegQ ⟨N - 1, by omega⟩).1, hRlast]
      norm_num
    have hNpos : 0 < N := by omega
    have hmaxE : maxDeltaExact J = 2 := by
      unfold maxDeltaExact
      apply le_antisymm
      · rw [Finset.sup_le_iff]
        intro n _
        unfold deltaExact
        rw [(hdegQ n).2]
        omega
      · have h0 : deltaExact J (⟨0, hNpos⟩ : Fin N) = 2 := by
          unfold deltaExact; rw [(hdegQ ⟨0, hNpos⟩).2, hR0]
        rw [← h0]
        exact Finset.le_sup (f := deltaExact J) (Finset.mem_univ (⟨0, hNpos⟩ : Fin N))
    have hmaxP : maxDeltaPaper hNpos J = 1 := by
      unfold maxDeltaPaper
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun n _ => by
          unfold deltaPaperApprox
          rw [(hdegQ n).1]
          omega
      · have h0 : deltaPaperApprox J (⟨0, hNpos⟩ : Fin N) = 1 := by
          unfold deltaPaperApprox; rw [(hdegQ ⟨0, hNpos⟩).1, hR0]; norm_num
        have hle : deltaPaperApprox J (⟨0, hNpos⟩ : Fin N) ≤
            Finset.univ.sup' ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩ (deltaPaperApprox J) :=
          Finset.le_sup' (deltaPaperApprox J) (Finset.mem_univ (⟨0, hNpos⟩ : Fin N))
        rwa [h0] at hle
    refine ⟨hdegQ, hR0, hRmid, hRlast, hdp_last, hmaxE, hmaxP, ?_, ?_⟩
    · unfold zExact; rw [hmaxE]; norm_num
    · unfold zPaper zExact; rw [hmaxP, hmaxE]; norm_num; ring

/-! ### Theorem Suite 6: Homogeneous Two-Population E-I Symmetry-Breaking & Reduction (Eq. 8) -/

open Classical in
/-- **Suite 6 (`Eq. 8`; `Sec. 3`, `SubSec. 4.3` lines 1109-1115 & 1477-1489)**:
    Proves:
    (1) **Excitatory Symmetry-Protection Theorem**: in a homogeneous fully-connected two-population
        E-I network without self-connections (`0 <= J_EE`), NO stationary state can break
        excitatory intra-population symmetry (`forall i1, i2 in E, nu i1 = nu i2`);
    (2) **Exact Candidate-Set Reduction (`|S_red| = 2^(1 + N_I)`)**: for `1 <= N_E`, the subset of
        excitatory-homogeneous states has exact cardinality `2^(1 + N_I)` (lines 1485-1488);
    (3) **Spontaneous Inhibitory Symmetry-Breaking & Coexistence Multistability**: whenever
        `J_II < 0`, `1 <= N_E`, `2 <= N_I`, every excitatory-homogeneous state with
        `1 <= k_I < N_I` firing inhibitory neurons IS stationary on a non-empty rectangular region
        whose inhibitory stimulus strip has exact positive width `(-J_II) / (N_E + N_I - 1) > 0`,
        and ALL `C(N_I, k_I)` inhibitory permutations with the same `(k_E, k_I)` coexist
        simultaneously as stationary states at the same `(I_E, I_I)`. -/
theorem solution_homogeneous_ei_symmetry_breaking_and_reduction :
    (∀ (NE NI : ℕ) (hN : 2 ≤ NE + NI) (JEE JEI JIE JII thetaE thetaI IE II : ℝ),
      0 ≤ JEE →
      ∀ ν : State (NE + NI),
        isStationary (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
          (twoPopStimulus NE NI IE II) ν →
        isExcHomogeneous NE NI ν) ∧
    (∀ (NE NI : ℕ), 1 ≤ NE →
      (Finset.univ.filter (fun ν : State (NE + NI) => isExcHomogeneous NE NI ν)).card =
        2 ^ (1 + NI)) ∧
    (∀ (NE NI : ℕ) (hN : 2 ≤ NE + NI) (JEE JEI JIE JII thetaE thetaI : ℝ),
      1 ≤ NE → 2 ≤ NI → JII < 0 →
      ∀ (bE : Bool) (kI : ℕ), 1 ≤ kI → kI < NI →
        let M : ℝ := ((NE + NI - 1 : ℕ) : ℝ)
        let kE : ℝ := if bE then (NE : ℝ) else 0
        let lamI : ℝ := thetaI - (1 / M) * (JIE * kE + JII * ((kI : ℝ) - 1))
        let xiI : ℝ := thetaI - (1 / M) * (JIE * kE + JII * (kI : ℝ))
        xiI - lamI = (-JII) / M ∧
        0 < xiI - lamI ∧
        ∃ IE II : ℝ,
          lamI < II ∧ II ≤ xiI ∧
          (∀ ν : State (NE + NI),
            (∀ i : Fin (NE + NI), i.val < NE → ν i = bE) →
            inhActiveCount NE NI ν = kI →
            isStationary (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
              (twoPopStimulus NE NI IE II) ν) ∧
          (Finset.univ.filter (fun ν : State (NE + NI) =>
            (∀ i : Fin (NE + NI), i.val < NE → ν i = bE) ∧
            inhActiveCount NE NI ν = kI)).card = Nat.choose NI kI) := by
  refine ⟨?_, ?_, ?_⟩
  · intro NE NI hN JEE JEI JIE JII thetaE thetaI IE II hJEE ν hstat i₁ i₂ hi₁ hi₂
    by_contra hne
    wlog h1t : ν i₁ = true generalizing i₁ i₂
    · have h1f : ν i₁ = false := Bool.eq_false_iff.mpr h1t
      have h2t : ν i₂ = true := by cases h2 : ν i₂ <;> simp_all
      exact this i₂ i₁ hi₂ hi₁ (Ne.symm hne) h2t
    have h2f : ν i₂ = false := by cases h2 : ν i₂ <;> simp_all
    have hstat1 : nextState (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
        (twoPopStimulus NE NI IE II) ν i₁ = true := by
      rw [congrFun hstat i₁, h1t]
    have hstat2 : nextState (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
        (twoPopStimulus NE NI IE II) ν i₂ = false := by
      rw [congrFun hstat i₂, h2f]
    have hgt : thetaE < membranePotential (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
        (twoPopStimulus NE NI IE II) ν i₁ := by
      unfold nextState heaviside at hstat1
      have h := decide_eq_true_eq.mp hstat1
      have hth : (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI).theta i₁ = thetaE := by
        simp [fcTwoPopNet, hi₁]
      rw [hth] at h
      linarith
    have hle : membranePotential (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI)
        (twoPopStimulus NE NI IE II) ν i₂ ≤ thetaE := by
      unfold nextState heaviside at hstat2
      have h := not_lt.mp (decide_eq_false_iff_not.mp hstat2)
      have hth : (fcTwoPopNet NE NI hN JEE JEI JIE JII thetaE thetaI).theta i₂ = thetaE := by
        simp [fcTwoPopNet, hi₂]
      rw [hth] at h
      linarith
    rw [fcTwoPop_membranePotential, if_pos hi₁, h1t] at hgt
    rw [fcTwoPop_membranePotential, if_pos hi₂, h2f] at hle
    simp only [bitVal, ↓reduceIte, Bool.false_eq_true, sub_zero] at hgt hle
    have hMpos : (0 : ℝ) < ((NE + NI - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hgap : (1 / ((NE + NI - 1 : ℕ) : ℝ)) * JEE ≥ 0 := by positivity
    linarith
  · intro NE NI hNE
    have hbij :
        (Finset.univ.filter (fun ν : State (NE + NI) => isExcHomogeneous NE NI ν)).card =
          (Finset.univ : Finset (Bool × (Fin NI → Bool))).card := by
      refine Finset.card_bij
        (fun ν _ => (ν ⟨0, by omega⟩, fun j : Fin NI => ν ⟨NE + j.val, by omega⟩)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ν₁ h1 ν₂ h2 heq
        rw [Finset.mem_filter] at h1 h2
        have hfst : ν₁ ⟨0, by omega⟩ = ν₂ ⟨0, by omega⟩ := congrArg Prod.fst heq
        have hsnd : (fun j : Fin NI => ν₁ ⟨NE + j.val, by omega⟩) =
            (fun j : Fin NI => ν₂ ⟨NE + j.val, by omega⟩) := congrArg Prod.snd heq
        funext i
        by_cases hi : i.val < NE
        · rw [h1.2 i ⟨0, by omega⟩ hi (by dsimp only; omega),
            h2.2 i ⟨0, by omega⟩ hi (by dsimp only; omega), hfst]
        · have hjlt : i.val - NE < NI := by omega
          have hidx : (⟨NE + (i.val - NE), by omega⟩ : Fin (NE + NI)) = i := by
            apply Fin.ext; dsimp; omega
          have hval := congrFun hsnd ⟨i.val - NE, hjlt⟩
          simpa [hidx] using hval
      · intro ⟨bE, fI⟩ _
        refine ⟨fun i => if hi : i.val < NE then bE else fI ⟨i.val - NE, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun i₁ i₂ h₁ h₂ => ?_⟩
          simp [h₁, h₂]
        · apply Prod.ext
          · have h0lt : 0 < NE := by omega
            simp [h0lt]
          · funext j
            have hnot : ¬ (NE + j.val < NE) := by omega
            simp [hnot]
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, pow_add, pow_one]
  · intro NE NI hN JEE JEI JIE JII thetaE thetaI hNE hNI hJII bE kI hk1 hk2
    dsimp only
    set M : ℝ := ((NE + NI - 1 : ℕ) : ℝ)
    set kE : ℝ := if bE then (NE : ℝ) else 0
    set lamI : ℝ := thetaI - (1 / M) * (JIE * kE + JII * ((kI : ℝ) - 1))
    set xiI : ℝ := thetaI - (1 / M) * (JIE * kE + JII * (kI : ℝ))
    have hMpos : 0 < M := Nat.cast_pos.mpr (by omega)
    have hwidth : xiI - lamI = (-JII) / M := by
      dsimp only [xiI, lamI]; ring
    have hwidth_pos : 0 < xiI - lamI := by
      rw [hwidth]
      exact div_pos (by linarith) hMpos
    refine ⟨hwidth, hwidth_pos, ?_⟩
    set IE : ℝ := thetaE - (1 / M) * (JEE * (kE - bitVal bE) + JEI * (kI : ℝ)) +
      (if bE then 1 else 0)
    refine ⟨IE, xiI, by linarith, le_rfl, ?_, ?_⟩
    · intro ν hE hI
      have hkE_eq : (excActiveCount NE NI ν : ℝ) = kE := by
        unfold excActiveCount
        cases bE
        · have hempty : Finset.univ.filter (fun i : Fin (NE + NI) => i.val < NE ∧ ν i = true) = ∅ := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
            rintro ⟨hi, ht⟩
            have := hE i hi
            simp [this] at ht
          rw [hempty, Finset.card_empty]; simp [kE]
        · have hall :
              (Finset.univ.filter (fun i : Fin (NE + NI) => i.val < NE ∧ ν i = true)).card = NE := by
            have hbij :
                (Finset.univ.filter (fun i : Fin (NE + NI) => i.val < NE ∧ ν i = true)).card =
                  (Finset.univ : Finset (Fin NE)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ h
                have hv := congrArg Fin.val h
                exact Fin.ext hv
              · intro j _
                exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, hE _ j.isLt⟩, rfl⟩
            rw [hbij, Finset.card_univ, Fintype.card_fin]
          rw [hall]; simp [kE]
      funext i
      unfold nextState heaviside
      rw [fcTwoPop_membranePotential, hkE_eq, hI]
      by_cases hi : i.val < NE
      · rw [if_pos hi, hE i hi]
        simp only [fcTwoPopNet, hi, ↓reduceIte]
        cases bE
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, decide_eq_false_iff_not, not_lt, IE, M]
          linarith
        · simp only [↓reduceIte, decide_eq_true_eq, IE, M]
          linarith
      · rw [if_neg hi]
        simp only [fcTwoPopNet, hi, ↓reduceIte]
        cases hνi : ν i
        · simp only [bitVal, Bool.false_eq_true, ↓reduceIte, sub_zero, decide_eq_false_iff_not,
            not_lt, xiI, M]
          linarith
        · simp only [bitVal, ↓reduceIte, decide_eq_true_eq]
          have hcalc : (1 / M) * (JIE * kE + JII * ((kI : ℝ) - 1)) + xiI - thetaI = (-JII) / M := by
            dsimp only [xiI]; ring
          have hpos : 0 < (-JII) / M := div_pos (by linarith) hMpos
          linarith
    · -- Exact count of states with fixed excitatory state bE and kI active inhibitory neurons = C(NI, kI)
      have hbij :
          (Finset.univ.filter (fun ν : State (NE + NI) =>
            (∀ i : Fin (NE + NI), i.val < NE → ν i = bE) ∧ inhActiveCount NE NI ν = kI)).card =
          (Finset.powersetCard kI (Finset.univ : Finset (Fin NI))).card := by
        refine Finset.card_bij
          (fun ν _ => Finset.univ.filter (fun j : Fin NI => ν ⟨NE + j.val, by omega⟩ = true)) ?_ ?_ ?_
        · intro ν hν
          rw [Finset.mem_filter] at hν
          rw [Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          have hcard_eq :
              (Finset.univ.filter (fun j : Fin NI => ν ⟨NE + j.val, by omega⟩ = true)).card =
                inhActiveCount NE NI ν := by
            unfold inhActiveCount
            refine Finset.card_bij (fun j _ => ⟨NE + j.val, by omega⟩) ?_ ?_ ?_
            · intro j hj
              rw [Finset.mem_filter] at hj ⊢
              exact ⟨Finset.mem_univ _, by dsimp only; omega, hj.2⟩
            · intro j₁ _ j₂ _ h
              apply Fin.ext
              have := congrArg Fin.val h
              dsimp at this; omega
            · intro i hi
              rw [Finset.mem_filter] at hi
              refine ⟨⟨i.val - NE, by omega⟩, ?_, ?_⟩
              · rw [Finset.mem_filter]
                have hidx : (⟨NE + (i.val - NE), by omega⟩ : Fin (NE + NI)) = i := by
                  apply Fin.ext; dsimp; omega
                exact ⟨Finset.mem_univ _, by simpa [hidx] using hi.2.2⟩
              · apply Fin.ext; dsimp; omega
          rw [hcard_eq, hν.2.2]
        · intro ν₁ h1 ν₂ h2 heq
          rw [Finset.mem_filter] at h1 h2
          funext i
          by_cases hi : i.val < NE
          · rw [h1.2.1 i hi, h2.2.1 i hi]
          · have hmem_iff := Finset.ext_iff.mp heq ⟨i.val - NE, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem_iff
            have hidx : (⟨NE + (i.val - NE), by omega⟩ : Fin (NE + NI)) = i := by
              apply Fin.ext; dsimp; omega
            rw [hidx] at hmem_iff
            cases hν1 : ν₁ i <;> cases hν2 : ν₂ i <;> simp_all
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          refine ⟨fun i => if hi : i.val < NE then bE else decide ((⟨i.val - NE, by omega⟩ : Fin NI) ∈ S), ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, fun i hi => by simp [hi], ?_⟩
            unfold inhActiveCount
            have hcard :
                (Finset.univ.filter (fun i : Fin (NE + NI) =>
                  NE ≤ i.val ∧ (if hi : i.val < NE then bE else decide ((⟨i.val - NE, by omega⟩ : Fin NI) ∈ S)) = true)).card =
                S.card := by
              refine Finset.card_bij (fun i hi => ⟨i.val - NE, by omega⟩) ?_ ?_ ?_
              · intro i hi
                rw [Finset.mem_filter] at hi
                have hnot : ¬ i.val < NE := by omega
                simpa [hnot] using hi.2.2
              · intro a ha b hb h
                rw [Finset.mem_filter] at ha hb
                apply Fin.ext
                have := congrArg Fin.val h
                dsimp at this; omega
              · intro j hj
                refine ⟨⟨NE + j.val, by omega⟩, ?_, ?_⟩
                · rw [Finset.mem_filter]
                  have hnot : ¬ (NE + j.val < NE) := by omega
                  have hsub : (⟨NE + j.val - NE, by omega⟩ : Fin NI) = j := by
                    apply Fin.ext; dsimp; omega
                  refine ⟨Finset.mem_univ _, by dsimp only; omega, ?_⟩
                  simp [hnot, hj]
                · apply Fin.ext; dsimp; omega
            rw [hcard, hS.2]
          · ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hnot : ¬ (NE + j.val < NE) := by omega
            simp [hnot]
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ### Theorem Suite 7: Concrete Small-Network (`N = 2, 3`) & Published-Paper (`N = 4`) Witnesses -/

/-- **Suite 7 (`N = 2, 3, 4`; `Fig. 3`, `Fig. 4`, `Table 1`)**:
    Proves explicit machine-checked dynamics for five concrete spin-glass neural networks:
    (1) `N = 2` mutual-excitation bistable switch (`J = [[0, 10], [10, 0]]`): exact half-open
        bistability window `(-9, 1]` with coexisting period-2 cycle `01 <-> 10` at `(0, 0)`,
        saddle-node loss of `11` on the open left boundary `(-9, -9)`, persistence of both
        stationary states on the closed right boundary `(1, 1)`, and loss of `00` at `(2, 2)`;
    (2) `N = 2` asymmetric E-I oscillator (`J = [[0, -10], [10, 0]]`): ZERO stationary states and
        a maximal-period (`2^N = 4`) primitive oscillation `00 -> 10 -> 11 -> 01 -> 00` at `(5, 0)`;
    (3) `N = 3` asymmetric directed excitatory ring: `000` and `111` stationary coexisting with TWO
        primitive period-3 oscillations (`100 -> 010 -> 001 -> 100` and `110 -> 011 -> 101 -> 110`);
    (4) Published Fig. 3 & Fig. 4 `N = 4` fully-connected network (`J_EE = -J_II = 80`,
        `J_IE = -J_EI = 70`, `theta = 1`): at `(I_E, I_I) = (0, -30)` exact tristability
        (`0000, 1101, 1110` with inhibitory symmetry breaking) coexisting with an EXCITATORY
        symmetry-breaking primitive period-2 oscillation (`0100 <-> 1000`, confirming lines
        1109-1112); at `(11, -30)` annihilation of `0000` and emergence of the primitive period-3
        oscillation `0000 -> 1100 -> 1111 -> 0000` (discrete Andronov-Hopf bifurcation);
    (5) Published Table 1 `N = 4` sparse random network: exact primitive period-2 oscillation
        `1000 <-> 0110` at `I = [0, -36, 0, -30]`. -/
theorem solution_concrete_network_witnesses_and_bifurcations :
    -- (1) N = 2 bistable switch & half-open window (-9, 1]
    (isStationary witnessBistableNet2 ![0, 0] (allZero 2) ∧
      isStationary witnessBistableNet2 ![0, 0] (allOne 2) ∧
      isPrimitiveOscillation witnessBistableNet2 ![0, 0] (by omega : 2 ≤ 2)
        ![![false, true], ![true, false]] ∧
      isStationary witnessBistableNet2 ![-9, -9] (allZero 2) ∧
      ¬ isStationary witnessBistableNet2 ![-9, -9] (allOne 2) ∧
      isStationary witnessBistableNet2 ![1, 1] (allZero 2) ∧
      isStationary witnessBistableNet2 ![1, 1] (allOne 2) ∧
      ¬ isStationary witnessBistableNet2 ![2, 2] (allZero 2) ∧
      isStationary witnessBistableNet2 ![2, 2] (allOne 2)) ∧
    -- (2) N = 2 asymmetric E-I maximal period-4 oscillator
    ((∀ ν : State 2, ¬ isStationary witnessOscEINet2 ![5, 0] ν) ∧
      isPrimitiveOscillation witnessOscEINet2 ![5, 0] (by omega : 2 ≤ 4)
        ![![false, false], ![true, false], ![true, true], ![false, true]]) ∧
    -- (3) N = 3 directed excitatory ring: 2 fixed points + 2 period-3 cycles
    (isStationary witnessRingNet3 ![0, 0, 0] (allZero 3) ∧
      isStationary witnessRingNet3 ![0, 0, 0] (allOne 3) ∧
      isPrimitiveOscillation witnessRingNet3 ![0, 0, 0] (by omega : 2 ≤ 3)
        ![![true, false, false], ![false, true, false], ![false, false, true]] ∧
      isPrimitiveOscillation witnessRingNet3 ![0, 0, 0] (by omega : 2 ≤ 3)
        ![![true, true, false], ![false, true, true], ![true, false, true]]) ∧
    -- (4) Fig. 3-4 FC N = 4: tristability + E-SB period-2 at (0,-30); period-3 at (11,-30)
    (isStationary witnessFig3FCNet4 (twoPopStimulus 2 2 0 (-30)) ![false, false, false, false] ∧
      isStationary witnessFig3FCNet4 (twoPopStimulus 2 2 0 (-30)) ![true, true, false, true] ∧
      isStationary witnessFig3FCNet4 (twoPopStimulus 2 2 0 (-30)) ![true, true, true, false] ∧
      isPrimitiveOscillation witnessFig3FCNet4 (twoPopStimulus 2 2 0 (-30)) (by omega : 2 ≤ 2)
        ![![false, true, false, false], ![true, false, false, false]] ∧
      ¬ isExcHomogeneous 2 2 ![false, true, false, false] ∧
      ¬ isStationary witnessFig3FCNet4 (twoPopStimulus 2 2 11 (-30)) ![false, false, false, false] ∧
      isStationary witnessFig3FCNet4 (twoPopStimulus 2 2 11 (-30)) ![true, true, false, true] ∧
      isPrimitiveOscillation witnessFig3FCNet4 (twoPopStimulus 2 2 11 (-30)) (by omega : 2 ≤ 3)
        ![![false, false, false, false], ![true, true, false, false], ![true, true, true, true]]) ∧
    -- (5) Table 1 sparse random N = 4: period-2 cycle 1000 <-> 0110
    isPrimitiveOscillation witnessTable1Net4 ![0, -36, 0, -30] (by omega : 2 ≤ 2)
      ![![true, false, false, false], ![false, true, true, false]] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) N = 2 bistable switch
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;>
        simp [nextState, membranePotential, witnessBistableNet2, allZero, bitVal, heaviside]
    · funext i; fin_cases i <;>
        simp [nextState, membranePotential, witnessBistableNet2, allOne, bitVal, heaviside,
          Fin.sum_univ_two]
    · refine ⟨fun t => ?_, fun a b h => ?_⟩
      · fin_cases t <;> funext i <;> fin_cases i <;>
          simp [nextState, membranePotential, witnessBistableNet2, bitVal, heaviside,
            cyclicNext, Fin.sum_univ_two]
      · fin_cases a <;> fin_cases b
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · rfl
    · funext i; fin_cases i <;>
        (simp [nextState, membranePotential, witnessBistableNet2, allZero, bitVal, heaviside]; norm_num)
    · intro h
      have h0 := congrFun h 0
      simp [nextState, membranePotential, witnessBistableNet2, allOne, bitVal, heaviside,
        Fin.sum_univ_two] at h0
      norm_num at h0
    · funext i; fin_cases i <;>
        simp [nextState, membranePotential, witnessBistableNet2, allZero, bitVal, heaviside]
    · funext i; fin_cases i <;>
        simp [nextState, membranePotential, witnessBistableNet2, allOne, bitVal, heaviside,
          Fin.sum_univ_two]
    · intro h
      have h0 := congrFun h 0
      simp [nextState, membranePotential, witnessBistableNet2, allZero, bitVal, heaviside] at h0
    · funext i; fin_cases i <;>
        (simp [nextState, membranePotential, witnessBistableNet2, allOne, bitVal, heaviside,
          Fin.sum_univ_two]; norm_num)
  · -- (2) N = 2 asymmetric E-I period-4
    refine ⟨?_, ?_⟩
    · intro ν h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      cases hν0 : ν 0 <;> cases hν1 : ν 1
      · simp [nextState, membranePotential, witnessOscEINet2, bitVal, heaviside,
          Fin.sum_univ_two, hν0, hν1] at h0
      · simp [nextState, membranePotential, witnessOscEINet2, bitVal, heaviside,
          Fin.sum_univ_two, hν0, hν1] at h1
        norm_num at h1
      · simp [nextState, membranePotential, witnessOscEINet2, bitVal, heaviside,
          Fin.sum_univ_two, hν0, hν1] at h1
      · simp [nextState, membranePotential, witnessOscEINet2, bitVal, heaviside,
          Fin.sum_univ_two, hν0, hν1] at h0
        norm_num at h0
    · refine ⟨fun t => ?_, fun a b h => ?_⟩
      · fin_cases t <;> funext i <;> fin_cases i <;>
          (simp [nextState, membranePotential, witnessOscEINet2, bitVal, heaviside,
            cyclicNext, Fin.sum_univ_two]; try norm_num)
      · fin_cases a <;> fin_cases b
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · have h1 := congrFun h 1; simp at h1
        · have h0 := congrFun h 0; simp at h0
        · rfl
        · have h1 := congrFun h 1; simp at h1
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · have h1 := congrFun h 1; simp at h1
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h1 := congrFun h 1; simp at h1
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · rfl
  · -- (3) N = 3 directed excitatory ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;>
        simp [nextState, membranePotential, witnessRingNet3, allZero, bitVal, heaviside]
    · funext i; fin_cases i <;>
        simp [nextState, membranePotential, witnessRingNet3, allOne, bitVal, heaviside,
          Fin.sum_univ_three]
    · refine ⟨fun t => ?_, fun a b h => ?_⟩
      · fin_cases t <;> funext i <;> fin_cases i <;>
          simp [nextState, membranePotential, witnessRingNet3, bitVal, heaviside,
            cyclicNext, Fin.sum_univ_three]
      · fin_cases a <;> fin_cases b
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · rfl
        · have h1 := congrFun h 1; simp at h1
        · have h0 := congrFun h 0; simp at h0
        · have h1 := congrFun h 1; simp at h1
        · rfl
    · refine ⟨fun t => ?_, fun a b h => ?_⟩
      · fin_cases t <;> funext i <;> fin_cases i <;>
          simp [nextState, membranePotential, witnessRingNet3, bitVal, heaviside,
            cyclicNext, Fin.sum_univ_three]
      · fin_cases a <;> fin_cases b
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h1 := congrFun h 1; simp at h1
        · have h0 := congrFun h 0; simp at h0
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h1 := congrFun h 1; simp at h1
        · have h0 := congrFun h 0; simp at h0
        · rfl
  · -- (4) Fig. 3-4 FC N = 4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · funext i; fin_cases i <;>
        (simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
          twoPopStimulus, bitVal, heaviside, Fin.sum_univ_four]; try norm_num)
    · funext i; fin_cases i <;>
        (simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
          twoPopStimulus, bitVal, heaviside, Fin.sum_univ_four]; try norm_num)
    · funext i; fin_cases i <;>
        (simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
          twoPopStimulus, bitVal, heaviside, Fin.sum_univ_four]; try norm_num)
    · refine ⟨fun t => ?_, fun a b h => ?_⟩
      · fin_cases t <;> funext i <;> fin_cases i <;>
          (simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
            twoPopStimulus, bitVal, heaviside, cyclicNext, Fin.sum_univ_four]; try norm_num)
      · fin_cases a <;> fin_cases b
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · rfl
    · intro hhom
      have h01 := hhom 0 1 (by decide) (by decide)
      simp at h01
    · intro h
      have h0 := congrFun h 0
      simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
        twoPopStimulus, bitVal, heaviside, Fin.sum_univ_four] at h0
    · funext i; fin_cases i <;>
        (simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
          twoPopStimulus, bitVal, heaviside, Fin.sum_univ_four]; try norm_num)
    · refine ⟨fun t => ?_, fun a b h => ?_⟩
      · fin_cases t <;> funext i <;> fin_cases i <;>
          (simp [nextState, membranePotential, witnessFig3FCNet4, fcTwoPopNet, fcTwoPopMatrix,
            twoPopStimulus, bitVal, heaviside, cyclicNext, Fin.sum_univ_four]; try norm_num)
      · fin_cases a <;> fin_cases b
        · rfl
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · have h0 := congrFun h 0; simp at h0
        · rfl
        · have h2 := congrFun h 2; simp at h2
        · have h0 := congrFun h 0; simp at h0
        · have h2 := congrFun h 2; simp at h2
        · rfl
  · -- (5) Table 1 sparse random N = 4
    refine ⟨fun t => ?_, fun a b h => ?_⟩
    · fin_cases t <;> funext i <;> fin_cases i <;>
        (simp [nextState, membranePotential, witnessTable1Net4, bitVal, heaviside,
          cyclicNext, Fin.sum_univ_four]; try norm_num)
    · fin_cases a <;> fin_cases b
      · rfl
      · have h0 := congrFun h 0; simp at h0
      · have h0 := congrFun h 0; simp at h0
      · rfl

end

end BioProblems.SpinGlassNeuralBifurcation
