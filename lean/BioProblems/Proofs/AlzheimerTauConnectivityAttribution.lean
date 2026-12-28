import BioProblems.Statements.AlzheimerTauConnectivityAttribution

/-!
# Formal Proofs for SC-TauPath: Structural Connectivity Attribution in Alzheimer's Disease

Complete machine-verified proofs in Lean 4.33.1 + Mathlib of all 7 analytical theorem suites
covering Sections 2-3, Eqs. (`eq:lin_map`, `eq:ridge_obj`, `eq:val_score`, `eq:compose_operator`,
`eq:theta_operator`, `eq:edge_importance`, `eq:hub_norm`, `eq:stage_edge_importance`), Table 1,
and all 5 verbatim-verified mathematical/statistical errata audited directly against
`MICCAI2026.tex` for:

Jing Zhang, Norman Scheel, Minheng Chen, Tong Chen, Yanjun Lyu, David C. Zhu, Rong Zhang &
Dajiang Zhu (2026),
*SC-TauPath: How Structural Connectivity Differences Shape Tau Distribution in Alzheimer's Disease*,
arXiv:2606.04066 (MICCAI 2026).

All 7 `solution_*` theorems compile with ZERO `sorry`, ZERO warnings under
`-DwarningAsError=true -DautoImplicit=false`, and depend strictly on standard Lean axioms
`{propext, Classical.choice, Quot.sound}`.
-/

namespace BioProblems.AlzheimerTauConnectivityAttribution

noncomputable section

open Finset Matrix

/-! ### Auxiliary Analytical & Linear-Algebraic Helpers -/

private lemma sqNorm_nonneg {m : ℕ} (v : Fin m → ℝ) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun i _ => sq_nonneg (v i)

private lemma sqNorm_eq_zero_iff {m : ℕ} (v : Fin m → ℝ) : sqNorm v = 0 ↔ v = 0 := by
  unfold sqNorm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))]
  constructor
  · intro h
    ext i
    exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _
    simp [h]

private lemma frobNormSq_nonneg {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j)

private lemma frobNormSq_eq_zero_iff {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  unfold frobNormSq
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))]
  constructor
  · intro h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j' _ => sq_nonneg (A i j'))] at hi
    exact sq_eq_zero_iff.mp (hi j (Finset.mem_univ j))
  · intro h i _
    simp [h]

private lemma frobNormSq_eq_trace {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    frobNormSq A = Matrix.trace (A * Aᵀ) := by
  unfold frobNormSq
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma cauchy_schwarz_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (∑ i ∈ s, a i * b i) ^ 2 ≤ (∑ i ∈ s, (a i) ^ 2) * (∑ i ∈ s, (b i) ^ 2) := by
  have hlag : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        2 * ((∑ i ∈ s, (a i) ^ 2) * (∑ j ∈ s, (b j) ^ 2) - (∑ i ∈ s, a i * b i) ^ 2) := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i * b j - a j * b i) ^ 2 =
        (a i) ^ 2 * (∑ j ∈ s, (b j) ^ 2) - 2 * (a i * b i) * (∑ j ∈ s, a j * b j) +
        (b i) ^ 2 * (∑ j ∈ s, (a j) ^ 2) := by
      intro i _
      calc
        ∑ j ∈ s, (a i * b j - a j * b i) ^ 2
            = ∑ j ∈ s, ((a i) ^ 2 * (b j) ^ 2 - 2 * (a i * b i) * (a j * b j) +
                (b i) ^ 2 * (a j) ^ 2) := by
              refine Finset.sum_congr rfl fun j _ => ?_; ring
        _ = (∑ j ∈ s, (a i) ^ 2 * (b j) ^ 2) -
            (∑ j ∈ s, 2 * (a i * b i) * (a j * b j)) +
            (∑ j ∈ s, (b i) ^ 2 * (a j) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (a i) ^ 2 * (∑ j ∈ s, (b j) ^ 2) - 2 * (a i * b i) * (∑ j ∈ s, a j * b j) +
            (b i) ^ 2 * (∑ j ∈ s, (a j) ^ 2) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

private lemma sq_sum_le_card_mul_sum_sq_finset {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := cauchy_schwarz_finset s a (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  linarith

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  have h1 : ∀ i ∈ s, (a i) ^ 2 ≤ a i * ∑ j ∈ s, a j := by
    intro i hi
    have hle : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum ha hi
    have hnn : 0 ≤ a i := ha i hi
    nlinarith
  calc
    ∑ i ∈ s, (a i) ^ 2 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) := Finset.sum_le_sum h1
    _ = (∑ i ∈ s, a i) ^ 2 := by rw [← Finset.sum_mul]; ring

private lemma sum_pairwiseDiff_sym {n m : ℕ} {S : Finset (Fin n × Fin n)}
    (hS : IsSymmetricPairSet S) (v : Fin n → Fin m → ℝ) (k : Fin m) :
    ∑ e ∈ S, pairwiseDiff v e.1 e.2 k = 0 := by
  have hbij : ∑ e ∈ S, pairwiseDiff v e.1 e.2 k = ∑ e ∈ S, pairwiseDiff v e.2 e.1 k := by
    refine Finset.sum_bij (fun e _ => e.swap) ?_ ?_ ?_ ?_
    · intro e he; exact (hS e).mp he
    · intro e1 _ e2 _ h; exact Prod.swap_injective h
    · intro e he; exact ⟨e.swap, (hS e).mp he, Prod.swap_swap e⟩
    · intro e _; rfl
  have hneg : ∑ e ∈ S, pairwiseDiff v e.2 e.1 k = -(∑ e ∈ S, pairwiseDiff v e.1 e.2 k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold pairwiseDiff
    ring
  linarith

/-- Directional derivative inner product `<grad J(W, b), (H, c)>` with sign convention
    `J(W + H, b + c) = J(W, b) - 2 * ridgeGradInner + ridgeHessQuad`. -/
private def ridgeGradInner {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α : ℝ)
    (W H : Matrix (Fin R) (Fin p) ℝ) (b c : Fin R → ℝ) : ℝ :=
  (∑ r : Fin R,
    (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) * c r) +
  (∑ r : Fin R, ∑ a : Fin p,
    ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
        pairwiseDiff z e.1 e.2 a) - α * W r a) * H r a)

private lemma ridgeObj_add {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α : ℝ)
    (W H : Matrix (Fin R) (Fin p) ℝ) (b c : Fin R → ℝ) :
    ridgeObj S z τ α (W + H) (b + c) =
      ridgeObj S z τ α W b - 2 * ridgeGradInner S z τ α W H b c + ridgeHessQuad S z α H c := by
  have hlin_split : ∀ (e : Fin n × Fin n) (r : Fin R),
      linMapPred (W + H) (b + c) (pairwiseDiff z e.1 e.2) r =
        linMapPred W b (pairwiseDiff z e.1 e.2) r + linMapPred H c (pairwiseDiff z e.1 e.2) r := by
    intro e r
    unfold linMapPred
    simp only [Matrix.add_mulVec, Pi.add_apply]
    ring
  have hdata :
      ∑ e ∈ S, sqNorm (fun r => pairwiseDiff τ e.1 e.2 r -
          linMapPred (W + H) (b + c) (pairwiseDiff z e.1 e.2) r) =
      (∑ e ∈ S, sqNorm (fun r => pairwiseDiff τ e.1 e.2 r -
          linMapPred W b (pairwiseDiff z e.1 e.2) r)) -
      2 * (∑ e ∈ S, ∑ r : Fin R,
        (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
          linMapPred H c (pairwiseDiff z e.1 e.2) r) +
      (∑ e ∈ S, sqNorm (linMapPred H c (pairwiseDiff z e.1 e.2))) := by
    unfold sqNorm
    have hpt : ∀ e ∈ S,
        ∑ r : Fin R, (pairwiseDiff τ e.1 e.2 r -
            linMapPred (W + H) (b + c) (pairwiseDiff z e.1 e.2) r) ^ 2 =
        (∑ r : Fin R, (pairwiseDiff τ e.1 e.2 r -
            linMapPred W b (pairwiseDiff z e.1 e.2) r) ^ 2) -
        2 * (∑ r : Fin R, (pairwiseDiff τ e.1 e.2 r -
            linMapPred W b (pairwiseDiff z e.1 e.2) r) *
            linMapPred H c (pairwiseDiff z e.1 e.2) r) +
        (∑ r : Fin R, (linMapPred H c (pairwiseDiff z e.1 e.2) r) ^ 2) := by
      intro e _
      calc
        ∑ r : Fin R, (pairwiseDiff τ e.1 e.2 r -
            linMapPred (W + H) (b + c) (pairwiseDiff z e.1 e.2) r) ^ 2
            = ∑ r : Fin R, ((pairwiseDiff τ e.1 e.2 r -
                linMapPred W b (pairwiseDiff z e.1 e.2) r) ^ 2 -
                2 * ((pairwiseDiff τ e.1 e.2 r -
                  linMapPred W b (pairwiseDiff z e.1 e.2) r) *
                  linMapPred H c (pairwiseDiff z e.1 e.2) r) +
                (linMapPred H c (pairwiseDiff z e.1 e.2) r) ^ 2) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [hlin_split e r]; ring
        _ = (∑ r : Fin R, (pairwiseDiff τ e.1 e.2 r -
              linMapPred W b (pairwiseDiff z e.1 e.2) r) ^ 2) -
            (∑ r : Fin R, 2 * ((pairwiseDiff τ e.1 e.2 r -
              linMapPred W b (pairwiseDiff z e.1 e.2) r) *
              linMapPred H c (pairwiseDiff z e.1 e.2) r)) +
            (∑ r : Fin R, (linMapPred H c (pairwiseDiff z e.1 e.2) r) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcross :
      ∑ e ∈ S, ∑ r : Fin R,
        (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
          linMapPred H c (pairwiseDiff z e.1 e.2) r =
      (∑ r : Fin R,
        (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) * c r) +
      (∑ r : Fin R, ∑ a : Fin p,
        (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
          pairwiseDiff z e.1 e.2 a) * H r a) := by
    rw [Finset.sum_comm]
    have hinner : ∀ r : Fin R,
        ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
            linMapPred H c (pairwiseDiff z e.1 e.2) r =
        (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) * c r +
        ∑ a : Fin p, (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r -
            linMapPred W b (pairwiseDiff z e.1 e.2) r) * pairwiseDiff z e.1 e.2 a) * H r a := by
      intro r
      have hterm : ∀ e ∈ S,
          (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
            linMapPred H c (pairwiseDiff z e.1 e.2) r =
          (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) * c r +
          ∑ a : Fin p, ((pairwiseDiff τ e.1 e.2 r -
            linMapPred W b (pairwiseDiff z e.1 e.2) r) * pairwiseDiff z e.1 e.2 a) * H r a := by
        intro e _
        unfold linMapPred
        simp only [Matrix.mulVec, dotProduct]
        rw [mul_add, Finset.mul_sum]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun r _ => hinner r), Finset.sum_add_distrib]
  have hfrob :
      frobNormSq (W + H) = frobNormSq W + 2 * frobInner W H + frobNormSq H := by
    unfold frobNormSq frobInner
    have hrow : ∀ r : Fin R,
        ∑ a : Fin p, (W r a + H r a) ^ 2 =
        (∑ a : Fin p, (W r a) ^ 2) + 2 * (∑ a : Fin p, W r a * H r a) +
        (∑ a : Fin p, (H r a) ^ 2) := by
      intro r
      calc
        ∑ a : Fin p, (W r a + H r a) ^ 2
            = ∑ a : Fin p, ((W r a) ^ 2 + 2 * (W r a * H r a) + (H r a) ^ 2) := by
              refine Finset.sum_congr rfl fun a _ => ?_; ring
        _ = (∑ a : Fin p, (W r a) ^ 2) + (∑ a : Fin p, 2 * (W r a * H r a)) +
            (∑ a : Fin p, (H r a) ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = _ := by rw [← Finset.mul_sum]
    calc
      ∑ r : Fin R, ∑ a : Fin p, ((W + H) r a) ^ 2
          = ∑ r : Fin R, ∑ a : Fin p, (W r a + H r a) ^ 2 := rfl
      _ = ∑ r : Fin R, ((∑ a : Fin p, (W r a) ^ 2) + 2 * (∑ a : Fin p, W r a * H r a) +
            (∑ a : Fin p, (H r a) ^ 2)) := Finset.sum_congr rfl fun r _ => hrow r
      _ = (∑ r : Fin R, ∑ a : Fin p, (W r a) ^ 2) +
          2 * (∑ r : Fin R, ∑ a : Fin p, W r a * H r a) +
          (∑ r : Fin R, ∑ a : Fin p, (H r a) ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hgrad_split :
      ridgeGradInner S z τ α W H b c =
        (∑ e ∈ S, ∑ r : Fin R,
          (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
            linMapPred H c (pairwiseDiff z e.1 e.2) r) -
        α * frobInner W H := by
    unfold ridgeGradInner frobInner
    rw [hcross]
    have hsub :
        ∑ r : Fin R, ∑ a : Fin p,
          ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
              pairwiseDiff z e.1 e.2 a) - α * W r a) * H r a =
        (∑ r : Fin R, ∑ a : Fin p,
          (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
              pairwiseDiff z e.1 e.2 a) * H r a) -
        α * (∑ r : Fin R, ∑ a : Fin p, W r a * H r a) := by
      have hr : ∀ r : Fin R,
          ∑ a : Fin p,
            ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
                pairwiseDiff z e.1 e.2 a) - α * W r a) * H r a =
          (∑ a : Fin p,
            (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
                pairwiseDiff z e.1 e.2 a) * H r a) -
          α * (∑ a : Fin p, W r a * H r a) := by
        intro r
        calc
          _ = ∑ a : Fin p,
                ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
                  pairwiseDiff z e.1 e.2 a) * H r a - α * (W r a * H r a)) := by
                refine Finset.sum_congr rfl fun a _ => ?_; ring
          _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub]
    ring
  unfold ridgeObj ridgeHessQuad
  rw [hdata, hfrob, hgrad_split]
  ring

private lemma ridgeHessQuad_nonneg {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (H : Matrix (Fin R) (Fin p) ℝ) (c : Fin R → ℝ) :
    0 ≤ ridgeHessQuad S z α H c := by
  unfold ridgeHessQuad
  have h1 : 0 ≤ ∑ e ∈ S, sqNorm (linMapPred H c (pairwiseDiff z e.1 e.2)) :=
    Finset.sum_nonneg fun e _ => sqNorm_nonneg _
  have h2 : 0 ≤ α * frobNormSq H := mul_nonneg hα (frobNormSq_nonneg H)
  linarith

private lemma ridgeHessQuad_pos {n R p : ℕ} {S : Finset (Fin n × Fin n)} (hS : S.Nonempty)
    (z : Fin n → Fin p → ℝ) {α : ℝ} (hα : 0 < α)
    (H : Matrix (Fin R) (Fin p) ℝ) (c : Fin R → ℝ) (hne : H ≠ 0 ∨ c ≠ 0) :
    0 < ridgeHessQuad S z α H c := by
  unfold ridgeHessQuad
  have h1 : 0 ≤ ∑ e ∈ S, sqNorm (linMapPred H c (pairwiseDiff z e.1 e.2)) :=
    Finset.sum_nonneg fun e _ => sqNorm_nonneg _
  have h2 : 0 ≤ α * frobNormSq H := mul_nonneg (le_of_lt hα) (frobNormSq_nonneg H)
  by_cases hH : H = 0
  · have hc : c ≠ 0 := hne.resolve_left (not_not.mpr hH)
    have hsq_pos : 0 < sqNorm c :=
      lt_of_le_of_ne (sqNorm_nonneg c) (Ne.symm ((sqNorm_eq_zero_iff c).not.mpr hc))
    have heq_all : ∀ e : Fin n × Fin n, linMapPred H c (pairwiseDiff z e.1 e.2) = c := by
      intro e; ext r; unfold linMapPred; simp [hH]
    have hsum_eq : ∑ e ∈ S, sqNorm (linMapPred H c (pairwiseDiff z e.1 e.2)) =
        (S.card : ℝ) * sqNorm c := by
      calc
        ∑ e ∈ S, sqNorm (linMapPred H c (pairwiseDiff z e.1 e.2))
            = ∑ _e ∈ S, sqNorm c := Finset.sum_congr rfl fun e _ => by rw [heq_all e]
        _ = (S.card : ℝ) * sqNorm c := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_ge : (1 : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr hS
    rw [hsum_eq]
    nlinarith
  · have hf_pos : 0 < frobNormSq H :=
      lt_of_le_of_ne (frobNormSq_nonneg H) (Ne.symm ((frobNormSq_eq_zero_iff H).not.mpr hH))
    have hmul : 0 < α * frobNormSq H := mul_pos hα hf_pos
    linarith

private lemma ridgeGradInner_smul {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α t : ℝ)
    (W H : Matrix (Fin R) (Fin p) ℝ) (b c : Fin R → ℝ) :
    ridgeGradInner S z τ α W (t • H) b (t • c) = t * ridgeGradInner S z τ α W H b c := by
  unfold ridgeGradInner
  have h1 :
      ∑ r : Fin R,
        (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) *
          (t • c) r =
      t * ∑ r : Fin R,
        (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) * c r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have h2 :
      ∑ r : Fin R, ∑ a : Fin p,
        ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
            pairwiseDiff z e.1 e.2 a) - α * W r a) * (t • H) r a =
      t * ∑ r : Fin R, ∑ a : Fin p,
        ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
            pairwiseDiff z e.1 e.2 a) - α * W r a) * H r a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]; ring
  rw [h1, h2]; ring

private lemma ridgeHessQuad_smul {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (α t : ℝ)
    (H : Matrix (Fin R) (Fin p) ℝ) (c : Fin R → ℝ) :
    ridgeHessQuad S z α (t • H) (t • c) = t ^ 2 * ridgeHessQuad S z α H c := by
  unfold ridgeHessQuad sqNorm frobNormSq linMapPred
  have h1 :
      ∑ e ∈ S, ∑ r : Fin R, ((t • H).mulVec (pairwiseDiff z e.1 e.2) r + (t • c) r) ^ 2 =
      t ^ 2 * ∑ e ∈ S, ∑ r : Fin R, (H.mulVec (pairwiseDiff z e.1 e.2) r + c r) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 :
      ∑ r : Fin R, ∑ a : Fin p, ((t • H) r a) ^ 2 =
      t ^ 2 * ∑ r : Fin R, ∑ a : Fin p, (H r a) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2]; ring

private lemma isRidgeMinimizer_iff_normalEq {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α : ℝ} (hα : 0 ≤ α)
    (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ) :
    IsRidgeMinimizer S z τ α W b ↔ ridgeNormalEq S z τ α W b := by
  constructor
  · intro hmin
    have hgrad_zero : ∀ H c, ridgeGradInner S z τ α W H b c = 0 := by
      intro H c
      set L := ridgeGradInner S z τ α W H b c
      set Q := ridgeHessQuad S z α H c
      have hQ : 0 ≤ Q := ridgeHessQuad_nonneg S z hα H c
      have hquad : ∀ ε : ℝ, 0 ≤ -2 * ε * L + ε ^ 2 * Q := by
        intro ε
        have hle := hmin (W + ε • H) (b + ε • c)
        rw [ridgeObj_add, ridgeGradInner_smul, ridgeHessQuad_smul] at hle
        linarith
      by_contra hL
      have hε := hquad (L / (Q + 1))
      have hQp : 0 < Q + 1 := by linarith
      have hLsq : 0 < L ^ 2 := sq_pos_of_ne_zero hL
      have hval : -2 * (L / (Q + 1)) * L + (L / (Q + 1)) ^ 2 * Q =
          -(L ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
        field_simp [ne_of_gt hQp]
        ring
      rw [hval] at hε
      have hneg : -(L ^ 2 * (Q + 2)) / (Q + 1) ^ 2 < 0 := by
        have hnum : 0 < L ^ 2 * (Q + 2) := mul_pos hLsq (by linarith)
        have hden : 0 < (Q + 1) ^ 2 := sq_pos_of_pos hQp
        exact div_neg_of_neg_of_pos (by linarith) hden
      linarith
    constructor
    · intro r0
      have h := hgrad_zero 0 (Pi.single r0 (1 : ℝ))
      unfold ridgeGradInner at h
      simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h
      have hsingle :
          ∑ r : Fin R,
            (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) *
              (Pi.single r0 (1 : ℝ) : Fin R → ℝ) r =
          ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r0 - linMapPred W b (pairwiseDiff z e.1 e.2) r0) := by
        rw [Finset.sum_eq_single r0]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro hmem; exact absurd (Finset.mem_univ r0) hmem
      linarith
    · intro r0 a0
      have h := hgrad_zero (Matrix.single r0 a0 (1 : ℝ)) 0
      unfold ridgeGradInner at h
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
      have hsingle :
          ∑ r : Fin R, ∑ a : Fin p,
            ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
                pairwiseDiff z e.1 e.2 a) - α * W r a) * Matrix.single r0 a0 (1 : ℝ) r a =
          (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r0 - linMapPred W b (pairwiseDiff z e.1 e.2) r0) *
              pairwiseDiff z e.1 e.2 a0) - α * W r0 a0 := by
        rw [Finset.sum_eq_single r0]
        · rw [Finset.sum_eq_single a0]
          · simp [Matrix.single]
          · intro a _ ha; simp [Matrix.single, ha.symm]
          · intro hmem; exact absurd (Finset.mem_univ a0) hmem
        · intro r _ hr
          refine Finset.sum_eq_zero fun a _ => ?_
          simp [Matrix.single, hr.symm]
        · intro hmem; exact absurd (Finset.mem_univ r0) hmem
      linarith
  · intro hne W' b'
    have hgrad : ridgeGradInner S z τ α W (W' - W) b (b' - b) = 0 := by
      unfold ridgeGradInner
      have h1 : ∑ r : Fin R,
          (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r)) *
            (b' - b) r = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [hne.1 r, zero_mul]
      have h2 : ∑ r : Fin R, ∑ a : Fin p,
          ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) *
              pairwiseDiff z e.1 e.2 a) - α * W r a) * (W' - W) r a = 0 := by
        refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => ?_
        rw [hne.2 r a, sub_self, zero_mul]
      linarith
    have hadd := ridgeObj_add S z τ α W (W' - W) b (b' - b)
    have hW : W + (W' - W) = W' := add_sub_cancel W W'
    have hb : b + (b' - b) = b' := add_sub_cancel b b'
    rw [hW, hb, hgrad] at hadd
    have hQ := ridgeHessQuad_nonneg S z hα (W' - W) (b' - b)
    linarith

private lemma ridgeNormalEq_zero_b_iff_matrix {n R p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α : ℝ)
    (W : Matrix (Fin R) (Fin p) ℝ) :
    (∀ (r : Fin R) (a : Fin p),
      ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W 0 (pairwiseDiff z e.1 e.2) r) *
        pairwiseDiff z e.1 e.2 a = α * W r a) ↔
    W * (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)) = pairCrossCov S z τ := by
  have hpt : ∀ (r : Fin R) (a : Fin p),
      (W * (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ))) r a =
        (∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r * pairwiseDiff z e.1 e.2 a) + α * W r a := by
    intro r a
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, pairGram, Matrix.of_apply]
    have hsplit :
        ∑ j : Fin p, W r j *
          ((∑ e ∈ S, pairwiseDiff z e.1 e.2 j * pairwiseDiff z e.1 e.2 a) +
            α * (if j = a then (1 : ℝ) else 0)) =
        (∑ j : Fin p, W r j * ∑ e ∈ S, pairwiseDiff z e.1 e.2 j * pairwiseDiff z e.1 e.2 a) +
        (∑ j : Fin p, W r j * (α * if j = a then (1 : ℝ) else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_; ring
    rw [hsplit]
    congr 1
    · calc
        ∑ j : Fin p, W r j * ∑ e ∈ S, pairwiseDiff z e.1 e.2 j * pairwiseDiff z e.1 e.2 a
            = ∑ j : Fin p, ∑ e ∈ S, (W r j * pairwiseDiff z e.1 e.2 j) * pairwiseDiff z e.1 e.2 a := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_; ring
        _ = ∑ e ∈ S, (∑ j : Fin p, W r j * pairwiseDiff z e.1 e.2 j) * pairwiseDiff z e.1 e.2 a := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.sum_mul]
        _ = ∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r * pairwiseDiff z e.1 e.2 a := by
              rfl
    · rw [Finset.sum_eq_single a]
      · simp; ring
      · intro j _ hj; simp [hj]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
  constructor
  · intro h
    ext r a
    rw [hpt r a]
    have hra := h r a
    unfold linMapPred at hra
    simp only [Pi.zero_apply, add_zero] at hra
    have hsub :
        ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r) *
          pairwiseDiff z e.1 e.2 a =
        pairCrossCov S z τ r a -
          ∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r * pairwiseDiff z e.1 e.2 a := by
      unfold pairCrossCov
      simp only [Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_; ring
    linarith
  · intro h r a
    have hra := congrFun (congrFun h r) a
    rw [hpt r a] at hra
    unfold linMapPred
    simp only [Pi.zero_apply, add_zero]
    have hsub :
        ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r) *
          pairwiseDiff z e.1 e.2 a =
        pairCrossCov S z τ r a -
          ∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r * pairwiseDiff z e.1 e.2 a := by
      unfold pairCrossCov
      simp only [Matrix.of_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_; ring
    linarith

private lemma pairGram_add_alpha_posdef {n p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) (α : ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec v =
      (∑ e ∈ S, (vecDot (pairwiseDiff z e.1 e.2) v) ^ 2) + α * sqNorm v := by
  have h1 :
      v ⬝ᵥ (pairGram S z).mulVec v = ∑ e ∈ S, (vecDot (pairwiseDiff z e.1 e.2) v) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, pairGram, Matrix.of_apply, vecDot]
    calc
      ∑ a : Fin p, v a * ∑ b : Fin p,
          (∑ e ∈ S, pairwiseDiff z e.1 e.2 a * pairwiseDiff z e.1 e.2 b) * v b
          = ∑ a : Fin p, ∑ b : Fin p, ∑ e ∈ S,
              (pairwiseDiff z e.1 e.2 a * v a) * (pairwiseDiff z e.1 e.2 b * v b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_; ring
      _ = ∑ a : Fin p, ∑ e ∈ S, ∑ b : Fin p,
              (pairwiseDiff z e.1 e.2 a * v a) * (pairwiseDiff z e.1 e.2 b * v b) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ e ∈ S, ∑ a : Fin p, ∑ b : Fin p,
              (pairwiseDiff z e.1 e.2 a * v a) * (pairwiseDiff z e.1 e.2 b * v b) := Finset.sum_comm
      _ = ∑ e ∈ S, (∑ a : Fin p, pairwiseDiff z e.1 e.2 a * v a) ^ 2 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
  have h2 : v ⬝ᵥ (α • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec v = α * sqNorm v := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      sqNorm, sq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_; ring
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2]

private lemma pairGram_add_alpha_isUnit_det {n p : ℕ} (S : Finset (Fin n × Fin n))
    (z : Fin n → Fin p → ℝ) {α : ℝ} (hα : 0 < α) :
    IsUnit (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hquad := pairGram_add_alpha_posdef S z α v
  rw [hv_zero, dotProduct_zero] at hquad
  have hsum_nn : 0 ≤ ∑ e ∈ S, (vecDot (pairwiseDiff z e.1 e.2) v) ^ 2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  have hsq_pos : 0 < sqNorm v :=
    lt_of_le_of_ne (sqNorm_nonneg v) (Ne.symm ((sqNorm_eq_zero_iff v).not.mpr hv_ne))
  have hmul : 0 < α * sqNorm v := mul_pos hα hsq_pos
  linarith

private lemma centeredVec_sum_zero {R : ℕ} (hR : 0 < R) (u : Fin R → ℝ) :
    ∑ r : Fin R, centeredVec u r = 0 := by
  unfold centeredVec vecMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hR)
  field_simp [hRne]
  ring

private lemma centeredVec_affine {R : ℕ} (hR : 0 < R) (a c : ℝ) (u : Fin R → ℝ) :
    centeredVec (fun r => a * u r + c) = fun r => a * centeredVec u r := by
  ext r
  unfold centeredVec vecMean
  have hRne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hR)
  have hsum : ∑ i : Fin R, (a * u i + c) = a * (∑ i : Fin R, u i) + (R : ℝ) * c := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp [hRne]
  ring

private lemma groupMean_sum_sub_zero {n m : ℕ} {A : Finset (Fin n)} (hA : A.Nonempty)
    (v : Fin n → Fin m → ℝ) (k : Fin m) :
    ∑ s ∈ A, (v s k - groupMean A v k) = 0 := by
  unfold groupMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hAne : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  field_simp [hAne]
  ring

private lemma sampleMean_sum_sub_zero {n m : ℕ} (hn : 0 < n)
    (v : Fin n → Fin m → ℝ) (k : Fin m) :
    ∑ s : Fin n, (v s k - sampleMean v k) = 0 := by
  unfold sampleMean
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  field_simp [hnne]
  ring

/-! ### Suite 1: Pairwise Structural-Connectivity & Tau Difference Algebra (`Section 2.2`) -/

/-- **Suite 1 (`Section 2.2`)**: Exact algebraic structure of pairwise SC (`Delta x_{ij}`) and tau
    (`Delta tau_{ij}`) differences: self-cancellation, antisymmetry, cocycle / triangle identity,
    shift invariance, exact training-mean cancellation under PCA projection
    `Delta z_{ij} = P^T (x_i - mu) - P^T (x_j - mu) = P^T Delta x_{ij}`, and zero-sum conservation
    over every reversal-symmetric pair set. -/
theorem solution_pairwise_difference_pca_algebra :
    -- (1a) Self-cancellation, antisymmetry, cocycle identity, and constant shift invariance
    (∀ {n m : ℕ} (v : Fin n → Fin m → ℝ) (i : Fin n),
      pairwiseDiff v i i = 0) ∧
    (∀ {n m : ℕ} (v : Fin n → Fin m → ℝ) (i j : Fin n),
      pairwiseDiff v j i = -(pairwiseDiff v i j)) ∧
    (∀ {n m : ℕ} (v : Fin n → Fin m → ℝ) (i j k : Fin n),
      pairwiseDiff v i k = pairwiseDiff v i j + pairwiseDiff v j k) ∧
    (∀ {n m : ℕ} (v : Fin n → Fin m → ℝ) (c : Fin m → ℝ) (i j : Fin n),
      pairwiseDiff (fun s r => v s r + c r) i j = pairwiseDiff v i j) ∧
    -- (1b) Exact mean-centering invariance of PCA projection: mu cancels identically
    (∀ {n d p : ℕ} (P : Matrix (Fin d) (Fin p) ℝ) (μ : Fin d → ℝ)
      (x : Fin n → Fin d → ℝ) (i j : Fin n),
      pairwiseDiff (fun s => pcaProject P μ (x s)) i j = pcaPairwiseInput P (x i) (x j) ∧
      pairwiseDiff (fun s => pcaProject P μ (x s)) i j = Pᵀ.mulVec (pairwiseDiff x i j)) ∧
    -- (1c) Zero-sum conservation over every reversal-symmetric pair set
    (∀ {n m : ℕ} (S : Finset (Fin n × Fin n)),
      IsSymmetricPairSet S →
      ∀ (v : Fin n → Fin m → ℝ) (k : Fin m), ∑ e ∈ S, pairwiseDiff v e.1 e.2 k = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m v i; ext k; unfold pairwiseDiff; simp
  · intro n m v i j; ext k; unfold pairwiseDiff; simp
  · intro n m v i j k; ext a; unfold pairwiseDiff; simp
  · intro n m v c i j; ext k; unfold pairwiseDiff; simp
  · intro n d p P μ x i j
    have hEq : pairwiseDiff (fun s => pcaProject P μ (x s)) i j = Pᵀ.mulVec (pairwiseDiff x i j) := by
      ext a
      unfold pairwiseDiff pcaProject
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    exact ⟨hEq, hEq⟩
  · intro n m S hS v k
    exact sum_pairwiseDiff_sym hS v k

/-! ### Suite 2: Ridge Convexity, Normal Equations & Intercept Erratum (`Eqs. eq:lin_map, eq:ridge_obj`) -/

/-- **Suite 2 (`Eqs. eq:lin_map, eq:ridge_obj, eq:compose_operator`)**:
    Strict convexity of the pairwise Ridge objective for `alpha > 0`, exact first-order optimality
    equivalence with the normal equations, global uniqueness of `(W*, b*)`, exact vanishing
    `b* = 0` on reversal-symmetric pair sets (reducing normal equations to `W* (G + alpha I) = C`),
    exact closed-form residual-mean formula for `b*` on general pair sets, and **Verbatim Erratum 1**
    proving via explicit strictly-ordered counterexample `(0, 1)` that `b* != 0` on asymmetric pair
    sets, refuting the unconditioned omission of `b` in `Eq. eq:compose_operator`. -/
theorem solution_ridge_convexity_optimality_and_intercept_erratum :
    -- (2a) Strict convexity for alpha > 0 on every nonempty pair set S
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n)), S.Nonempty →
      ∀ (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α : ℝ}, 0 < α →
      ∀ (W₁ W₂ : Matrix (Fin R) (Fin p) ℝ) (b₁ b₂ : Fin R → ℝ),
        (W₁ ≠ W₂ ∨ b₁ ≠ b₂) →
        ∀ {t : ℝ}, 0 < t → t < 1 →
          ridgeObj S z τ α (t • W₁ + (1 - t) • W₂) (t • b₁ + (1 - t) • b₂) <
            t * ridgeObj S z τ α W₁ b₁ + (1 - t) * ridgeObj S z τ α W₂ b₂) ∧
    -- (2b) Exact first-order optimality equivalence & global uniqueness
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n))
      (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α : ℝ}, 0 ≤ α →
      ∀ (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ),
        IsRidgeMinimizer S z τ α W b ↔ ridgeNormalEq S z τ α W b) ∧
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n)), S.Nonempty →
      ∀ (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α : ℝ}, 0 < α →
      ∀ (W₁ W₂ : Matrix (Fin R) (Fin p) ℝ) (b₁ b₂ : Fin R → ℝ),
        IsRidgeMinimizer S z τ α W₁ b₁ → IsRidgeMinimizer S z τ α W₂ b₂ →
        W₁ = W₂ ∧ b₁ = b₂) ∧
    -- (2c) Symmetric pair set theorem: b* = 0 identically and W* (G + alpha I) = C
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n)), S.Nonempty → IsSymmetricPairSet S →
      ∀ (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α : ℝ)
      (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ),
        ridgeNormalEq S z τ α W b →
        b = 0 ∧ W * (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)) = pairCrossCov S z τ) ∧
    -- (2d) General nonempty pair set: exact residual-mean intercept formula
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n)), S.Nonempty →
      ∀ (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α : ℝ)
      (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ),
        ridgeNormalEq S z τ α W b →
        ∀ r : Fin R,
          b r = (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r -
            W.mulVec (pairwiseDiff z e.1 e.2) r)) / (S.card : ℝ)) ∧
    -- (2e) Verbatim Erratum 1: strictly ordered pair S = {(0, 1)} forces b* = -1 != 0
    (∀ {α : ℝ}, 0 < α →
      let S : Finset (Fin 2 × Fin 2) := {(0, 1)}
      let z : Fin 2 → Fin 1 → ℝ := fun s _ => if s.val = 0 then 0 else 1
      let τ : Fin 2 → Fin 1 → ℝ := fun s _ => if s.val = 0 then 0 else 1
      let Wstar : Matrix (Fin 1) (Fin 1) ℝ := 0
      let bstar : Fin 1 → ℝ := fun _ => -1
      IsRidgeMinimizer S z τ α Wstar bstar ∧ bstar ≠ 0 ∧
        ridgeObj S z τ α Wstar bstar < ridgeObj S z τ α Wstar 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n R p S hS z τ α hα W₁ W₂ b₁ b₂ hne t ht0 ht1
    set Wt := t • W₁ + (1 - t) • W₂
    set bt := t • b₁ + (1 - t) • b₂
    set dW := W₁ - W₂
    set db := b₁ - b₂
    have hW1 : W₁ = Wt + (1 - t) • dW := by
      ext r a; simp [Wt, dW]; ring
    have hb1 : b₁ = bt + (1 - t) • db := by
      ext r; simp [bt, db]; ring
    have hW2 : W₂ = Wt + (-t) • dW := by
      ext r a; simp [Wt, dW]; ring
    have hb2 : b₂ = bt + (-t) • db := by
      ext r; simp [bt, db]; ring
    have hJ1 := ridgeObj_add S z τ α Wt ((1 - t) • dW) bt ((1 - t) • db)
    have hJ2 := ridgeObj_add S z τ α Wt ((-t) • dW) bt ((-t) • db)
    rw [← hW1, ← hb1, ridgeGradInner_smul, ridgeHessQuad_smul] at hJ1
    rw [← hW2, ← hb2, ridgeGradInner_smul, ridgeHessQuad_smul] at hJ2
    have hcomb :
        t * ridgeObj S z τ α W₁ b₁ + (1 - t) * ridgeObj S z τ α W₂ b₂ =
          ridgeObj S z τ α Wt bt + t * (1 - t) * ridgeHessQuad S z α dW db := by
      rw [hJ1, hJ2]; ring
    have hdne : dW ≠ 0 ∨ db ≠ 0 := by
      rcases hne with hW | hb
      · exact Or.inl (sub_ne_zero.mpr hW)
      · exact Or.inr (sub_ne_zero.mpr hb)
    have hQpos : 0 < ridgeHessQuad S z α dW db := ridgeHessQuad_pos hS z hα dW db hdne
    have hcoeff : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    nlinarith
  · intro n R p S z τ α hα W b
    exact isRidgeMinimizer_iff_normalEq S z τ hα W b
  · intro n R p S hS z τ α hα W₁ W₂ b₁ b₂ h1 h2
    have hne1 := (isRidgeMinimizer_iff_normalEq S z τ (le_of_lt hα) W₁ b₁).mp h1
    have hgrad : ridgeGradInner S z τ α W₁ (W₂ - W₁) b₁ (b₂ - b₁) = 0 := by
      unfold ridgeGradInner
      have ha : ∑ r : Fin R,
          (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W₁ b₁ (pairwiseDiff z e.1 e.2) r)) *
            (b₂ - b₁) r = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [hne1.1 r, zero_mul]
      have hb : ∑ r : Fin R, ∑ a : Fin p,
          ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W₁ b₁ (pairwiseDiff z e.1 e.2) r) *
              pairwiseDiff z e.1 e.2 a) - α * W₁ r a) * (W₂ - W₁) r a = 0 :=
        Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => by
          rw [hne1.2 r a, sub_self, zero_mul]
      linarith
    have hadd := ridgeObj_add S z τ α W₁ (W₂ - W₁) b₁ (b₂ - b₁)
    rw [add_sub_cancel, add_sub_cancel, hgrad] at hadd
    have hle := h2 W₁ b₁
    have hQle : ridgeHessQuad S z α (W₂ - W₁) (b₂ - b₁) ≤ 0 := by linarith
    by_contra hdiff
    have hne : W₂ - W₁ ≠ 0 ∨ b₂ - b₁ ≠ 0 := by
      by_cases hW : W₁ = W₂
      · exact Or.inr (sub_ne_zero.mpr (Ne.symm (fun hb => hdiff ⟨hW, hb⟩)))
      · exact Or.inl (sub_ne_zero.mpr (Ne.symm hW))
    have hQpos := ridgeHessQuad_pos hS z hα (W₂ - W₁) (b₂ - b₁) hne
    linarith
  · intro n R p S hS hSym z τ α W b hne
    have hb0 : b = 0 := by
      ext r
      have hr := hne.1 r
      have htau0 : ∑ e ∈ S, pairwiseDiff τ e.1 e.2 r = 0 := sum_pairwiseDiff_sym hSym τ r
      have hW0 : ∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, sum_pairwiseDiff_sym hSym z a, mul_zero]
      have hsplit :
          ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
          (∑ e ∈ S, pairwiseDiff τ e.1 e.2 r) -
          (∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r) - (S.card : ℝ) * b r := by
        unfold linMapPred
        calc
          ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - (W.mulVec (pairwiseDiff z e.1 e.2) r + b r))
              = ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r - b r) := by
                refine Finset.sum_congr rfl fun e _ => ?_; ring
          _ = (∑ e ∈ S, pairwiseDiff τ e.1 e.2 r) -
              (∑ e ∈ S, W.mulVec (pairwiseDiff z e.1 e.2) r) - (∑ _e ∈ S, b r) := by
                rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsplit, htau0, hW0] at hr
      have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
      have hmul0 : (S.card : ℝ) * b r = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left hcard
    refine ⟨hb0, ?_⟩
    subst hb0
    exact (ridgeNormalEq_zero_b_iff_matrix S z τ α W).mp hne.2
  · intro n R p S hS z τ α W b hne r
    have hr := hne.1 r
    have hsplit :
        ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
        (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r)) -
          (S.card : ℝ) * b r := by
      unfold linMapPred
      calc
        ∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - (W.mulVec (pairwiseDiff z e.1 e.2) r + b r))
            = ∑ e ∈ S, ((pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r) - b r) := by
              refine Finset.sum_congr rfl fun e _ => ?_; ring
        _ = (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r)) -
            (∑ _e ∈ S, b r) := Finset.sum_sub_distrib _ _
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit] at hr
    have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
    field_simp [hcard]
    linarith
  · intro α hα
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · rw [isRidgeMinimizer_iff_normalEq _ _ _ (le_of_lt hα)]
      constructor
      · intro r
        fin_cases r
        simp [pairwiseDiff, linMapPred]
      · intro r a
        fin_cases r; fin_cases a
        simp [pairwiseDiff, linMapPred]
    · intro h
      have h0 := congrFun h 0
      norm_num at h0
    · unfold ridgeObj sqNorm frobNormSq pairwiseDiff linMapPred
      simp

/-! ### Suite 3: Closed-Form Ridge, Frobenius Shrinkage, Orthogonal Invariance & Spectral Bounds -/

/-- **Suite 3 (`Eqs. eq:ridge_obj, eq:theta_operator`)**:
    Strict positive-definiteness and nonsingularity of `G + alpha I`, exact closed-form matrix
    solution `W*(alpha) = C (G + alpha I)^{-1}` solving the normal equations and minimizing
    `ridgeObj` on symmetric pair sets, monotonic & strict Frobenius norm shrinkage as `alpha > 0`
    increases, universal Frobenius energy bound, exact SVD/spectral closed-form and AM-GM bound
    `|sigma / (sigma^2 + alpha)| <= 1 / (2 sqrt(alpha))`, exact orthogonal invariance of the
    composed operator `Theta = W P^T` and Ridge objective under any orthogonal rotation `Q` of the
    PCA subspace, and exact orthonormal PCA back-projection Frobenius isometry `||W P^T||_F = ||W||_F`. -/
theorem solution_ridge_closed_form_shrinkage_and_orthogonal_invariance :
    -- (3a) Strict positive-definiteness & invertibility of G + alpha I for alpha > 0
    (∀ {n p : ℕ} (S : Finset (Fin n × Fin n)) (z : Fin n → Fin p → ℝ) {α : ℝ}, 0 < α →
      (∀ v : Fin p → ℝ,
        α * sqNorm v ≤ v ⬝ᵥ (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)).mulVec v) ∧
      IsUnit (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)).det) ∧
    -- (3b) Closed-form matrix estimator solves normal eqs & globally minimizes on symmetric S
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n)), IsSymmetricPairSet S →
      ∀ (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α : ℝ}, 0 < α →
      ridgeClosedForm S z τ α * (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)) =
        pairCrossCov S z τ ∧
      IsRidgeMinimizer S z τ α (ridgeClosedForm S z τ α) 0) ∧
    -- (3c) Monotonic & strict Frobenius norm shrinkage in alpha > 0
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n))
      (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α₁ α₂ : ℝ},
      0 < α₁ → α₁ < α₂ →
      ∀ (W₁ W₂ : Matrix (Fin R) (Fin p) ℝ) (b₁ b₂ : Fin R → ℝ),
        IsRidgeMinimizer S z τ α₁ W₁ b₁ → IsRidgeMinimizer S z τ α₂ W₂ b₂ →
        frobNormSq W₂ ≤ frobNormSq W₁ ∧
        (S.Nonempty → W₁ ≠ 0 → frobNormSq W₂ < frobNormSq W₁)) ∧
    -- (3d) Universal Frobenius energy bound ||W*||_F^2 <= (1/alpha) sum ||Delta tau_e||_2^2
    (∀ {n R p : ℕ} (S : Finset (Fin n × Fin n))
      (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) {α : ℝ}, 0 < α →
      ∀ (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ),
        IsRidgeMinimizer S z τ α W b →
        frobNormSq W ≤ (∑ e ∈ S, sqNorm (pairwiseDiff τ e.1 e.2)) / α) ∧
    -- (3e) SVD/spectral closed-form & AM-GM bound |sigma / (sigma^2 + alpha)| <= 1 / (2 sqrt alpha)
    (∀ {σ α : ℝ}, 0 < α →
      |svdShrinkage σ α| ≤ 1 / (2 * Real.sqrt α)) ∧
    (∀ {σ α₁ α₂ : ℝ}, σ ≠ 0 → 0 < α₁ → α₁ < α₂ →
      |svdShrinkage σ α₂| < |svdShrinkage σ α₁|) ∧
    (∀ {R p : ℕ} (σ : Fin p → ℝ) (U : Matrix (Fin R) (Fin p) ℝ) {α : ℝ}, 0 < α →
      svdRidgeMatrix σ U α *
        (Matrix.diagonal (fun j => (σ j) ^ 2) + α • (1 : Matrix (Fin p) (Fin p) ℝ)) =
        Matrix.of fun r j => σ j * U r j) ∧
    -- (3f) Orthogonal PCA subspace invariance of Theta = W P^T, objective, and Frobenius isometry
    (∀ {n R p d : ℕ} (S : Finset (Fin n × Fin n))
      (z : Fin n → Fin p → ℝ) (τ : Fin n → Fin R → ℝ) (α : ℝ)
      (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ)
      (P : Matrix (Fin d) (Fin p) ℝ) (Q : Matrix (Fin p) (Fin p) ℝ),
      IsOrthogonalMatrix Q →
      effectiveOp (W * Q) (P * Q) = effectiveOp W P ∧
      frobNormSq (W * Q) = frobNormSq W ∧
      ridgeObj S (fun s => Qᵀ.mulVec (z s)) τ α (W * Q) b = ridgeObj S z τ α W b) ∧
    (∀ {R p d : ℕ} (W : Matrix (Fin R) (Fin p) ℝ) (P : Matrix (Fin d) (Fin p) ℝ),
      Pᵀ * P = 1 → frobNormSq (effectiveOp W P) = frobNormSq W) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n p S z α hα
    refine ⟨?_, pairGram_add_alpha_isUnit_det S z hα⟩
    intro v
    rw [pairGram_add_alpha_posdef S z α v]
    have hnn : 0 ≤ ∑ e ∈ S, (vecDot (pairwiseDiff z e.1 e.2) v) ^ 2 :=
      Finset.sum_nonneg fun e _ => sq_nonneg _
    linarith
  · intro n R p S hSym z τ α hα
    have hdet := pairGram_add_alpha_isUnit_det S z hα
    have hmat : ridgeClosedForm S z τ α *
        (pairGram S z + α • (1 : Matrix (Fin p) (Fin p) ℝ)) = pairCrossCov S z τ := by
      unfold ridgeClosedForm
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
    refine ⟨hmat, ?_⟩
    rw [isRidgeMinimizer_iff_normalEq S z τ (le_of_lt hα)]
    refine ⟨?_, (ridgeNormalEq_zero_b_iff_matrix S z τ α (ridgeClosedForm S z τ α)).mpr hmat⟩
    intro r
    unfold linMapPred
    simp only [Pi.zero_apply, add_zero]
    rw [Finset.sum_sub_distrib, sum_pairwiseDiff_sym hSym τ r, zero_sub]
    have hW0 : ∑ e ∈ S, (ridgeClosedForm S z τ α).mulVec (pairwiseDiff z e.1 e.2) r = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, sum_pairwiseDiff_sym hSym z a, mul_zero]
    rw [hW0, neg_zero]
  · intro n R p S z τ α₁ α₂ hα1 hα12 W₁ W₂ b₁ b₂ h1 h2
    have hle1 := h1 W₂ b₂
    have hle2 := h2 W₁ b₁
    unfold ridgeObj at hle1 hle2
    have hdiff : (α₂ - α₁) * frobNormSq W₂ ≤ (α₂ - α₁) * frobNormSq W₁ := by linarith
    have hle : frobNormSq W₂ ≤ frobNormSq W₁ := by nlinarith
    refine ⟨hle, ?_⟩
    intro hS hW1_ne
    by_contra hnotlt
    have heq : frobNormSq W₂ = frobNormSq W₁ := le_antisymm hle (not_lt.mp hnotlt)
    have hne1 := (isRidgeMinimizer_iff_normalEq S z τ (le_of_lt hα1) W₁ b₁).mp h1
    have hne2 := (isRidgeMinimizer_iff_normalEq S z τ (by linarith) W₂ b₂).mp h2
    have hsame : W₂ = W₁ ∧ b₂ = b₁ := by
      have hgrad1 : ridgeGradInner S z τ α₁ W₁ (W₂ - W₁) b₁ (b₂ - b₁) = 0 := by
        unfold ridgeGradInner
        have ha : ∑ r : Fin R,
            (∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W₁ b₁ (pairwiseDiff z e.1 e.2) r)) *
              (b₂ - b₁) r = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hne1.1 r, zero_mul]
        have hb : ∑ r : Fin R, ∑ a : Fin p,
            ((∑ e ∈ S, (pairwiseDiff τ e.1 e.2 r - linMapPred W₁ b₁ (pairwiseDiff z e.1 e.2) r) *
                pairwiseDiff z e.1 e.2 a) - α₁ * W₁ r a) * (W₂ - W₁) r a = 0 :=
          Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun a _ => by
            rw [hne1.2 r a, sub_self, zero_mul]
        linarith
      have hadd1 := ridgeObj_add S z τ α₁ W₁ (W₂ - W₁) b₁ (b₂ - b₁)
      rw [add_sub_cancel, add_sub_cancel, hgrad1] at hadd1
      have hQ0 : ridgeHessQuad S z α₁ (W₂ - W₁) (b₂ - b₁) ≤ 0 := by
        unfold ridgeObj at hadd1
        rw [heq] at hle2 hadd1
        linarith
      by_contra hdiff'
      have hne' : W₂ - W₁ ≠ 0 ∨ b₂ - b₁ ≠ 0 := by
        by_cases hW : W₂ = W₁
        · exact Or.inr (sub_ne_zero.mpr (fun hb => hdiff' ⟨hW, hb⟩))
        · exact Or.inl (sub_ne_zero.mpr hW)
      have hQpos := ridgeHessQuad_pos hS z hα1 (W₂ - W₁) (b₂ - b₁) hne'
      linarith
    rcases hsame with ⟨hW21, hb21⟩
    rw [hW21, hb21] at hne2
    have hW1_zero : W₁ = 0 := by
      ext r a
      have e1 := hne1.2 r a
      have e2 := hne2.2 r a
      have hmul : (α₂ - α₁) * W₁ r a = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (by linarith)
    exact hW1_ne hW1_zero
  · intro n R p S z τ α hα W b hmin
    have hle := hmin 0 0
    unfold ridgeObj at hle
    have hzero : frobNormSq (0 : Matrix (Fin R) (Fin p) ℝ) = 0 := by
      unfold frobNormSq; simp
    have hlin0 : ∀ e : Fin n × Fin n,
        (fun r => pairwiseDiff τ e.1 e.2 r -
          linMapPred (0 : Matrix (Fin R) (Fin p) ℝ) 0 (pairwiseDiff z e.1 e.2) r) =
        pairwiseDiff τ e.1 e.2 := by
      intro e; ext r; unfold linMapPred; simp
    simp only [hzero, mul_zero, add_zero, hlin0] at hle
    have hdata_nn : 0 ≤ ∑ e ∈ S, sqNorm (fun r => pairwiseDiff τ e.1 e.2 r -
        linMapPred W b (pairwiseDiff z e.1 e.2) r) :=
      Finset.sum_nonneg fun e _ => sqNorm_nonneg _
    rw [le_div_iff₀ hα]
    linarith
  · intro σ α hα
    unfold svdShrinkage
    have hden_pos : 0 < σ ^ 2 + α := by positivity
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    rw [abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos (by positivity)]
    have hsq_nonneg : 0 ≤ (|σ| - Real.sqrt α) ^ 2 := sq_nonneg _
    have hsq_abs : |σ| ^ 2 = σ ^ 2 := sq_abs σ
    have hsq_rt : (Real.sqrt α) ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
    nlinarith
  · intro σ α₁ α₂ hσ hα1 hα12
    unfold svdShrinkage
    have hden1 : 0 < σ ^ 2 + α₁ := by positivity
    have hden2 : 0 < σ ^ 2 + α₂ := by linarith [sq_nonneg σ]
    rw [abs_div, abs_div, abs_of_pos hden1, abs_of_pos hden2]
    exact div_lt_div_of_pos_left (abs_pos.mpr hσ) hden1 (by linarith)
  · intro R p σ U α hα
    ext r j
    simp only [svdRidgeMatrix, svdShrinkage, Matrix.mul_apply, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have hden : (σ j) ^ 2 + α ≠ 0 := ne_of_gt (by linarith [sq_nonneg (σ j)])
      simp only [ite_true, mul_one]
      field_simp [hden]
    · intro k _ hkj
      simp [hkj]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  · intro n R p d S z τ α W b P Q hQ
    have hTheta : effectiveOp (W * Q) (P * Q) = effectiveOp W P := by
      unfold effectiveOp
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ Pᵀ, hQ.1, Matrix.one_mul]
    have hFrob : frobNormSq (W * Q) = frobNormSq W := by
      rw [frobNormSq_eq_trace, frobNormSq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc Q Qᵀ Wᵀ, hQ.1, Matrix.one_mul]
    have hObj : ridgeObj S (fun s => Qᵀ.mulVec (z s)) τ α (W * Q) b = ridgeObj S z τ α W b := by
      unfold ridgeObj
      rw [hFrob]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      have hpred : (W * Q).mulVec (pairwiseDiff (fun s => Qᵀ.mulVec (z s)) e.1 e.2) =
          W.mulVec (pairwiseDiff z e.1 e.2) := by
        have hdiff : pairwiseDiff (fun s => Qᵀ.mulVec (z s)) e.1 e.2 =
            Qᵀ.mulVec (pairwiseDiff z e.1 e.2) := by
          ext a
          unfold pairwiseDiff
          simp only [Matrix.mulVec, dotProduct]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
        rw [hdiff, Matrix.mulVec_mulVec, Matrix.mul_assoc, hQ.1, Matrix.mul_one]
      congr 1
      ext r
      unfold linMapPred
      rw [hpred]
    exact ⟨hTheta, hFrob, hObj⟩
  · intro R p d W P hP
    rw [frobNormSq_eq_trace, frobNormSq_eq_trace]
    unfold effectiveOp
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Pᵀ P Wᵀ, hP, Matrix.one_mul]

/-! ### Suite 4: Edge-Level L1 Attribution, Norm Sandwiches & Erratum 4 Partition -/

/-- **Suite 4 (`Eq. eq:edge_importance`)**:
    Non-negativity and null-column characterization of `Imp(k) = ||Theta_{.,k}||_1`, absolute
    scaling homogeneity, triangle subadditivity, exact Cauchy-Schwarz L2-L1 sandwich
    `||Theta_{.,k}||_2 <= Imp(k) <= sqrt(R) ||Theta_{.,k}||_2`, exact sum conservation with
    entrywise L1 norm and Frobenius sandwich, and **Verbatim Erratum 4** (block-partition
    conservation identity separating edge columns `Fin E` from omitted node-feature columns `Fin M`). -/
theorem solution_edge_attribution_norm_bounds_and_partition :
    -- (4a) Non-negativity and null-column characterization
    (∀ {R d : ℕ} (Θ : Matrix (Fin R) (Fin d) ℝ) (k : Fin d),
      0 ≤ edgeImportance Θ k ∧ (edgeImportance Θ k = 0 ↔ ∀ r : Fin R, Θ r k = 0)) ∧
    -- (4b) Scaling homogeneity and subadditivity
    (∀ {R d : ℕ} (c : ℝ) (Θ : Matrix (Fin R) (Fin d) ℝ) (k : Fin d),
      edgeImportance (c • Θ) k = |c| * edgeImportance Θ k) ∧
    (∀ {R d : ℕ} (Θ₁ Θ₂ : Matrix (Fin R) (Fin d) ℝ) (k : Fin d),
      edgeImportance (Θ₁ + Θ₂) k ≤ edgeImportance Θ₁ k + edgeImportance Θ₂ k) ∧
    -- (4c) Exact Cauchy-Schwarz L2-L1 sandwich (squared and sqrt forms)
    (∀ {R d : ℕ} (Θ : Matrix (Fin R) (Fin d) ℝ) (k : Fin d),
      colL2Sq Θ k ≤ (edgeImportance Θ k) ^ 2 ∧
      (edgeImportance Θ k) ^ 2 ≤ (R : ℝ) * colL2Sq Θ k ∧
      Real.sqrt (colL2Sq Θ k) ≤ edgeImportance Θ k ∧
      edgeImportance Θ k ≤ Real.sqrt (R : ℝ) * Real.sqrt (colL2Sq Θ k)) ∧
    -- (4d) Sum conservation and global Frobenius sandwich
    (∀ {R d : ℕ} (Θ : Matrix (Fin R) (Fin d) ℝ),
      (∑ k : Fin d, edgeImportance Θ k = entrywiseL1 Θ) ∧
      frobNormSq Θ ≤ (entrywiseL1 Θ) ^ 2 ∧
      (entrywiseL1 Θ) ^ 2 ≤ ((R * d : ℕ) : ℝ) * frobNormSq Θ) ∧
    -- (4e) Verbatim Erratum 4: block-partition gap between edge and node feature columns
    (∀ {R E M : ℕ} (Θ : Matrix (Fin R) (Fin (E + M)) ℝ),
      entrywiseL1 Θ =
        (∑ k : Fin E, edgeImportance Θ (Fin.castAdd M k)) +
        (∑ m : Fin M, edgeImportance Θ (Fin.natAdd E m)) ∧
      ((∃ (r : Fin R) (m : Fin M), Θ r (Fin.natAdd E m) ≠ 0) →
        ∑ k : Fin E, edgeImportance Θ (Fin.castAdd M k) < entrywiseL1 Θ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R d Θ k
    refine ⟨Finset.sum_nonneg fun r _ => abs_nonneg (Θ r k), ?_⟩
    unfold edgeImportance
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun r _ => abs_nonneg (Θ r k))]
    constructor
    · intro h r; exact abs_eq_zero.mp (h r (Finset.mem_univ r))
    · intro h r _; simp [h r]
  · intro R d c Θ k
    unfold edgeImportance
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [abs_mul]
  · intro R d Θ₁ Θ₂ k
    unfold edgeImportance
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    exact abs_add_le (Θ₁ r k) (Θ₂ r k)
  · intro R d Θ k
    have hnn_imp : 0 ≤ edgeImportance Θ k := Finset.sum_nonneg fun r _ => abs_nonneg (Θ r k)
    have hnn_l2 : 0 ≤ colL2Sq Θ k := Finset.sum_nonneg fun r _ => sq_nonneg (Θ r k)
    have hlow : colL2Sq Θ k ≤ (edgeImportance Θ k) ^ 2 := by
      unfold colL2Sq edgeImportance
      have h1 := sum_sq_le_sq_sum_of_nonneg Finset.univ (fun r : Fin R => |Θ r k|)
        (fun r _ => abs_nonneg _)
      simpa only [sq_abs] using h1
    have hhigh : (edgeImportance Θ k) ^ 2 ≤ (R : ℝ) * colL2Sq Θ k := by
      unfold colL2Sq edgeImportance
      have h1 := sq_sum_le_card_mul_sum_sq_finset Finset.univ (fun r : Fin R => |Θ r k|)
      simpa only [Finset.card_univ, Fintype.card_fin, sq_abs] using h1
    have hrt_low : Real.sqrt (colL2Sq Θ k) ≤ edgeImportance Θ k := by
      rw [← Real.sqrt_sq hnn_imp]
      exact Real.sqrt_le_sqrt hlow
    have hrt_high : edgeImportance Θ k ≤ Real.sqrt (R : ℝ) * Real.sqrt (colL2Sq Θ k) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg R), ← Real.sqrt_sq hnn_imp]
      exact Real.sqrt_le_sqrt hhigh
    exact ⟨hlow, hhigh, hrt_low, hrt_high⟩
  · intro R d Θ
    have hsum : ∑ k : Fin d, edgeImportance Θ k = entrywiseL1 Θ := by
      unfold edgeImportance entrywiseL1
      exact Finset.sum_comm
    have hfrob_eq : frobNormSq Θ = ∑ p : Fin R × Fin d, (|Θ p.1 p.2|) ^ 2 := by
      unfold frobNormSq
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ => (sq_abs (Θ p.1 p.2)).symm
    have hl1_eq : entrywiseL1 Θ = ∑ p : Fin R × Fin d, |Θ p.1 p.2| := by
      unfold entrywiseL1
      rw [← Fintype.sum_prod_type']
    have hlow : frobNormSq Θ ≤ (entrywiseL1 Θ) ^ 2 := by
      rw [hfrob_eq, hl1_eq]
      exact sum_sq_le_sq_sum_of_nonneg Finset.univ (fun p : Fin R × Fin d => |Θ p.1 p.2|)
        (fun p _ => abs_nonneg _)
    have hhigh : (entrywiseL1 Θ) ^ 2 ≤ ((R * d : ℕ) : ℝ) * frobNormSq Θ := by
      rw [hfrob_eq, hl1_eq]
      have h1 := sq_sum_le_card_mul_sum_sq_finset Finset.univ (fun p : Fin R × Fin d => |Θ p.1 p.2|)
      simpa only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] using h1
    exact ⟨hsum, hlow, hhigh⟩
  · intro R E M Θ
    have hpart : entrywiseL1 Θ =
        (∑ k : Fin E, edgeImportance Θ (Fin.castAdd M k)) +
        (∑ m : Fin M, edgeImportance Θ (Fin.natAdd E m)) := by
      have hsum : entrywiseL1 Θ = ∑ k : Fin (E + M), edgeImportance Θ k := by
        unfold edgeImportance entrywiseL1; exact Finset.sum_comm
      rw [hsum, Fin.sum_univ_add]
    refine ⟨hpart, ?_⟩
    rintro ⟨r0, m0, hne⟩
    have hpos_m : 0 < edgeImportance Θ (Fin.natAdd E m0) := by
      have hle : |Θ r0 (Fin.natAdd E m0)| ≤ edgeImportance Θ (Fin.natAdd E m0) :=
        Finset.single_le_sum (fun r _ => abs_nonneg (Θ r (Fin.natAdd E m0))) (Finset.mem_univ r0)
      linarith [abs_pos.mpr hne]
    have hpos_node : 0 < ∑ m : Fin M, edgeImportance Θ (Fin.natAdd E m) := by
      have hle : edgeImportance Θ (Fin.natAdd E m0) ≤
          ∑ m : Fin M, edgeImportance Θ (Fin.natAdd E m) :=
        Finset.single_le_sum (f := fun m : Fin M => edgeImportance Θ (Fin.natAdd E m))
          (fun m _ => Finset.sum_nonneg fun r _ => abs_nonneg _)
          (Finset.mem_univ m0)
      linarith
    linarith

/-! ### Suite 5: Connectome Hub Handshaking Lemma, Normalized Centrality & Stage Bounds -/

/-- **Suite 5 (`Eqs. eq:hub_norm, eq:stage_edge_importance`)**:
    Exact undirected simple connectome combinatorics (`2 |E| = R (R - 1)` and uniform ROI degree
    `|E(r)| = R - 1`), exact weighted **connectome handshaking lemma**
    `sum_r Hub(r) = 2 sum_{e in E} Imp(e)`, normalized hub centrality bounds `0 <= Hub_tilde(r) <= 1`
    with maximizer achieving `1`, positive scaling invariance and rank preservation of `Hub_tilde`,
    stage-dependent monotonicity and reverse-triangle Lipschitz bounds on edge/hub differences,
    and multi-hop Braak pathway additivity and total-mass bound. -/
theorem solution_hub_handshaking_centrality_and_stage_operator :
    -- (5a) Exact simple-connectome edge count and uniform ROI degree
    (∀ R : ℕ, 2 * (undirectedEdges R).card = R * (R - 1)) ∧
    (∀ (R : ℕ) (r : Fin R), (incidentEdges R r).card = R - 1) ∧
    -- (5b) Exact weighted connectome handshaking lemma
    (∀ (R : ℕ) (imp : Fin R × Fin R → ℝ),
      ∑ r : Fin R, hubScore R imp r = 2 * ∑ e ∈ undirectedEdges R, imp e) ∧
    -- (5c) Normalized hub centrality bounds, maximizer = 1, scaling invariance & rank preservation
    (∀ (R : ℕ) (hR : 0 < R) (imp : Fin R × Fin R → ℝ),
      (∀ e ∈ undirectedEdges R, 0 ≤ imp e) →
      0 < maxHubScore R hR imp →
      (∀ r : Fin R, 0 ≤ normHubScore R hR imp r ∧ normHubScore R hR imp r ≤ 1) ∧
      (∃ rStar : Fin R, normHubScore R hR imp rStar = 1) ∧
      (∀ {c : ℝ}, 0 < c → ∀ r : Fin R,
        normHubScore R hR (fun e => c * imp e) r = normHubScore R hR imp r) ∧
      (∀ r₁ r₂ : Fin R,
        hubScore R imp r₁ ≤ hubScore R imp r₂ ↔
          normHubScore R hR imp r₁ ≤ normHubScore R hR imp r₂)) ∧
    -- (5d) Stage-dependent monotonicity, reverse-triangle Lipschitz & multi-hop pathway bounds
    (∀ (R : ℕ) (imp₁ imp₂ : Fin R × Fin R → ℝ),
      (∀ e ∈ undirectedEdges R, imp₁ e ≤ imp₂ e) →
      ∀ r : Fin R, hubScore R imp₁ r ≤ hubScore R imp₂ r) ∧
    (∀ {R d : ℕ} (Θ₁ Θ₂ : Matrix (Fin R) (Fin d) ℝ) (k : Fin d),
      |edgeImportance Θ₁ k - edgeImportance Θ₂ k| ≤ edgeImportance (Θ₁ - Θ₂) k) ∧
    (∀ (R : ℕ) (imp₁ imp₂ : Fin R × Fin R → ℝ) (r : Fin R),
      |hubScore R imp₁ r - hubScore R imp₂ r| ≤ hubScore R (fun e => |imp₁ e - imp₂ e|) r) ∧
    (∀ (R : ℕ) (imp : Fin R × Fin R → ℝ) (P₁ P₂ : Finset (Fin R × Fin R)),
      Disjoint P₁ P₂ → pathScore imp (P₁ ∪ P₂) = pathScore imp P₁ + pathScore imp P₂) ∧
    (∀ (R : ℕ) (imp : Fin R × Fin R → ℝ) (P : Finset (Fin R × Fin R)),
      P ⊆ undirectedEdges R → (∀ e ∈ undirectedEdges R, 0 ≤ imp e) →
      pathScore imp P ≤ (∑ r : Fin R, hubScore R imp r) / 2) := by
  have hHandshake : ∀ (R : ℕ) (imp : Fin R × Fin R → ℝ),
      ∑ r : Fin R, hubScore R imp r = 2 * ∑ e ∈ undirectedEdges R, imp e := by
    intro R imp
    have hr : ∀ r : Fin R,
        hubScore R imp r = ∑ e ∈ undirectedEdges R, if e.1 = r ∨ e.2 = r then imp e else 0 := by
      intro r
      unfold hubScore incidentEdges
      rw [Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he).2
    have hne : e.1 ≠ e.2 := fun h => by simp [h] at hlt
    have hfilt : (Finset.univ.filter fun r : Fin R => e.1 = r ∨ e.2 = r) = {e.1, e.2} := by
      ext r; simp [eq_comm]
    rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
    ring
  refine ⟨?_, ?_, hHandshake, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    set Slt := undirectedEdges R
    set Seq := (Finset.univ : Finset (Fin R × Fin R)).filter fun e => e.1 = e.2
    set Sgt := (Finset.univ : Finset (Fin R × Fin R)).filter fun e => e.2.val < e.1.val
    have hcard_eq : Seq.card = R := by
      have hbij : Seq.card = (Finset.univ : Finset (Fin R)).card := by
        refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro e1 he1 e2 he2 h
          have h1 : e1.1 = e1.2 := (Finset.mem_filter.mp he1).2
          have h2 : e2.1 = e2.2 := (Finset.mem_filter.mp he2).2
          exact Prod.ext h (by rw [← h1, ← h2, h])
        · intro r _
          exact ⟨(r, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      simpa using hbij
    have hcard_gt : Sgt.card = Slt.card := by
      refine Finset.card_bij (fun e _ => e.swap) ?_ ?_ ?_
      · intro e he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩
      · intro e1 _ e2 _ h; exact Prod.swap_injective h
      · intro e he
        exact ⟨e.swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩,
          Prod.swap_swap e⟩
    have hunion : Slt ∪ Seq ∪ Sgt = Finset.univ := by
      ext e
      simp only [Slt, Seq, Sgt, undirectedEdges, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy e.1.val e.2.val with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Fin.ext h))
      · exact Or.inr h
    have hd1 : Disjoint Slt Seq := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp h1).2
      have heq : e.1 = e.2 := (Finset.mem_filter.mp h2).2
      simp [heq] at hlt
    have hd2 : Disjoint (Slt ∪ Seq) Sgt := by
      rw [Finset.disjoint_left]
      intro e h12 h3
      have hgt : e.2.val < e.1.val := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Nat.lt_asymm (Finset.mem_filter.mp h1).2 hgt
      · have heq : e.1 = e.2 := (Finset.mem_filter.mp h2).2
        simp [heq] at hgt
    have htot : (Finset.univ : Finset (Fin R × Fin R)).card = Slt.card + Seq.card + Sgt.card := by
      rw [← hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have huniv_card : (Finset.univ : Finset (Fin R × Fin R)).card = R * R := by
      simp [Fintype.card_prod]
    rw [huniv_card, hcard_eq, hcard_gt] at htot
    cases R with
    | zero =>
      simp only [Nat.zero_sub, mul_zero, add_zero] at htot ⊢
      omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hk : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      omega
  · intro R r
    have hbij : (incidentEdges R r).card = ((Finset.univ : Finset (Fin R)).erase r).card := by
      refine Finset.card_bij (fun e _ => if e.1 = r then e.2 else e.1) ?_ ?_ ?_
      · intro e he
        have he' := Finset.mem_filter.mp he
        have hlt : e.1.val < e.2.val := (Finset.mem_filter.mp he'.1).2
        have hne : e.1 ≠ e.2 := fun h => by simp [h] at hlt
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        split_ifs with h1
        · subst h1; exact hne.symm
        · exact h1
      · intro e1 he1 e2 he2 h
        have h1' := Finset.mem_filter.mp he1
        have h2' := Finset.mem_filter.mp he2
        have hlt1 : e1.1.val < e1.2.val := (Finset.mem_filter.mp h1'.1).2
        have hlt2 : e2.1.val < e2.2.val := (Finset.mem_filter.mp h2'.1).2
        rcases h1'.2 with h1a | h1b <;> rcases h2'.2 with h2a | h2b
        · simp only [h1a, h2a, ↓reduceIte] at h
          exact Prod.ext (by rw [h1a, h2a]) h
        · have hne2 : e2.1 ≠ r := fun hc => by simp [hc, h2b] at hlt2
          simp only [h1a, hne2, ↓reduceIte] at h
          exfalso
          have : e1.2.val < r.val := by simpa [h, h2b] using hlt2
          have : r.val < e1.2.val := by simpa [h1a] using hlt1
          omega
        · have hne1 : e1.1 ≠ r := fun hc => by simp [hc, h1b] at hlt1
          simp only [hne1, h2a, ↓reduceIte] at h
          exfalso
          have : e1.1.val < r.val := by simpa [h1b] using hlt1
          have : r.val < e1.1.val := by simpa [h, h2a] using hlt2
          omega
        · have hne1 : e1.1 ≠ r := fun hc => by simp [hc, h1b] at hlt1
          have hne2 : e2.1 ≠ r := fun hc => by simp [hc, h2b] at hlt2
          simp only [hne1, hne2, ↓reduceIte] at h
          exact Prod.ext h (by rw [h1b, h2b])
      · intro u hu
        have hne : u ≠ r := (Finset.mem_erase.mp hu).1
        rcases lt_trichotomy r.val u.val with hlt | heq | hgt
        · refine ⟨(r, u), ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inl rfl⟩
          · simp
        · exact absurd (Fin.ext heq.symm) hne
        · refine ⟨(u, r), ?_, ?_⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Or.inr rfl⟩
          · simp [hne]
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]
  · intro R hR imp himp hmax_pos
    have hhub_nn : ∀ r : Fin R, 0 ≤ hubScore R imp r := fun r =>
      Finset.sum_nonneg fun e he => himp e (Finset.mem_filter.mp he).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r
      unfold normHubScore
      refine ⟨div_nonneg (hhub_nn r) (le_of_lt hmax_pos), ?_⟩
      rw [div_le_one hmax_pos]
      exact Finset.le_sup' (f := hubScore R imp) (Finset.mem_univ r)
    · obtain ⟨rStar, _, hrStar⟩ :=
        Finset.exists_mem_eq_sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (hubScore R imp)
      change maxHubScore R hR imp = hubScore R imp rStar at hrStar
      refine ⟨rStar, ?_⟩
      unfold normHubScore
      rw [← hrStar, div_self (ne_of_gt hmax_pos)]
    · intro c hc r
      have hhub_c : ∀ r' : Fin R, hubScore R (fun e => c * imp e) r' = c * hubScore R imp r' := by
        intro r'; unfold hubScore; rw [← Finset.mul_sum]
      have hmax_c : maxHubScore R hR (fun e => c * imp e) = c * maxHubScore R hR imp := by
        unfold maxHubScore
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun r' _ => ?_
          rw [hhub_c r']
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup' (f := hubScore R imp) (Finset.mem_univ r')) (le_of_lt hc)
        · obtain ⟨rStar, _, hrStar⟩ :=
            Finset.exists_mem_eq_sup' ⟨⟨0, hR⟩, Finset.mem_univ _⟩ (hubScore R imp)
          rw [hrStar, ← hhub_c rStar]
          exact Finset.le_sup' (f := hubScore R (fun e => c * imp e)) (Finset.mem_univ rStar)
      unfold normHubScore
      rw [hhub_c r, hmax_c, mul_div_mul_left _ _ (ne_of_gt hc)]
    · intro r₁ r₂
      unfold normHubScore
      exact (div_le_div_iff_of_pos_right hmax_pos).symm
  · intro R imp₁ imp₂ hle r
    unfold hubScore
    exact Finset.sum_le_sum fun e he => hle e (Finset.mem_filter.mp he).1
  · intro R d Θ₁ Θ₂ k
    unfold edgeImportance
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ r : Fin R, (|Θ₁ r k| - |Θ₂ r k|)|
          ≤ ∑ r : Fin R, |(|Θ₁ r k| - |Θ₂ r k|)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : Fin R, |Θ₁ r k - Θ₂ r k| :=
          Finset.sum_le_sum fun r _ => abs_abs_sub_abs_le_abs_sub (Θ₁ r k) (Θ₂ r k)
  · intro R imp₁ imp₂ r
    unfold hubScore
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  · intro R imp P₁ P₂ hd
    unfold pathScore
    exact Finset.sum_union hd
  · intro R imp P hsub hnn
    rw [hHandshake R imp]
    have hle : ∑ e ∈ P, imp e ≤ ∑ e ∈ undirectedEdges R, imp e :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ => hnn e he
    unfold pathScore
    linarith

/-! ### Suite 6: Validation Score Invariances, Pairwise-Subject Equivalence & Cross-Stage Absorption -/

/-- **Suite 6 (`Eq. eq:val_score`, `Sections 2.2-2.3`)**:
    Spatial Pearson correlation Cauchy-Schwarz bounds `[-1, 1]`, validation score bounds, exact
    invariance under positive scaling `a > 0`, uniform shift `c`, and simultaneous pair reversal
    `(-u, -v)` (justifying single-orientation unordered evaluation), exact **pairwise-to-subject
    centered Ridge equivalence** on `allOrderedPairs N` with effective penalty `alpha / (2 N)`
    (explaining `alpha = 10^7`), and exact **bipartite cross-stage decomposition** proving that
    free intercept `b` on directed `A x B` absorbs 100% of the between-group mean shift whereas
    symmetrized `(A x B) union (B x A)` forces `b* = 0` and preserves it with weight `2 n_A n_B`. -/
theorem solution_validation_score_invariance_and_pairwise_subject_equivalence :
    -- (6a) Spatial Pearson correlation Cauchy-Schwarz bounds in [-1, 1]
    (∀ {R : ℕ} (u v : Fin R → ℝ),
      0 < sqNorm (centeredVec u) → 0 < sqNorm (centeredVec v) →
      -1 ≤ pearsonCorr u v ∧ pearsonCorr u v ≤ 1) ∧
    -- (6b) Validation score bounds in [-1, 1]
    (∀ {n R : ℕ} (Pval : Finset (Fin n × Fin n)), Pval.Nonempty →
      ∀ (pred obs : Fin n × Fin n → Fin R → ℝ),
        (∀ e ∈ Pval, 0 < sqNorm (centeredVec (pred e)) ∧ 0 < sqNorm (centeredVec (obs e))) →
        -1 ≤ valScore Pval pred obs ∧ valScore Pval pred obs ≤ 1) ∧
    -- (6c) Positive scaling & uniform shift invariance of pearsonCorr and valScore
    (∀ {R : ℕ}, 0 < R → ∀ {a : ℝ}, 0 < a → ∀ (c : ℝ) (u v : Fin R → ℝ),
      pearsonCorr (fun r => a * u r + c) v = pearsonCorr u v) ∧
    (∀ {n R : ℕ}, 0 < R → ∀ {a : ℝ}, 0 < a → ∀ (c : ℝ)
      (Pval : Finset (Fin n × Fin n)) (pred obs : Fin n × Fin n → Fin R → ℝ),
      valScore Pval (fun e r => a * pred e r + c) obs = valScore Pval pred obs) ∧
    -- (6d) Exact pair-reversal invariance (-u, -v)
    (∀ {R : ℕ}, 0 < R → ∀ (u v : Fin R → ℝ),
      pearsonCorr (fun r => -u r) (fun r => -v r) = pearsonCorr u v) ∧
    -- (6e) Exact pairwise-to-subject centered Ridge equivalence on allOrderedPairs N
    (∀ {N R p : ℕ}, 0 < N →
      ∀ (z : Fin N → Fin p → ℝ) (τ : Fin N → Fin R → ℝ) (α : ℝ)
      (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ),
        ridgeObj (allOrderedPairs N) z τ α W b =
          2 * (N : ℝ) * subjectCenteredRidgeObj z τ (α / (2 * (N : ℝ))) W +
            ((N * (N - 1) : ℕ) : ℝ) * sqNorm b) ∧
    -- (6f) Exact bipartite cross-stage decomposition: directed A x B vs symmetrized (A x B) u (B x A)
    (∀ {N R p : ℕ} (A B : Finset (Fin N)),
      A.Nonempty → B.Nonempty → Disjoint A B →
      ∀ (z : Fin N → Fin p → ℝ) (τ : Fin N → Fin R → ℝ)
      (W : Matrix (Fin R) (Fin p) ℝ) (b : Fin R → ℝ),
        let resA : Fin N → Fin R → ℝ := fun i r =>
          (τ i r - groupMean A τ r) - W.mulVec (fun a => z i a - groupMean A z a) r
        let resB : Fin N → Fin R → ℝ := fun j r =>
          (τ j r - groupMean B τ r) - W.mulVec (fun a => z j a - groupMean B z a) r
        let deltaBar : Fin R → ℝ := fun r =>
          (groupMean A τ r - groupMean B τ r) -
            W.mulVec (fun a => groupMean A z a - groupMean B z a) r
        (∑ e ∈ A ×ˢ B,
            sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
          (B.card : ℝ) * (∑ i ∈ A, sqNorm (resA i)) +
          (A.card : ℝ) * (∑ j ∈ B, sqNorm (resB j)) +
          (A.card : ℝ) * (B.card : ℝ) * sqNorm (fun r => deltaBar r - b r)) ∧
        (∑ e ∈ (A ×ˢ B) ∪ (B ×ˢ A),
            sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
          2 * (B.card : ℝ) * (∑ i ∈ A, sqNorm (resA i)) +
          2 * (A.card : ℝ) * (∑ j ∈ B, sqNorm (resB j)) +
          2 * (A.card : ℝ) * (B.card : ℝ) * sqNorm deltaBar +
          2 * (A.card : ℝ) * (B.card : ℝ) * sqNorm b)) := by
  have hPearsonBounds : ∀ {R : ℕ} (u v : Fin R → ℝ),
      0 < sqNorm (centeredVec u) → 0 < sqNorm (centeredVec v) →
      -1 ≤ pearsonCorr u v ∧ pearsonCorr u v ≤ 1 := by
    intro R u v hu hv
    unfold pearsonCorr
    have hden_pos : 0 < Real.sqrt (sqNorm (centeredVec u)) * Real.sqrt (sqNorm (centeredVec v)) :=
      mul_pos (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hv)
    have hcs := cauchy_schwarz_finset Finset.univ (centeredVec u) (centeredVec v)
    change (vecDot (centeredVec u) (centeredVec v)) ^ 2 ≤
        sqNorm (centeredVec u) * sqNorm (centeredVec v) at hcs
    have hden_sq :
        (Real.sqrt (sqNorm (centeredVec u)) * Real.sqrt (sqNorm (centeredVec v))) ^ 2 =
        sqNorm (centeredVec u) * sqNorm (centeredVec v) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hu), Real.sq_sqrt (le_of_lt hv)]
    have habs : |vecDot (centeredVec u) (centeredVec v)| ≤
        Real.sqrt (sqNorm (centeredVec u)) * Real.sqrt (sqNorm (centeredVec v)) := by
      have h1 : |vecDot (centeredVec u) (centeredVec v)| ^ 2 ≤
          (Real.sqrt (sqNorm (centeredVec u)) * Real.sqrt (sqNorm (centeredVec v))) ^ 2 := by
        rw [sq_abs, hden_sq]; exact hcs
      nlinarith [abs_nonneg (vecDot (centeredVec u) (centeredVec v))]
    have hle1 : pearsonCorr u v ≤ 1 := by
      unfold pearsonCorr
      rw [div_le_one hden_pos]
      exact (abs_le.mp habs).2
    have hge1 : -1 ≤ pearsonCorr u v := by
      unfold pearsonCorr
      rw [le_div_iff₀ hden_pos]
      linarith [(abs_le.mp habs).1]
    exact ⟨hge1, hle1⟩
  have hScale : ∀ {R : ℕ}, 0 < R → ∀ {a : ℝ}, 0 < a → ∀ (c : ℝ) (u v : Fin R → ℝ),
      pearsonCorr (fun r => a * u r + c) v = pearsonCorr u v := by
    intro R hR a ha c u v
    unfold pearsonCorr
    rw [centeredVec_affine hR a c u]
    have hdot : vecDot (fun r => a * centeredVec u r) (centeredVec v) =
        a * vecDot (centeredVec u) (centeredVec v) := by
      unfold vecDot; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_; ring
    have hsq : sqNorm (fun r => a * centeredVec u r) = a ^ 2 * sqNorm (centeredVec u) := by
      unfold sqNorm; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_; ring
    rw [hdot, hsq, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq (le_of_lt ha), mul_assoc,
      mul_div_mul_left _ _ (ne_of_gt ha)]
  refine ⟨hPearsonBounds, ?_, hScale, ?_, ?_, ?_, ?_⟩
  · intro n R Pval hP pred obs hpos
    unfold valScore
    have hcard_pos : (0 : ℝ) < (Pval.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
    have hlow : -(Pval.card : ℝ) ≤ ∑ e ∈ Pval, pearsonCorr (pred e) (obs e) := by
      have h1 : ∑ _e ∈ Pval, (-1 : ℝ) ≤ ∑ e ∈ Pval, pearsonCorr (pred e) (obs e) :=
        Finset.sum_le_sum fun e he => (hPearsonBounds (pred e) (obs e) (hpos e he).1 (hpos e he).2).1
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hhigh : ∑ e ∈ Pval, pearsonCorr (pred e) (obs e) ≤ (Pval.card : ℝ) := by
      have h1 : ∑ e ∈ Pval, pearsonCorr (pred e) (obs e) ≤ ∑ _e ∈ Pval, (1 : ℝ) :=
        Finset.sum_le_sum fun e he => (hPearsonBounds (pred e) (obs e) (hpos e he).1 (hpos e he).2).2
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hcard_pos]; linarith
    · rw [div_le_one hcard_pos]; linarith
  · intro n R hR a ha c Pval pred obs
    unfold valScore
    congr 1
    exact Finset.sum_congr rfl fun e _ => hScale hR ha c (pred e) (obs e)
  · intro R hR u v
    unfold pearsonCorr
    have hcu : centeredVec (fun r => -u r) = fun r => -centeredVec u r := by
      have h := centeredVec_affine hR (-1) 0 u
      simpa using h
    have hcv : centeredVec (fun r => -v r) = fun r => -centeredVec v r := by
      have h := centeredVec_affine hR (-1) 0 v
      simpa using h
    rw [hcu, hcv]
    have hdot : vecDot (fun r => -centeredVec u r) (fun r => -centeredVec v r) =
        vecDot (centeredVec u) (centeredVec v) := by
      unfold vecDot; refine Finset.sum_congr rfl fun r _ => ?_; ring
    have hsqu : sqNorm (fun r => -centeredVec u r) = sqNorm (centeredVec u) := by
      unfold sqNorm; refine Finset.sum_congr rfl fun r _ => ?_; ring
    have hsqv : sqNorm (fun r => -centeredVec v r) = sqNorm (centeredVec v) := by
      unfold sqNorm; refine Finset.sum_congr rfl fun r _ => ?_; ring
    rw [hdot, hsqu, hsqv]
  · intro N R p hN z τ α W b
    set eVec : Fin N → Fin R → ℝ := fun s r =>
      (τ s r - sampleMean τ r) - W.mulVec (fun a => z s a - sampleMean z a) r
    have he_diff : ∀ (i j : Fin N) (r : Fin R),
        pairwiseDiff τ i j r - W.mulVec (pairwiseDiff z i j) r = eVec i r - eVec j r := by
      intro i j r
      simp only [eVec, pairwiseDiff, Matrix.mulVec, dotProduct]
      have hW : ∑ a : Fin p, W r a * (z i a - sampleMean z a) -
          ∑ a : Fin p, W r a * (z j a - sampleMean z a) =
          ∑ a : Fin p, W r a * (z i a - z j a) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_; ring
      linarith
    have he_sum : ∀ r : Fin R, ∑ s : Fin N, eVec s r = 0 := by
      intro r
      simp only [eVec]
      rw [Finset.sum_sub_distrib, sampleMean_sum_sub_zero hN τ r, zero_sub]
      have hW0 : ∑ s : Fin N, W.mulVec (fun a => z s a - sampleMean z a) r = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, sampleMean_sum_sub_zero hN z a, mul_zero]
      rw [hW0, neg_zero]
    have hcard_all : (allOrderedPairs N).card = N * (N - 1) := by
      have hcompl : allOrderedPairs N =
          (Finset.univ : Finset (Fin N × Fin N)).filter (fun e => e.1 ≠ e.2) := rfl
      set Sdiag := (Finset.univ : Finset (Fin N × Fin N)).filter fun e => e.1 = e.2
      have hdisj : Disjoint (allOrderedPairs N) Sdiag := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : allOrderedPairs N ∪ Sdiag = Finset.univ := by
        ext e
        simp only [allOrderedPairs, Sdiag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact ne_or_eq e.1 e.2
      have hdiag_card : Sdiag.card = N := by
        have hbij : Sdiag.card = (Finset.univ : Finset (Fin N)).card := by
          refine Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro e1 he1 e2 he2 h
            have h1 := (Finset.mem_filter.mp he1).2
            have h2 := (Finset.mem_filter.mp he2).2
            exact Prod.ext h (by rw [← h1, ← h2, h])
          · intro s _; exact ⟨(s, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        simpa using hbij
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hdiag_card] at htot
      cases N with
      | zero => omega
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hk : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
        omega
    have hSymAll : IsSymmetricPairSet (allOrderedPairs N) := by
      intro e; simp [allOrderedPairs, ne_comm]
    have hdata_r : ∀ r : Fin R,
        ∑ e ∈ allOrderedPairs N,
          (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) ^ 2 =
        2 * (N : ℝ) * (∑ s : Fin N, (eVec s r) ^ 2) +
          ((N * (N - 1) : ℕ) : ℝ) * (b r) ^ 2 := by
      intro r
      have hexp :
          ∑ e ∈ allOrderedPairs N,
            (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) ^ 2 =
          (∑ e ∈ allOrderedPairs N, (eVec e.1 r - eVec e.2 r) ^ 2) -
          2 * b r * (∑ e ∈ allOrderedPairs N, (eVec e.1 r - eVec e.2 r)) +
          ((allOrderedPairs N).card : ℝ) * (b r) ^ 2 := by
        calc
          ∑ e ∈ allOrderedPairs N,
              (pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) ^ 2
              = ∑ e ∈ allOrderedPairs N,
                  ((eVec e.1 r - eVec e.2 r) ^ 2 - 2 * b r * (eVec e.1 r - eVec e.2 r) +
                    (b r) ^ 2) := by
                refine Finset.sum_congr rfl fun e _ => ?_
                unfold linMapPred
                have hd := he_diff e.1 e.2 r
                have : pairwiseDiff τ e.1 e.2 r - (W.mulVec (pairwiseDiff z e.1 e.2) r + b r) =
                    (eVec e.1 r - eVec e.2 r) - b r := by linarith
                rw [this]; ring
          _ = (∑ e ∈ allOrderedPairs N, (eVec e.1 r - eVec e.2 r) ^ 2) -
              (∑ e ∈ allOrderedPairs N, 2 * b r * (eVec e.1 r - eVec e.2 r)) +
              (∑ _e ∈ allOrderedPairs N, (b r) ^ 2) := by
                rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hlin0 : ∑ e ∈ allOrderedPairs N, (eVec e.1 r - eVec e.2 r) = 0 :=
        sum_pairwiseDiff_sym hSymAll eVec r
      have hsq_all :
          ∑ e ∈ allOrderedPairs N, (eVec e.1 r - eVec e.2 r) ^ 2 =
          ∑ i : Fin N, ∑ j : Fin N, (eVec i r - eVec j r) ^ 2 := by
        rw [← Fintype.sum_prod_type']
        unfold allOrderedPairs
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases h : e.1 = e.2
        · simp [h]
        · simp [h]
      have hsq_eval :
          ∑ i : Fin N, ∑ j : Fin N, (eVec i r - eVec j r) ^ 2 =
          2 * (N : ℝ) * (∑ s : Fin N, (eVec s r) ^ 2) := by
        have hinner : ∀ i : Fin N,
            ∑ j : Fin N, (eVec i r - eVec j r) ^ 2 =
            (N : ℝ) * (eVec i r) ^ 2 - 2 * eVec i r * (∑ j : Fin N, eVec j r) +
              ∑ j : Fin N, (eVec j r) ^ 2 := by
          intro i
          calc
            ∑ j : Fin N, (eVec i r - eVec j r) ^ 2
                = ∑ j : Fin N, ((eVec i r) ^ 2 - 2 * eVec i r * eVec j r + (eVec j r) ^ 2) := by
                  refine Finset.sum_congr rfl fun j _ => ?_; ring
            _ = (∑ _j : Fin N, (eVec i r) ^ 2) -
                (∑ j : Fin N, 2 * eVec i r * eVec j r) + (∑ j : Fin N, (eVec j r) ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
            _ = _ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                    ← Finset.mul_sum]
        rw [Finset.sum_congr rfl (fun i _ => hinner i)]
        simp only [he_sum r, mul_zero, sub_zero]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hexp, hlin0, hsq_all, hsq_eval, hcard_all]
      ring
    unfold ridgeObj subjectCenteredRidgeObj sqNorm
    have h2N : (2 : ℝ) * (N : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun r _ => hdata_r r), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hswap : ∑ r : Fin R, ∑ s : Fin N, (eVec s r) ^ 2 =
        ∑ s : Fin N, ∑ r : Fin R, (eVec s r) ^ 2 := Finset.sum_comm
    rw [hswap]
    have hpen : 2 * (N : ℝ) * (α / (2 * (N : ℝ)) * frobNormSq W) = α * frobNormSq W := by
      field_simp [h2N]
    change (2 * (N : ℝ) * ∑ s : Fin N, ∑ r : Fin R, (eVec s r) ^ 2) +
        ((N * (N - 1) : ℕ) : ℝ) * ∑ r : Fin R, (b r) ^ 2 + α * frobNormSq W =
      2 * (N : ℝ) * ((∑ s : Fin N, ∑ r : Fin R, (eVec s r) ^ 2) +
        α / (2 * (N : ℝ)) * frobNormSq W) +
      ((N * (N - 1) : ℕ) : ℝ) * ∑ r : Fin R, (b r) ^ 2
    linarith [hpen]
  · intro N R p A B hA hB hdisj z τ W b
    dsimp only
    set resA : Fin N → Fin R → ℝ := fun i r =>
      (τ i r - groupMean A τ r) - W.mulVec (fun a => z i a - groupMean A z a) r
    set resB : Fin N → Fin R → ℝ := fun j r =>
      (τ j r - groupMean B τ r) - W.mulVec (fun a => z j a - groupMean B z a) r
    set deltaBar : Fin R → ℝ := fun r =>
      (groupMean A τ r - groupMean B τ r) -
        W.mulVec (fun a => groupMean A z a - groupMean B z a) r
    have hsumA : ∀ r : Fin R, ∑ i ∈ A, resA i r = 0 := by
      intro r
      simp only [resA]
      rw [Finset.sum_sub_distrib, groupMean_sum_sub_zero hA τ r, zero_sub]
      have hW0 : ∑ i ∈ A, W.mulVec (fun a => z i a - groupMean A z a) r = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, groupMean_sum_sub_zero hA z a, mul_zero]
      rw [hW0, neg_zero]
    have hsumB : ∀ r : Fin R, ∑ j ∈ B, resB j r = 0 := by
      intro r
      simp only [resB]
      rw [Finset.sum_sub_distrib, groupMean_sum_sub_zero hB τ r, zero_sub]
      have hW0 : ∑ j ∈ B, W.mulVec (fun a => z j a - groupMean B z a) r = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.mul_sum, groupMean_sum_sub_zero hB z a, mul_zero]
      rw [hW0, neg_zero]
    have hdecomp_pt : ∀ (i j : Fin N) (r : Fin R),
        pairwiseDiff τ i j r - W.mulVec (pairwiseDiff z i j) r =
          resA i r - resB j r + deltaBar r := by
      intro i j r
      simp only [resA, resB, deltaBar, pairwiseDiff, Matrix.mulVec, dotProduct]
      have hW :
          (∑ a : Fin p, W r a * (z i a - groupMean A z a)) -
          (∑ a : Fin p, W r a * (z j a - groupMean B z a)) +
          (∑ a : Fin p, W r a * (groupMean A z a - groupMean B z a)) =
          ∑ a : Fin p, W r a * (z i a - z j a) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_; ring
      linarith
    have hdir_gen : ∀ (c : Fin R → ℝ),
        ∑ e ∈ A ×ˢ B, sqNorm (fun r => resA e.1 r - resB e.2 r + c r) =
        (B.card : ℝ) * (∑ i ∈ A, sqNorm (resA i)) +
        (A.card : ℝ) * (∑ j ∈ B, sqNorm (resB j)) +
        (A.card : ℝ) * (B.card : ℝ) * sqNorm c := by
      intro c
      unfold sqNorm
      rw [Finset.sum_comm]
      have hr : ∀ r : Fin R,
          ∑ e ∈ A ×ˢ B, (resA e.1 r - resB e.2 r + c r) ^ 2 =
          (B.card : ℝ) * (∑ i ∈ A, (resA i r) ^ 2) +
          (A.card : ℝ) * (∑ j ∈ B, (resB j r) ^ 2) +
          (A.card : ℝ) * (B.card : ℝ) * (c r) ^ 2 := by
        intro r
        rw [Finset.sum_product]
        have hinner : ∀ i ∈ A,
            ∑ j ∈ B, (resA i r - resB j r + c r) ^ 2 =
            (B.card : ℝ) * (resA i r) ^ 2 + (∑ j ∈ B, (resB j r) ^ 2) +
              (B.card : ℝ) * (c r) ^ 2 + 2 * (B.card : ℝ) * resA i r * c r := by
          intro i _
          calc
            ∑ j ∈ B, (resA i r - resB j r + c r) ^ 2
                = ∑ j ∈ B, (((resA i r) ^ 2 + (c r) ^ 2 + 2 * resA i r * c r) +
                    (resB j r) ^ 2 - 2 * (resA i r + c r) * resB j r) := by
                  refine Finset.sum_congr rfl fun j _ => ?_; ring
            _ = (∑ _j ∈ B, ((resA i r) ^ 2 + (c r) ^ 2 + 2 * resA i r * c r)) +
                (∑ j ∈ B, (resB j r) ^ 2) -
                (∑ j ∈ B, 2 * (resA i r + c r) * resB j r) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            _ = _ := by
                  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsumB r]
                  ring
        rw [Finset.sum_congr rfl hinner]
        calc
          ∑ i ∈ A, ((B.card : ℝ) * (resA i r) ^ 2 + (∑ j ∈ B, (resB j r) ^ 2) +
              (B.card : ℝ) * (c r) ^ 2 + 2 * (B.card : ℝ) * resA i r * c r)
              = (∑ i ∈ A, (B.card : ℝ) * (resA i r) ^ 2) +
                (∑ _i ∈ A, (∑ j ∈ B, (resB j r) ^ 2)) +
                (∑ _i ∈ A, (B.card : ℝ) * (c r) ^ 2) +
                (∑ i ∈ A, (2 * (B.card : ℝ) * c r) * resA i r) := by
                  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
                  congr 1
                  refine Finset.sum_congr rfl fun i _ => ?_; ring
          _ = _ := by
                rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.sum_const,
                  nsmul_eq_mul, ← Finset.mul_sum, hsumA r]
                ring
      rw [Finset.sum_congr rfl (fun r _ => hr r), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hswapA : ∑ r : Fin R, ∑ i ∈ A, (resA i r) ^ 2 =
          ∑ i ∈ A, ∑ r : Fin R, (resA i r) ^ 2 := Finset.sum_comm
      have hswapB : ∑ r : Fin R, ∑ j ∈ B, (resB j r) ^ 2 =
          ∑ j ∈ B, ∑ r : Fin R, (resB j r) ^ 2 := Finset.sum_comm
      rw [hswapA, hswapB]
    have hAB :
        ∑ e ∈ A ×ˢ B,
          sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
        (B.card : ℝ) * (∑ i ∈ A, sqNorm (resA i)) +
        (A.card : ℝ) * (∑ j ∈ B, sqNorm (resB j)) +
        (A.card : ℝ) * (B.card : ℝ) * sqNorm (fun r => deltaBar r - b r) := by
      have heq : ∑ e ∈ A ×ˢ B,
          sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
          ∑ e ∈ A ×ˢ B, sqNorm (fun r => resA e.1 r - resB e.2 r + (deltaBar r - b r)) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        congr 1; ext r; unfold linMapPred
        have hd := hdecomp_pt e.1 e.2 r
        linarith
      rw [heq, hdir_gen]
    have hBA :
        ∑ e ∈ B ×ˢ A,
          sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
        (B.card : ℝ) * (∑ i ∈ A, sqNorm (resA i)) +
        (A.card : ℝ) * (∑ j ∈ B, sqNorm (resB j)) +
        (A.card : ℝ) * (B.card : ℝ) * sqNorm (fun r => deltaBar r + b r) := by
      have hswap_sum :
          ∑ e ∈ B ×ˢ A,
            sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
          ∑ e ∈ A ×ˢ B, sqNorm (fun r => resA e.1 r - resB e.2 r + (deltaBar r + b r)) := by
        refine Finset.sum_bij (fun e _ => e.swap) ?_ ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_product.mp he with ⟨h1, h2⟩
          exact Finset.mem_product.mpr ⟨h2, h1⟩
        · intro e1 _ e2 _ h; exact Prod.swap_injective h
        · intro e he
          rcases Finset.mem_product.mp he with ⟨h1, h2⟩
          exact ⟨e.swap, Finset.mem_product.mpr ⟨h2, h1⟩, Prod.swap_swap e⟩
        · intro e _
          unfold sqNorm
          refine Finset.sum_congr rfl fun r _ => ?_
          unfold linMapPred
          have hd := hdecomp_pt e.2 e.1 r
          have hneg : pairwiseDiff τ e.1 e.2 r - W.mulVec (pairwiseDiff z e.1 e.2) r =
              -(pairwiseDiff τ e.2 e.1 r - W.mulVec (pairwiseDiff z e.2 e.1) r) := by
            simp only [pairwiseDiff, Matrix.mulVec, dotProduct]
            have hW : ∑ a : Fin p, W r a * (z e.1 a - z e.2 a) =
                -(∑ a : Fin p, W r a * (z e.2 a - z e.1 a)) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_; ring
            linarith
          have : pairwiseDiff τ e.1 e.2 r - (W.mulVec (pairwiseDiff z e.1 e.2) r + b r) =
              -(resA e.2 r - resB e.1 r + (deltaBar r + b r)) := by linarith
          dsimp only [Prod.swap]
          rw [this]
          ring
      rw [hswap_sum, hdir_gen]
    have hdisj_prod : Disjoint (A ×ˢ B) (B ×ˢ A) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
    refine ⟨hAB, ?_⟩
    change ∑ e ∈ (A ×ˢ B) ∪ (B ×ˢ A),
        sqNorm (fun r => pairwiseDiff τ e.1 e.2 r - linMapPred W b (pairwiseDiff z e.1 e.2) r) =
      2 * (B.card : ℝ) * (∑ i ∈ A, sqNorm (resA i)) +
      2 * (A.card : ℝ) * (∑ j ∈ B, sqNorm (resB j)) +
      2 * (A.card : ℝ) * (B.card : ℝ) * sqNorm deltaBar +
      2 * (A.card : ℝ) * (B.card : ℝ) * sqNorm b
    rw [Finset.sum_union hdisj_prod, hAB, hBA]
    have hpar : sqNorm (fun r => deltaBar r - b r) + sqNorm (fun r => deltaBar r + b r) =
        2 * sqNorm deltaBar + 2 * sqNorm b := by
      unfold sqNorm
      rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      ring
    linear_combination ((A.card : ℝ) * (B.card : ℝ)) * hpar

/-! ### Suite 7: Published ADNI Cohort Witnesses & Complete 5-Errata Audit (`Sections 2-3`, `Table 1`) -/

/-- **Suite 7 (`Sections 2-3`, `Table 1`)**:
    Verifies all published ADNI cohort, Brainnetome feature, and 5-fold CV pair statistics of
    Zhang et al. (2026) (`MICCAI2026.tex`), uniquely reconstructs the non-stratified Fold-5
    class split `(30 CN, 9 MCI, 7 AD)`, and proves all verbatim mathematical/statistical errata:
    - **Erratum 2**: Ordered label pairs have cardinality `3^2 = 9 != 6` vs. unordered 2-multisets `6`.
    - **Erratum 3**: Every mean-centered data matrix satisfies `sum_s X_tilde_{s,k} = 0` (`rank <= N - 1`),
      whereas uncentered `I_2` has `det = 1 != 0` (`rank = 2`) vs. centered `det = 0` (`rank = 1`).
    - **Erratum 4**: `Theta in R^{246 x 30873}` has `738 = 3 * 246` node columns beyond `30,135` edges.
    - **Erratum 5**: Table 1 pooled OOF weighted means (`1181510 / 5359000 = 0.220472` for SC-TauPath,
      `1178382 / 5359000 = 0.219888` for SC-TauPath+NDM, `387574 / 5359000 = 0.072322` for NDM)
      contradict reported `Overall` (`0.236`, `0.235`, `0.077`) far beyond `0.0005` rounding;
      `MCI-AD` violates tie-bolding (`0.161 ± 0.087` unbolded vs. `0.161 ± 0.088` bolded);
      `MCI-AD < MCI-MCI < CN-CN` and `CN-MCI = CN-AD` with `> 5x` lower std refute prose; and
      `NDM*` `MCI-MCI = 0.001 ± 0.079` has SNR `< 1/70`. -/
theorem solution_paper_witnesses_and_verbatim_errata :
    let w := witnessSCTauPath2026
    -- (7a) Exact ADNI cohort, BNA connectome, 5-fold OOF pair count & 3.1x improvement ratio
    (w.nCN + w.nMCI + w.nAD = w.nTotal ∧
     w.nROI * (w.nROI - 1) / 2 = w.nEdges ∧
     3 * w.nROI = w.nNodeFeats ∧
     w.nEdges + w.nNodeFeats = w.dTotal ∧
     4 * (47 * 46 / 2) + (46 * 45 / 2) = w.nOOF ∧
     w.nCNCN + w.nCNMCI + w.nCNAD + w.nMCIMCI + w.nMCIAD + w.nADAD = w.nOOF ∧
     (w.nOOF : ℝ) / ((w.nTotal * (w.nTotal - 1) / 2 : ℕ) : ℝ) < (1 : ℝ) / 5 ∧
     (306 : ℝ) / 100 < w.scOverall / w.ndmOverall ∧
     w.scOverall / w.ndmOverall < (307 : ℝ) / 100) ∧
    -- (7b) Unique algebraic reconstruction of non-stratified Fold 5 = (30 CN, 9 MCI, 7 AD)
    (46 * w.nCN - (2 * w.nCNCN + w.nCNMCI + w.nCNAD) = 30 ∧
     46 * w.nMCI - (2 * w.nMCIMCI + w.nCNMCI + w.nMCIAD) = 9 ∧
     46 * w.nAD - (2 * w.nADAD + w.nCNAD + w.nMCIAD) = 7 ∧
     (30 : ℕ) + 9 + 7 = 46) ∧
    -- (7c) Verbatim Erratum 2: ordered labels cardinality 3^2 = 9 != 6 vs unordered 2-multisets = 6
    ((Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 ∧
     ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1.val ≤ p.2.val).card = 6 ∧
     (9 : ℕ) ≠ 6) ∧
    -- (7d) Verbatim Erratum 3: centered PCA column-sum zero constraint & rank drop witness I_2
    ((∀ {N d : ℕ}, 0 < N → ∀ (X : Fin N → Fin d → ℝ) (k : Fin d),
        ∑ s : Fin N, centeredDataMatrix X s k = 0) ∧
     (let X0 : Fin 2 → Fin 2 → ℝ := fun s k => if s = k then 1 else 0
      (dataMatrix X0).det = 1 ∧ (centeredDataMatrix X0).det = 0)) ∧
    -- (7e) Verbatim Erratum 4: 738 node-level columns omitted from edge/hub attribution
    (w.dTotal - w.nEdges = 738 ∧ 0 < w.dTotal - w.nEdges) ∧
    -- (7f) Verbatim Erratum 5: Table 1 pooled OOF gap, MCI-AD tie-bolding, prose & NDM SNR
    (let scWAvg : ℝ :=
        (w.nCNCN * w.scCNCN + w.nCNMCI * w.scCNMCI + w.nCNAD * w.scCNAD +
         w.nMCIMCI * w.scMCIMCI + w.nMCIAD * w.scMCIAD + w.nADAD * w.scADAD) / w.nOOF
     let combWAvg : ℝ :=
        (w.nCNCN * w.combCNCN + w.nCNMCI * w.combCNMCI + w.nCNAD * w.combCNAD +
         w.nMCIMCI * w.combMCIMCI + w.nMCIAD * w.combMCIAD + w.nADAD * w.combADAD) / w.nOOF
     let ndmWAvg : ℝ :=
        (w.nCNCN * w.ndmCNCN + w.nCNMCI * w.ndmCNMCI + w.nCNAD * w.ndmCNAD +
         w.nMCIMCI * w.ndmMCIMCI + w.nMCIAD * w.ndmMCIAD + w.nADAD * w.ndmADAD) / w.nOOF
     scWAvg = (1181510 : ℝ) / 5359000 ∧
     scWAvg + (5 : ℝ) / 10000 < w.scOverall ∧
     (15 : ℝ) / 1000 < w.scOverall - scWAvg ∧
     combWAvg = (1178382 : ℝ) / 5359000 ∧
     (15 : ℝ) / 1000 < w.combOverall - combWAvg ∧
     ndmWAvg = (387574 : ℝ) / 5359000 ∧
     (4 : ℝ) / 1000 < w.ndmOverall - ndmWAvg ∧
     -- (5b) MCI-AD tie-bolding violation
     w.scMCIAD = w.combMCIAD ∧ w.scMCIADSD < w.combMCIADSD ∧
     -- (5c) Cross-stage prose contradiction & NDM* MCI-MCI SNR < 1/70
     w.scMCIAD < w.scMCIMCI ∧ w.scMCIMCI < w.scCNCN ∧
     w.scCNMCI = w.scCNAD ∧ 5 * w.scCNMCISD < w.scCNADSD ∧
     w.ndmMCIMCI / w.ndmMCIMCISD < (1 : ℝ) / 70) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold witnessSCTauPath2026
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · unfold witnessSCTauPath2026
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  · refine ⟨by decide, by decide, by decide⟩
  · refine ⟨?_, ?_⟩
    · intro N d hN X k
      unfold centeredDataMatrix
      simp only [Matrix.of_apply]
      exact sampleMean_sum_sub_zero hN X k
    · refine ⟨?_, ?_⟩
      · rw [Matrix.det_fin_two]
        unfold dataMatrix
        simp
      · rw [Matrix.det_fin_two]
        unfold centeredDataMatrix sampleMean
        simp
        norm_num
  · unfold witnessSCTauPath2026
    exact ⟨by norm_num, by norm_num⟩
  · unfold witnessSCTauPath2026
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩

end

end BioProblems.AlzheimerTauConnectivityAttribution
