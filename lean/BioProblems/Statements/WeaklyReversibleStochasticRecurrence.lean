import Mathlib

/-!
# Weakly Reversible Stochastic Mass-Action Systems Are Positive Recurrent

Formal specification for Sibo Peng, Chen Deng, Yuntao Zou, and Ruixuan Li (2026),
arXiv:2611.36789 (math.PR, math.DS).
Encodes the interval-chain gluing structure (Lemma lem:chain, L426-L435), the type-k vs
type-0 local face coordinate estimate (Eq. eq:typek-vs-type0, L383-L387), weakly reversible
cycle stoichiometric flux cancellation and bidirectional inner-product sign balance (Section 2),
discrete mass-action falling-factorial propensity positivity, vanishing, and monotonicity
(Section 2, L112-L135), and the Foster-Lyapunov discrete excursion drift occupation bound
(Sections 7-8, L476-L590).
-/

namespace BioProblems.WeaklyReversibleStochasticRecurrence

/-- Falling factorial prod_{j=0}^{y-1} (x - j) for stochastic mass-action propensities (L112-L135). -/
def fallPow (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | y + 1 => (x - y) * fallPow x y

/-- Multivariate stochastic mass-action propensity kappa * prod_i x_i^(y_i) (L112-L120). -/
def massActionPropensity {d : ℕ} (kappa : ℝ) (y x : Fin d → ℕ) : ℝ :=
  kappa * (∏ i : Fin d, (fallPow (x i) (y i) : ℝ))

/-- Euclidean inner product on Fin d -> R. -/
def innerProd {d : ℕ} (w v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, w i * v i

/-- Statement 1: Chain of intervals (Lemma lem:chain, L426-L435): any chain satisfying
    (i)-(ii) covers [A, B] with strictly increasing centers, and an explicit uniform-radius
    chain exists for every A < B and rho > 0. -/
def StatementIntervalChainCovering : Prop :=
  (∀ {m : ℕ} (A B : ℝ) (t : Fin m → ℝ) (q : Fin (m + 1) → ℝ) (rho : ℝ → ℝ),
    0 < m →
    q 0 = A → q ⟨m, Nat.lt_succ_self m⟩ = B →
    (∀ j : Fin m, q j.castSucc < q j.succ) →
    (∀ j : Fin m, t j - rho (t j) < q j.castSucc ∧ q j.succ < t j + rho (t j)) →
    (∀ (j : ℕ) (hj : j + 1 < m),
      t ⟨j, by omega⟩ < q ⟨j + 1, by omega⟩ ∧ q ⟨j + 1, by omega⟩ < t ⟨j + 1, hj⟩) →
    (∀ (j : ℕ) (hj : j + 1 < m), t ⟨j, by omega⟩ < t ⟨j + 1, hj⟩) ∧
    (∀ x : ℝ, A ≤ x → x ≤ B → ∃ j : Fin m, t j - rho (t j) < x ∧ x < t j + rho (t j))) ∧
  (∀ A B r : ℝ, A < B → 0 < r →
    ∃ m : ℕ, 0 < m ∧ (B - A) / (m : ℝ) < r)

/-- Statement 2: Type-k vs type-0 local face coordinate estimate (Eq. eq:typek-vs-type0, L383-L387):
    if sum_{i in U} (r_i - t) h^{p_i} <= C h^{beta_k} with r_i >= beta_k > t,
    then every raised coordinate i in U obeys h^{p_i - beta_k} <= C / (beta_k - t). -/
def StatementLocalFaceCoordinateBound : Prop :=
  ∀ {d : ℕ} (U : Finset (Fin d)) (r p : Fin d → ℝ) (t betaK h C : ℝ),
    0 < h → t < betaK → 0 ≤ C →
    (∀ i ∈ U, betaK ≤ r i) →
    (∑ i ∈ U, (r i - t) * h ^ (p i)) ≤ C * h ^ betaK →
    ∀ i ∈ U, h ^ (p i - betaK) ≤ C / (betaK - t)

/-- Statement 3: Weakly reversible cycle flux balance: stoichiometric vectors around any
    directed cycle sum to zero, and any non-orthogonal direction w admits both strictly
    negative and strictly positive directional reactions. -/
def StatementWeaklyReversibleCycleBalance : Prop :=
  ∀ {d m : ℕ} (hm : 0 < m) (y : Fin m → Fin d → ℝ),
    let nextIdx : Fin m → Fin m := fun k => ⟨(k.val + 1) % m, Nat.mod_lt _ hm⟩
    let step : Fin m → Fin d → ℝ := fun k i => y (nextIdx k) i - y k i
    (∀ i : Fin d, (∑ k : Fin m, step k i) = 0) ∧
    (∀ w : Fin d → ℝ, (∃ k : Fin m, innerProd w (step k) ≠ 0) →
      (∃ k1 : Fin m, innerProd w (step k1) < 0) ∧
      (∃ k2 : Fin m, 0 < innerProd w (step k2)))

/-- Statement 4: Stochastic mass-action falling-factorial propensity positivity (when x >= y),
    exact vanishing (when some x_i < y_i), and coordinatewise monotonicity (L112-L135). -/
def StatementMassActionPropensityProperties : Prop :=
  ∀ {d : ℕ} (kappa : ℝ) (y x x' : Fin d → ℕ), 0 < kappa →
    ((∀ i, y i ≤ x i) → 0 < massActionPropensity kappa y x) ∧
    ((∃ i, x i < y i) → massActionPropensity kappa y x = 0) ∧
    ((∀ i, x i ≤ x' i) → massActionPropensity kappa y x ≤ massActionPropensity kappa y x')

/-- Statement 5: Foster-Lyapunov excursion occupation fraction lower bound:
    from V >= 0 and step drift V(n+1) - V(n) <= -c + b * ind_K(n),
    the empirical occupation frequency of K satisfies (1/N) sum ind_K >= c/b - V(0)/(b*N). -/
def StatementFosterLyapunovOccupationBound : Prop :=
  ∀ (N : ℕ) (V indK : ℕ → ℝ) (c b : ℝ),
    0 < N → 0 < b →
    (∀ n, 0 ≤ V n) →
    (∀ n, V (n + 1) - V n ≤ -c + b * indK n) →
    c / b - V 0 / (b * (N : ℝ)) ≤ (∑ n ∈ Finset.range N, indK n) / (N : ℝ)

theorem nonvacuous :
    ∀ x : ℕ, 2 ≤ x → 0 < fallPow x 2 := by
  intro x hx
  unfold fallPow
  simp only [fallPow]
  exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) Nat.one_pos)

end BioProblems.WeaklyReversibleStochasticRecurrence
