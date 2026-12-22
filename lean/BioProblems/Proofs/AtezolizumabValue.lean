import BioProblems.Statements.AtezolizumabValue
open BioProblems.Statements.AtezolizumabValue

namespace BioProblems.Proofs.AtezolizumabValue

/- PMC10570614 · Methods (utility by age and sex), Tables 1–3, Figs. 1–2 · https://pmc.ncbi.nlm.nih.gov/articles/PMC10570614/ -/
theorem solution_age (a b m : ℝ) (ha : 0 ≤ a) (hb : a < b) :
    utility b m < utility a m := by
  unfold utility
  nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < a+b by linarith)]

theorem solution_negative (c q : ℝ) (h :
    (|c-26206| ≤ 1/2 ∧ |q-28/100| ≤ 1/200) ∨
    (|c-29884| ≤ 1/2 ∧ |q-14/100| ≤ 1/200)) :
    0 < q ∧ 50000 < c/q := by
  simp only [abs_le] at h
  have hq : 0 < q := by rcases h with h|h <;> linarith
  rw [lt_div_iff₀ hq]
  exact ⟨hq,by rcases h with h|h <;> linarith⟩

theorem solution_consistency :
    |(26206:ℝ)/94873-28/100| < 1/200 ∧ |(29884:ℝ)/213196-14/100| < 1/200 ∧
    (56950:ℝ)-30744=26206 ∧ (40209:ℝ)-10325=29884 := by norm_num [abs_lt]

theorem solution_counterexample :
    (2200:ℝ) < 2215 ∧ line 2200 = 50391 ∧ 50000 < line 2200 := by norm_num [line]

theorem solution_interpolation (p : ℝ) :
    line p < 50000 ↔ p < 6048300/2767 := by
  unfold line
  constructor <;> intro h <;> linarith

theorem solution_consistent_cutoff (f : ℝ → ℝ) (hf : Monotone f)
    (a : f 2100=47624) (b : f 2200=50391) :
    (∀ p, p ≤ 2100 → f p < 50000) ∧ (∀ p, 2200 ≤ p → 50000 < f p) := by
  constructor
  · intro p h
    linarith [hf h]
  · intro p h
    linarith [hf h]

theorem solution_subgroups :
    ∀ i ∈ ([120124,108555,306696,238188,123542,311108,120995,125307,251359,397937,98055,
      205944,187340,110272,367872,215465,136042,163656,127801,126383,337969,293190,72098] :
        List ℕ), 50000 < i := by
  simp


theorem solution_price_sign (c q n t : ℝ) (hn : 0 < n) :
    c+n*t < q ↔ t < (q-c)/n := by
  rw [lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

end BioProblems.Proofs.AtezolizumabValue
