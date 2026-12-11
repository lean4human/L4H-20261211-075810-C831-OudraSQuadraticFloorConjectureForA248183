import Mathlib

-- Source (note.tex, Section 3): residual 1/4 - sum_{h=1}^k 1/(h(h+1)(h+2)).
noncomputable def oudraRq (k : ℕ) : ℝ :=
  1 / 4 - ∑ h ∈ Finset.Icc 1 k, (1 : ℝ) / ((h : ℝ) * (h + 1) * (h + 2))

def wishpool_target_prop : Prop :=
  -- the minimum defining d(n) exists
  (∀ n : ℕ, 1 ≤ n →
      ∃ k : ℕ, IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} k) ∧
  -- statements for any sequence d with d(n) = min{k ≥ 1 : residual(k) < n^{-2}}
  ∀ d : ℕ → ℕ,
    (∀ n : ℕ, 1 ≤ n → IsLeast {k : ℕ | 1 ≤ k ∧ oudraRq k < 1 / (n : ℝ) ^ 2} (d n)) →
    d 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      (d n : ℤ) = ⌊Real.sqrt ((n : ℝ) ^ 2 / 2 + 1) - 1 / 2⌋) ∧
    -- zero-one increments, so plateaus and jumps partition the positive integers
    (∀ n : ℕ, 1 ≤ n → d (n + 1) = d n ∨ d (n + 1) = d n + 1) ∧
    -- plateau density 1 - 1/sqrt 2
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => d (n + 1) = d n)).card : ℝ) / N)
      Filter.atTop (nhds (1 - 1 / Real.sqrt 2)) ∧
    -- jump density 1/sqrt 2
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => d (n + 1) = d n + 1)).card : ℝ) / N)
      Filter.atTop (nhds (1 / Real.sqrt 2)) ∧
    -- the j-th jump position (Nat.nth is 0-indexed, so index j-1)
    (∀ j : ℕ, 1 ≤ j →
      ((Nat.nth (fun n => 1 ≤ n ∧ d (n + 1) = d n + 1) (j - 1) : ℕ) : ℤ)
          = ⌈Real.sqrt (((2 * (j + 1) * (j + 2) : ℕ) : ℝ))⌉ - 1 ∧
      ((Nat.nth (fun n => 1 ≤ n ∧ d (n + 1) = d n + 1) (j - 1) : ℕ) : ℤ)
          = ⌊Real.sqrt (((2 * (j + 1) * (j + 2) : ℕ) : ℝ) - 1)⌋)
