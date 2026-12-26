import Mathlib.Tactic

theorem arith_caseA (k t a q1 q2 : ℕ) (ha : 1 ≤ a) (hk : 24 ≤ k)
    (h1 : 3 * k + 12 ≤ 4 * t) (h2 : k + 2 * a + (k + 4) / 5 + 2 ≤ 3 * t)
    (hq1 : q1 + 2 * (t - a) ≤ k + 1) (hq2 : q2 + 2 * (t - a) ≤ k + 1) (hs : 3 * (a - 1) < k) :
    q1 + q2 ≤ a - 1 ∧ k ≤ 4 * (a - 1) := by
  constructor <;> omega
