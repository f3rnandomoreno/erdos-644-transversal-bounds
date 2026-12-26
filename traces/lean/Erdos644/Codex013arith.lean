import Mathlib.Tactic

theorem arith_large (k t a q1 q2 s p r : ℕ) (ha : 1 ≤ a) (hk : 24 ≤ k) (ht1 : t ≤ k + 1)
    (h1 : 3 * k + 12 ≤ 4 * t) (h2 : k + 2 * a + (k + 4) / 5 + 2 ≤ 3 * t)
    (hq1 : q1 + 2 * (t - a) ≤ k + 1) (hq2 : q2 + 2 * (t - a) ≤ k + 1)
    (h3s : k ≤ 3 * (a - 1)) (hs : s = a - 1) (hp : p = s / 2) (hr : r = q1 + q2 - (t - 1)) :
    (r + 1) / 2 ≤ min p q1 ∧ (r + 1) / 2 ≤ min p q2 ∧ r / 2 + (q2 - min p q2) ≤ s ∧
    (q1 - min p q1) + (r + 1) / 2 ≤ s ∧ k + r ≤ 3 * s ∧ q1 + q2 - r ≤ t - 1 := by
  subst hr hp hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem arith_tot (b1 b2 uc w1 w2 r k s : ℕ) (h1 : b1 ≤ r / 2 + w2) (h2 : b2 ≤ w1 + (r + 1) / 2)
    (h3 : uc + (w1 + w2) = k) (h4 : k + r ≤ 3 * s) : b1 + b2 + uc ≤ 3 * s := by
  omega
