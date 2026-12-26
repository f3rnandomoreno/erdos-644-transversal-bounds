import Std

/-!
Arithmetic for the paired binary construction at threshold 3k/4 + 17/2.
All sizes are natural numbers. The hypotheses on an avoiding edge count
the pairs it meets once (w) and twice (d), and the forbidden pairs (f).
The existence of such edges and the mask incidences of the blocks belong
to the combinatorial argument.
-/

namespace PairedBudget

def forbidden (t : Nat) : Nat := (t - 1) / 2

def blocks (k W : Nat) : Nat := (W - k % 2 + 5) / 6

def residueCost : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 6
  | 3 => 8
  | 4 => 8
  | 5 => 10
  | 6 => 12
  | _ => 14

/-- There are enough pairs for the forbidden set, whose points number less than t. -/
theorem forbiddenSize {t n : Nat} (ht : 0 < t) (hn : t ≤ n) :
    2*forbidden t < t ∧ forbidden t ≤ n / 2 := by
  unfold forbidden
  omega

/-- Each available pair is used at most once in the pair count. -/
theorem wordBound {k n t w d : Nat}
    (ht : 3*k + 34 < 4*t) (hn : 8*n ≤ 17*k)
    (hsize : k = w + 2*d) (hspace : 2*(forbidden t + w + d) ≤ n) :
    w % 2 = k % 2 ∧ w ≤ forbidden t ∧
    4*w + 7*k + 26 < 4*n ∧ 8*w + 52 < 3*k := by
  unfold forbidden at *
  omega

/-- Parity saves one unit in the ceiling estimate. -/
theorem rounding {k W : Nat} (hw : W % 2 = k % 2) :
    W ≤ 6*blocks k W + k % 2 ∧ 6*blocks k W + k % 2 ≤ W + 4 := by
  unfold blocks
  omega

theorem residueBound {r : Nat} (hr : r < 8) :
    residueCost r % 2 = 0 ∧ 4*residueCost r ≤ 7*r + 4*(r % 2) + 10 := by
  have cases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
    omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst r <;> decide

/-- The remaining rank is a nonnegative multiple of eight. -/
theorem rankBudget {k W a : Nat}
    (hsmall : 8*W + 52 < 3*k) (hround : 6*a + k % 2 ≤ W + 4) :
    16*a + k % 8 ≤ k ∧ 16*a + k % 8 + 8*((k - 16*a - k % 8) / 8) = k := by
  omega

/-- The unused points form whole pairs. -/
theorem pointBudget {k n W a b : Nat}
    (heven : n % 2 = 0) (hcap : 4*W + 7*k + 26 < 4*n)
    (hround : 6*a + k % 2 ≤ W + 4) (hrank : 16*a + k % 8 + 8*b = k) :
    34*a + residueCost (k % 8) + 14*b < n ∧
    ∃ c : Nat, 34*a + residueCost (k % 8) + 14*b + 2*c = n := by
  obtain ⟨he, hc⟩ := residueBound (Nat.mod_lt k (by decide : 0 < 8))
  rw [Nat.mod_mod_of_dvd k (by decide : 2 ∣ 8)] at hc
  refine ⟨by omega, (n - (34*a + residueCost (k % 8) + 14*b)) / 2, by omega⟩

/-- Distribute one word independently across the rank-sixteen blocks. -/
theorem distribute {a u : Nat} (he : u % 2 = 0) (hu : u ≤ 6*a) :
    ∃ xs : List Nat, xs.length = a ∧ xs.sum = u ∧
      ∀ x ∈ xs, x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
  induction a generalizing u with
  | zero =>
    have : u = 0 := by omega
    exact ⟨[], by simp [this]⟩
  | succ a ih =>
    let x := min 6 u
    have hx : x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by unfold x; omega
    obtain ⟨xs, hl, hs, hall⟩ := ih (u := u - x) (by unfold x; omega) (by unfold x; omega)
    refine ⟨x :: xs, by simp [hl], ?_, ?_⟩
    · rw [List.sum_cons, hs]
      unfold x
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact hx
      · exact hall y h

def Fits (k a w : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = a ∧ xs.sum + k % 2 = w ∧
    ∀ x ∈ xs, x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6

theorem fits_of_bound {k a w : Nat} (hp : w % 2 = k % 2) (hw : w ≤ 6*a + k % 2) :
    Fits k a w := by
  obtain ⟨xs, hl, hs, hall⟩ := distribute (a := a) (u := w - k % 2) (by omega) (by omega)
  exact ⟨xs, hl, by omega, hall⟩

/-- Given the two edge counts, the same block counts fit both words.
The extra c pairs can be omitted from all seven rows. -/
theorem budget {k n t w₁ w₂ d₁ d₂ : Nat}
    (ht : 3*k + 34 < 4*t) (hn : 8*n ≤ 17*k) (heven : n % 2 = 0)
    (hs₁ : k = w₁ + 2*d₁) (hf₁ : 2*(forbidden t + w₁ + d₁) ≤ n)
    (hs₂ : k = w₂ + 2*d₂) (hf₂ : 2*(forbidden t + w₂ + d₂) ≤ n) :
    let a := blocks k (max w₁ w₂)
    16*a + k % 8 ≤ k ∧ Fits k a w₁ ∧ Fits k a w₂ ∧
    ∃ b c : Nat, 16*a + k % 8 + 8*b = k ∧
      34*a + residueCost (k % 8) + 14*b < n ∧
      34*a + residueCost (k % 8) + 14*b + 2*c = n := by
  obtain ⟨hp₁, _, hn₁, hk₁⟩ := wordBound ht hn hs₁ hf₁
  obtain ⟨hp₂, _, hn₂, hk₂⟩ := wordBound ht hn hs₂ hf₂
  let W := max w₁ w₂
  have hp : W % 2 = k % 2 := by unfold W; omega
  have hc : 4*W + 7*k + 26 < 4*n := by unfold W; omega
  have hk : 8*W + 52 < 3*k := by unfold W; omega
  obtain ⟨hw, hr⟩ := rounding hp
  obtain ⟨hle, heq⟩ := rankBudget hk hr
  obtain ⟨hlt, c, hpts⟩ := pointBudget heven hc hr heq
  exact ⟨hle, fits_of_bound hp₁ (Nat.le_trans (Nat.le_max_left _ _) hw),
    fits_of_bound hp₂ (Nat.le_trans (Nat.le_max_right _ _) hw), _, c, heq, hlt, hpts⟩

#print axioms forbiddenSize
#print axioms wordBound
#print axioms rounding
#print axioms residueBound
#print axioms rankBudget
#print axioms pointBudget
#print axioms distribute
#print axioms fits_of_bound
#print axioms budget

end PairedBudget
