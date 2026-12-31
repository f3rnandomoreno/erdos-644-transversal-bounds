import DualLow

/-!
The product lemma in Section 2 of Fernando Moreno Ruiz's energy.tex.
OpenAI Codex R9 formalization. The original paper credits OpenAI Codex
and its subagents for the arguments and Claude Code with Opus 5.6 and
5.5 for exploratory discussions of products and local configurations.
-/
namespace FractionalDual.Query.Product
open Finset
variable {α : Type*} [DecidableEq α]

def together (X Y : Finset α) (x y : α) : Prop :=
  (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)

def fits (X Y : Finset α) (p : Finset α × Finset α) : Prop :=
  p.2 ⊆ X ∪ Y ∧ ∀ x ∈ p.1, ∀ y ∈ p.2, together X Y x y

def load : List (Finset α × Finset α) → ℕ
  | [] => 0
  | (P,S) :: L => P.card + S.card + load L

theorem mono {X Y X' Y' : Finset α} {p : Finset α × Finset α}
    (f : fits X Y p) (l : X ⊆ X') (r : Y ⊆ Y') : fits X' Y' p := by
  refine ⟨f.1.trans (union_subset_union l r), ?_⟩
  intro x hx y hy
  rcases f.2 x hx y hy with h|h
  · exact .inl ⟨l h.1, l h.2⟩
  exact .inr ⟨r h.1, r h.2⟩

private theorem allRight (L : List (Finset α × Finset α)) :
    ∃ Y : Finset α, Y.card ≤ load L ∧ ∀ p ∈ L, fits ∅ Y p := by
  induction L with
  | nil => exact ⟨∅, by simp [load]⟩
  | cons p L ih =>
    obtain ⟨P,S⟩ := p
    obtain ⟨Y, hy, f⟩ := ih
    refine ⟨P ∪ S ∪ Y, ?_, ?_⟩
    · simp only [load]
      exact (Cobertura.tresCard ..).trans (Nat.add_le_add_left hy _)
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · exact ⟨subset_union_right.trans (subset_union_left.trans subset_union_right),
        fun _ hx _ hy => .inr ⟨mem_union_left _ (mem_union_left _ hx),
          mem_union_left _ (mem_union_right _ hy)⟩⟩
    exact mono (f q h) (Finset.Subset.refl _) subset_union_right

/-- Fill the first query until a group cannot fit. Only that group
can require a copy of its first side. Empty first sides are allowed. -/
theorem allocate (L : List (Finset α × Finset α)) (a b u : ℕ)
    (bound : ∀ p ∈ L, p.1.card ≤ u) (space : load L + u ≤ a + b) :
    ∃ X Y : Finset α, X.card ≤ a ∧ Y.card ≤ b ∧ ∀ p ∈ L, fits X Y p := by
  induction L generalizing a with
  | nil => exact ⟨∅,∅,by simp⟩
  | cons p L ih =>
    obtain ⟨P,S⟩ := p
    have pu : P.card ≤ u := bound (P,S) (List.mem_cons_self ..)
    simp only [load] at space
    by_cases first : P.card + S.card ≤ a
    · obtain ⟨X,Y,x,y,f⟩ := ih (a - (P.card + S.card))
        (fun p h => bound p (List.mem_cons_of_mem _ h)) (by omega)
      refine ⟨P ∪ S ∪ X, Y, (Cobertura.tresCard ..).trans (by omega), y, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl|h
      · exact ⟨subset_union_right.trans (subset_union_left.trans subset_union_left),
          fun _ hx _ hy => .inl ⟨mem_union_left _ (mem_union_left _ hx),
            mem_union_left _ (mem_union_right _ hy)⟩⟩
      exact mono (f q h) subset_union_right (Finset.Subset.refl _)
    by_cases small : a ≤ u
    · obtain ⟨Y, y, f⟩ := allRight ((P,S) :: L)
      simp only [load] at y
      exact ⟨∅, Y, by simp, by omega, f⟩
    obtain ⟨J, js, cj⟩ := exists_subset_card_eq (s := S) (n := a - P.card) (by omega)
    obtain ⟨Y, y, f⟩ := allRight L
    refine ⟨P ∪ J, P ∪ (S \ J) ∪ Y, (card_union_le ..).trans (by omega), ?_, ?_⟩
    · have h := Cobertura.tresCard P (S \ J) Y
      rw [card_sdiff_of_subset js] at h
      omega
    intro q hq
    rcases List.mem_cons.mp hq with rfl|h
    · constructor
      · intro z hz
        by_cases j : z ∈ J
        · exact mem_union_left _ (mem_union_right _ j)
        exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hz,j⟩)))
      intro x hx z hz
      by_cases j : z ∈ J
      · exact .inl ⟨mem_union_left _ hx, mem_union_right _ j⟩
      exact .inr ⟨mem_union_left _ (mem_union_left _ hx),
        mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hz,j⟩))⟩
    exact mono (f q h) (empty_subset _) subset_union_right

#print axioms allocate
end FractionalDual.Query.Product
