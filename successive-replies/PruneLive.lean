import PrunePlay

/-!
Prescribe the finite set of points before all costs, initial rows
and live frames. One only needs to know how much of a trace it sees.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Prune
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
open Lock.Closed (Permitted)
variable {α : Type*} [DecidableEq α] {M H : Set (Finset α)}
variable {a b k T q j r n h v w : ℕ} {L U P X Y D S F G E Z W : Finset α}
variable {K : Frame α}

theorem live (st : Record M L U b) (good : Spread M U a b)
    (f : F ∈ M) (pb : 0 < b) (ph : 0 < h)
    (size : b*((2*b)^n*h) + L.card ≤ b*(F ∩ E ∩ side K D ∩ L).card + U.card) :
    Play M a b h n (F ∩ E ∩ side K D ∩ U) := by
  have inc : F ∩ E ∩ side K D ∩ L ⊆ F ∩ L := by
    intro x hx
    simp only [mem_inter] at hx ⊢
    tauto
  have same : F ∩ E ∩ side K D ∩ L ∩ U = F ∩ E ∩ side K D ∩ U := by
    rw [inter_assoc, inter_eq_right.mpr st.inside]
  rw [← same]
  exact st.begins good f inc pb ph size

theorem frames (M : Set (Finset α)) (L : Finset α) (a b : ℕ) (pb : 0 < b)
    (sub : M ⊆ avoiding H S) :
    ∃ X U, a*X.card + U.card ≤ L.card ∧ U ⊆ L ∧
      ∀ F ∈ Replies M X, ∀ E ∈ avoiding H S, ∀ K : Frame α, Fixed H D S K k T q →
      E ∩ side K D ⊆ L → ∀ n h : ℕ, 0 < h →
      b*((2*b)^n*h) + L.card ≤ b*max ((4*T-3*k)/2+1) q + U.card →
        Play (Replies M X) a b h n (F ∩ E ∩ side K D ∩ U) := by
  obtain ⟨X,U,fee,st,good⟩ := retain M L a b
  refine ⟨X,U,fee,st.inside,?_⟩
  intro F f E e K fx inc n h ph size
  apply live st good f pb ph
  have pair := (fx.full.pair F (sub f.1) E e).1
  have eq := fx.last
  subst D
  unfold Simultaneous.common at pair
  have incl : F ∩ E ∩ side K K.d ⊆ L := by
    intro x hx
    apply inc
    simp only [mem_inter] at hx ⊢
    tauto
  rw [inter_eq_left.mpr incl]
  exact size.trans (Nat.add_le_add_right (Nat.mul_le_mul_left b (by omega)) _)

#print axioms live
#print axioms frames
end Lock.Prune
