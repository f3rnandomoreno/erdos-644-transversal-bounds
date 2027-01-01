import ClosedChain

/-!
A surviving set of points on which every nonempty subset supports
a reply. The veto charge scales with the size of that subset.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Prune
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
open Lock.Closed (Permitted)
variable {α : Type*} [DecidableEq α] {M H : Set (Finset α)}
variable {a b k T q j r n h v w : ℕ} {L U P X Y D S F G E Z W : Finset α}
variable {K : Frame α}

def Spread (M : Set (Finset α)) (U : Finset α) (a b : ℕ) :=
  ∀ P ⊆ U, P.Nonempty → ∀ Z : Finset α, a*Z.card ≤ P.card →
    ∃ G ∈ M, Disjoint G Z ∧ P.card < b*(G ∩ P).card

structure Record (M : Set (Finset α)) (L U : Finset α) (b : ℕ) : Prop where
  inside : U ⊆ L
  loss : ∀ F ∈ M, b*(F ∩ (L \ U)).card ≤ L.card - U.card

def Good (M : Set (Finset α)) (L : Finset α) (a b : ℕ) :=
  ∃ U, Record M L U b ∧ Spread M U a b

theorem initial (M : Set (Finset α)) (L : Finset α) (b : ℕ) :
    Record M L L b := by
  exact ⟨Subset.rfl,fun _ _ => by simp⟩

theorem Record.after (st : Record (Replies M X) L U b) (xy : X ⊆ Y) :
    Record (Replies M Y) L U b :=
  ⟨st.inside,fun F f => st.loss F ⟨f.1,f.2.mono_right xy⟩⟩

theorem shrink (st : Record (Replies M X) L U b)
    (bad : ¬Spread (Replies M X) U a b) :
    ∃ Y V, X ⊆ Y ∧ V.card < U.card ∧
      a*Y.card + V.card ≤ a*X.card + U.card ∧ Record (Replies M Y) L V b := by
  unfold Spread at bad
  push Not at bad
  obtain ⟨P,pu,p,Z,z,no⟩ := bad
  let V := U \ P
  have size : V.card + P.card = U.card := by
    simpa [inter_eq_right.mpr pu,V] using card_sdiff_add_card_inter U P
  have less := card_pos.mpr p
  have fee := Nat.mul_le_mul_left a (card_union_le X Z)
  rw [Nat.mul_add] at fee
  refine ⟨X ∪ Z,V,subset_union_left,by omega,by omega,
    sdiff_subset.trans st.inside,?_⟩
  intro F f
  obtain ⟨dx,dz⟩ := disjoint_union_right.mp f.2
  have old := st.loss F ⟨f.1,dx⟩
  have now := no F ⟨f.1,dx⟩ dz
  have inc : F ∩ (L \ V) ⊆ (F ∩ (L \ U)) ∪ (F ∩ P) := by
    intro x hx
    simp only [V,mem_inter,mem_union,mem_sdiff] at hx ⊢
    tauto
  have count := Nat.mul_le_mul_left b ((card_le_card inc).trans (card_union_le _ _))
  rw [Nat.mul_add] at count
  have base := card_le_card st.inside
  omega

#print axioms initial
#print axioms Record.after
#print axioms shrink
end Lock.Prune
