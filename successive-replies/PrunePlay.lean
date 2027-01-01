import PrunePrice

/-!
Arbitrary adaptive depth with geometric loss. A single set of retained
points works simultaneously for every initial target and depth.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Prune
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
open Lock.Closed (Permitted)
variable {α : Type*} [DecidableEq α] {M H : Set (Finset α)}
variable {a b k T q j r n h v w : ℕ} {L U P X Y D S F G E Z W : Finset α}
variable {K : Frame α}

def Play (M : Set (Finset α)) (a b h : ℕ) : ℕ → Finset α → Prop
  | 0, P => h ≤ P.card
  | n+1, P => ∀ W Z : Finset α,
      2*(P ∩ W).card ≤ P.card → 2*(a*Z.card) ≤ P.card →
      ∃ G ∈ M, Disjoint G Z ∧ P.card < 2*(b*(G ∩ (P \ W)).card) ∧
        Play M a b h n (G ∩ (P \ W))

theorem Spread.step (good : Spread M U a b) (pu : P ⊆ U) (len : 0 < P.card)
    (er : 2*(P ∩ W).card ≤ P.card) (veto : 2*(a*Z.card) ≤ P.card) :
    ∃ G ∈ M, Disjoint G Z ∧ P.card < 2*(b*(G ∩ (P \ W)).card) := by
  have count := card_sdiff_add_card_inter P W
  obtain ⟨G,g,d,keep⟩ := good (P \ W) (sdiff_subset.trans pu)
    (card_pos.mp (by omega)) Z (by omega)
  exact ⟨G,g,d,by omega⟩

theorem Spread.play (good : Spread M U a b) (pu : P ⊆ U)
    (pb : 0 < b) (ph : 0 < h) (size : (2*b)^n*h ≤ P.card) :
    Play M a b h n P := by
  induction n generalizing P with
  | zero => simpa [Play] using size
  | succ n ih =>
    intro W Z er veto
    have pos : 0 < (2*b)^(n+1)*h := Nat.mul_pos (Nat.pow_pos (by omega)) ph
    obtain ⟨G,g,d,keep⟩ := good.step pu (by omega) er veto
    refine ⟨G,g,d,keep,ih (inter_subset_right.trans (sdiff_subset.trans pu)) ?_⟩
    rw [pow_succ',Nat.mul_assoc] at size
    rw [← Nat.mul_assoc] at keep
    exact Nat.le_of_mul_le_mul_left (size.trans keep.le) (by omega)

theorem Record.begins (st : Record M L U b) (good : Spread M U a b)
    (f : F ∈ M) (pl : P ⊆ F ∩ L) (pb : 0 < b) (ph : 0 < h)
    (size : b*((2*b)^n*h) + L.card ≤ b*P.card + U.card) :
    Play M a b h n (P ∩ U) := by
  have bound := st.trace f pl
  apply good.play inter_subset_right pb ph
  exact Nat.le_of_mul_le_mul_left (by omega) pb

#print axioms Spread.step
#print axioms Spread.play
#print axioms Record.begins
end Lock.Prune
