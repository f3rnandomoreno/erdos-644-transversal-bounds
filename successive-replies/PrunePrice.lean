import PruneSet

/-!
The retained points cost at most one veto per a discarded points.
The same proof can be run alongside any of the earlier tests.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Prune
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
open Lock.Closed (Permitted)
variable {α : Type*} [DecidableEq α] {M H : Set (Finset α)}
variable {a b k T q j r n h v w : ℕ} {L U P X Y D S F G E Z W : Finset α}
variable {K : Frame α}

theorem retain (M : Set (Finset α)) (L : Finset α) (a b : ℕ) :
    ∃ X U, a*X.card + U.card ≤ L.card ∧
      Record (Replies M X) L U b ∧ Spread (Replies M X) U a b := by
  suffices ∀ z, ∀ X U : Finset α, U.card = z → a*X.card + U.card ≤ L.card →
      Record (Replies M X) L U b →
      ∃ Y V, a*Y.card + V.card ≤ L.card ∧
      Record (Replies M Y) L V b ∧ Spread (Replies M Y) V a b by
    exact this L.card ∅ L rfl (by simp) (initial _ _ _)
  intro z
  induction z using Nat.strong_induction_on with
  | ind z ih =>
    intro X U len size st
    by_cases ok : Spread (Replies M X) U a b
    · exact ⟨X,U,size,st,ok⟩
    obtain ⟨Y,V,_,lt,fee,after⟩ := shrink st ok
    exact ih V.card (by omega) Y V rfl (by omega) after

theorem test (M : Set (Finset α)) (L : Finset α) (pos : 0 < a) (b : ℕ) :
    Permitted (fun X => Good (Replies M X) L a b) (L.card/a) L.card := by
  let I := fun (X : Finset α) (d z : ℕ) =>
    ∃ U, Record (Replies M X) L U b ∧ U.card = z ∧ d = z / a
  refine ⟨I,⟨L,initial _ _ _,rfl,rfl⟩,?_,?_⟩
  · intro X Y xy d z st
    obtain ⟨U,state,size,fee⟩ := st
    exact ⟨U,state.after xy,size,fee⟩
  intro X d z st fail
  obtain ⟨U,state,size,fee⟩ := st
  obtain ⟨Y,V,xy,lt,price,after⟩ := shrink state
    (a:=a) (fun done => fail ⟨U,state,done⟩)
  refine ⟨Y,V.card/a,V.card,xy,?_,by omega,V,after,rfl,rfl⟩
  have large := Nat.div_le_div_right (c:=a) price
  rw [Nat.mul_add_div pos,Nat.mul_add_div pos] at large
  simpa only [fee,←size] using large

theorem Record.trace (st : Record M L U b) (f : F ∈ M)
    (pl : P ⊆ F ∩ L) :
    b*P.card + U.card ≤ b*(P ∩ U).card + L.card := by
  have inc : P \ U ⊆ F ∩ (L \ U) := by
    intro x hx
    obtain ⟨xp,xu⟩ := mem_sdiff.mp hx
    obtain ⟨xf,xl⟩ := mem_inter.mp (pl xp)
    exact mem_inter.mpr ⟨xf,mem_sdiff.mpr ⟨xl,xu⟩⟩
  have bd := (Nat.mul_le_mul_left b (card_le_card inc)).trans (st.loss F f)
  have size := card_le_card st.inside
  rw [← card_sdiff_add_card_inter P U, Nat.mul_add]
  omega

#print axioms retain
#print axioms test
#print axioms Record.trace
end Lock.Prune
