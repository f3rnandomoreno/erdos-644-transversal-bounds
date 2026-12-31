import ProjectionPick

/-!
Select the i points to be included and the l-i points to be omitted.
Incidence degrees are constant at each selection, so the strict density
survives. All witnesses are still indexed by their original (l+r)-sets.
-/
open Finset
namespace ExteriorReview.Density
variable {α : Type*} [DecidableEq α] {l r b p q i : ℕ}
variable {S : Finset α} {H : Set (Finset α)}

def frame (S T I Q U : Finset α) (l r : ℕ) :=
  U ⊆ S ∧ U.card = l+r ∧ T ⊆ U ∧ I ⊆ U \ T ∧ Q ⊆ S \ U

theorem phases (h : ∀ X ∈ H, X ⊆ S ∧ X.card = l)
    (pick : ∀ U ∈ S.powersetCard (l+r), ∃ X ∈ H, X ⊆ U)
    (size : l+r ≤ S.card) (hb : r ≤ b)
    (fit : b+i ≤ l+r) (res : l-i+(l+r) ≤ S.card)
    (ratio : (l+r).choose r * p < q * b.choose r) :
    ∃ (T I Q : Finset α) (A G : Finset (Finset α)),
      T.card = b ∧ I.card = i ∧ Q.card = l-i ∧
      (∀ U, U ∈ A ↔ frame S T I Q U l r) ∧
      (∀ U ∈ G, U ∈ A ∧ succeeds H U T) ∧
      p * A.card < q * G.card := by
  obtain ⟨T,ts,fst⟩ := first h pick size hb (by omega) ratio
  have bt := (mem_powersetCard.mp ts).2
  let A := links (S.powersetCard (l+r)) (fun U T => T ⊆ U) T
  let G := links (S.powersetCard (l+r)) (succeeds H) T
  have init {U : Finset α} : U ∈ A ↔ (U ⊆ S ∧ U.card = l+r) ∧ T ⊆ U := by
    simp only [A,link,mem_powersetCard]
  have sub : G ⊆ A := by
    intro U hu
    exact link.mpr ⟨(link.mp hu).1,(link.mp hu).2.1⟩
  let f := fun (U I : Finset α) => I ⊆ U \ T
  have reg : ∀ U ∈ A, (links (S.powersetCard i) (flip f) U).card = (l+r-b).choose i := by
    intro U hu
    obtain ⟨⟨us,ku⟩,tu⟩ := init.mp hu
    have eq : links (S.powersetCard i) (flip f) U = (U \ T).powersetCard i :=
      contained _ (sdiff_subset.trans us)
    rw [eq,card_powersetCard,card_sdiff_of_subset tu,ku,bt]
  obtain ⟨I,ic,low⟩ := preserve _ _ sub fst (Nat.choose_pos (by omega)) reg
  have sub' : links G f I ⊆ links A f I := by
    intro U hu
    exact link.mpr ⟨sub (link.mp hu).1,(link.mp hu).2⟩
  let g := fun (U Q : Finset α) => Q ⊆ S \ U
  have reg' : ∀ U ∈ links A f I, (links (S.powersetCard (l-i)) (flip g) U).card =
      (S.card-(l+r)).choose (l-i) := by
    intro U hu
    obtain ⟨⟨us,ku⟩,_⟩ := init.mp (link.mp hu).1
    have eq : links (S.powersetCard (l-i)) (flip g) U = (S \ U).powersetCard (l-i) :=
      contained _ sdiff_subset
    rw [eq,card_powersetCard,card_sdiff_of_subset us,ku]
  obtain ⟨Q,qc,last⟩ := preserve _ _ sub' low (Nat.choose_pos (by omega)) reg'
  refine ⟨T,I,Q,_,_,bt,(mem_powersetCard.mp ic).2,(mem_powersetCard.mp qc).2,?_,?_,last⟩
  · intro U
    simp only [link,init,f,g,frame,and_assoc]
  intro U hu
  obtain ⟨w,z⟩ := link.mp hu
  exact ⟨link.mpr ⟨sub' w,z⟩,(link.mp (link.mp w).1).2⟩

#print axioms phases
end ExteriorReview.Density
