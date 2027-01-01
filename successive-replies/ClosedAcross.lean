import ClosedFixed

/-!
Expose the live frame only after securing a single family of rows.
This works for all compatible frames with a specified extra row E,
or, interchanging the roles, for all E on a specified frame.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
open Lock.Ordered (Across Good across)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r h b N c w k T q j : ℕ} {L E D S F X : Finset α} {K : Frame α}
variable {ok : ℕ → ℕ → Prop} {p : ℕ → ℕ}

theorem inherits (res : Resiste M (j+1)) (size : X.card+r ≤ j) :
    Resiste (Replies M X) (r+1) := by
  intro Z z
  obtain ⟨F,f,d⟩ := res (X ∪ Z) (by have := card_union_le X Z; omega)
  obtain ⟨a,b⟩ := disjoint_union_right.mp d
  exact ⟨F,⟨f,a⟩,b⟩

theorem transfer (sub : M ⊆ avoiding H S)
    (wide : h+w ≤ max ((4*T-3*k)/2+1) q) (stable : Stable M L h b ok)
    (f : F ∈ M) (e : E ∈ avoiding H S) (fx : Fixed H D S K k T q)
    (incl : E ∩ side K D ⊆ L) (W : Finset α) (cut : (F ∩ E ∩ side K D ∩ W).card ≤ w)
    (s t : ℕ) (fee : ok s t) : Next M (Heavy ((E ∩ side K D) \ W) b) s t F := by
  have pair := (fx.full.pair F (sub f) E e).1
  have same := fx.last
  subst D
  unfold Simultaneous.common at pair
  have cnt := card_sdiff_add_card_inter (F ∩ E ∩ side K K.d) W
  have eq : (F ∩ E ∩ side K K.d) \ W = F ∩ ((E ∩ side K K.d) \ W) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at cnt
  exact stable F f _ (sdiff_subset.trans incl) (by omega) s t fee

theorem uniform (sub : M ⊆ avoiding H S)
    (wide : h+w ≤ max ((4*T-3*k)/2+1) q) (cap : ∀ i < N, ∀ s t, ok s t → s+i*t ≤ p i)
    (mass : 2*L.card + loss b (N+1) < (N+1)*h) :
    ∃ X : Finset α, X.card ≤ total p N ∧
      ∀ F ∈ Replies M X, ∀ E ∈ avoiding H S, ∀ K : Frame α, Fixed H D S K k T q →
      E ∩ side K D ⊆ L → ∀ W : Finset α, (F ∩ E ∩ side K D ∩ W).card ≤ w →
      ∀ s t : ℕ, ok s t → Next (Replies M X) (Heavy ((E ∩ side K D) \ W) b) s t F := by
  obtain ⟨X,x,z⟩ := choose M cap mass
  have sm : Replies M X ⊆ avoiding H S := fun _ f => sub f.1
  exact ⟨X,x,fun _ f _ e _ fx => transfer sm wide z f e fx⟩

theorem repeated (sub : M ⊆ avoiding H S)
    (e : E ∈ avoiding H S) (wide : h+w ≤ max ((4*T-3*k)/2+1) q)
    (mass : 2*E.card + loss b (N+1) < (N+1)*h) (s t : ℕ) :
    ∃ X : Finset α, X.card ≤ charge s t N ∧
      ∀ F ∈ Replies M X, ∀ K : Frame α, Fixed H D S K k T q →
      ∀ W : Finset α, (F ∩ E ∩ side K D ∩ W).card ≤ w →
        Next (Replies M X) (Heavy ((E ∩ side K D) \ W) b) s t F := by
  obtain ⟨X,x,z⟩ := uniform (D:=D) sub wide (ok:=fun a d => a=s ∧ d=t)
    (p:=fun i => s+i*t) (fun i _ a d ad => by simp [ad.1,ad.2]) mass
  rw [linear] at x
  exact ⟨X,x,fun F f K fx W cut => z F f E e K fx inter_subset_left W cut s t ⟨rfl,rfl⟩⟩

#print axioms inherits
#print axioms transfer
#print axioms uniform
#print axioms repeated
end Lock.Closed
