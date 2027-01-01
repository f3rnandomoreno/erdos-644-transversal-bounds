import OrderedPrices
import LockExceptions

/-!
One exceptional transversal for all target sets and all admissible
prices. Then the first reply can be selected before the frame itself.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Ordered
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r h b N c w k T q j : ℕ} {L E D S F : Finset α} {K : Frame α}

theorem exceptional (M : Set (Finset α)) (N c : ℕ)
    (mass : 2*L.card + loss b (N+1) < (N+1)*h) :
    ∃ X : Finset α, X.card ≤ N*c/2 ∧
      ∀ F ∈ M, Disjoint F X → F ∈ Good M L h b N c := by
  let Q := {F | F ∈ M ∧ F ∉ Good M L h b N c}
  have sub : Q ⊆ M := fun _ e => e.1
  have stop : ¬ Resiste Q (N*c/2+1) := by
    intro res
    obtain ⟨F,⟨f,n⟩,_⟩ := allPrices res (r:=0) (c:=c) (by omega) mass ∅ (by simp)
    exact f.2 ⟨f.1,fun P pl v s t st => nextMono sub (n P pl v s t st)⟩
  obtain ⟨X,x,z⟩ := failed stop
  refine ⟨X,x,?_⟩
  intro F f sep
  by_contra no
  exact z F ⟨f,no⟩ sep

def Across (H M : Set (Finset α)) (D S E : Finset α) (k T q w b N c : ℕ)
    (F : Finset α) :=
  ∀ K : Frame α, Fixed H D S K k T q →
  ∀ W : Finset α, (F ∩ E ∩ side K D ∩ W).card ≤ w →
  ∀ s t : ℕ, 2*s+N*t ≤ c+t → Next M (Heavy ((E ∩ side K D) \ W) b) s t F

theorem across (sub : M ⊆ avoiding H S) (e : E ∈ avoiding H S)
    (good : F ∈ Good M E h b N c)
    (wide : h+w ≤ max ((4*T-3*k)/2+1) q) :
    Across H M D S E k T q w b N c F := by
  intro K fx W cut s t st
  have pair := (fx.full.pair F (sub good.1) E e).1
  have same := fx.last
  subst D
  unfold Simultaneous.common at pair
  have cnt := card_sdiff_add_card_inter (F ∩ E ∩ side K K.d) W
  have eq : (F ∩ E ∩ side K K.d) \ W = F ∩ ((E ∩ side K K.d) \ W) := by
    ext x
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [eq] at cnt
  exact good.2 _ (sdiff_subset.trans inter_subset_left) (by omega) s t st

theorem everyFrame (sub : M ⊆ avoiding H S) (e : E ∈ avoiding H S)
    (res : Resiste M (j+1)) (room : 2*r+N*c ≤ 2*j+1)
    (wide : h+w ≤ max ((4*T-3*k)/2+1) q)
    (mass : 2*E.card + loss b (N+1) < (N+1)*h) :
    Resiste {F | F ∈ M ∧ Across H M D S E k T q w b N c F} (r+1) := by
  intro X x
  obtain ⟨F,f,dx⟩ := allPrices res room mass X x
  exact ⟨F,⟨f.1,across sub e f wide⟩,dx⟩

theorem oneCover (sub : M ⊆ avoiding H S) (e : E ∈ avoiding H S) (N c : ℕ)
    (wide : h+w ≤ max ((4*T-3*k)/2+1) q)
    (mass : 2*E.card + loss b (N+1) < (N+1)*h) :
    ∃ X : Finset α, X.card ≤ N*c/2 ∧
      ∀ F ∈ M, Disjoint F X → Across H M D S E k T q w b N c F := by
  obtain ⟨X,x,z⟩ := exceptional M N c mass
  exact ⟨X,x,fun F f d => across sub e (z F f d) wide⟩

#print axioms exceptional
#print axioms across
#print axioms everyFrame
#print axioms oneCover
end Lock.Ordered
