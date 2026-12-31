import Spreading

/-! Reader-side statements. No local lemma of the proof is used below. -/
namespace Reader
open Finset
variable {α : Type*} [DecidableEq α]

def Seven (H : Set (Finset α)) : Prop :=
  ∀ S : Finset (Finset α), (∀ E ∈ S, E ∈ H) → S.card ≤ 7 →
    ∃ x y : α, ∀ E ∈ S, x ∈ E ∨ y ∈ E

def Avoids (H : Set (Finset α)) (T : ℕ) : Prop :=
  ∀ W : Finset α, W.card ≤ T → ∃ E ∈ H, ∀ x ∈ E, x ∉ W

def Four (R : Fin 6 → Finset α) : Finset α :=
  (univ.biUnion R).filter fun z => (univ.filter fun i => z ∈ R i).card = 4

def Admissible (H : Set (Finset α)) (R : Fin 6 → Finset α) : Prop :=
  (∀ i, R i ∈ H) ∧ ∀ z, (univ.filter fun i => z ∈ R i).card ≤ 4

theorem forced_union (H : Set (Finset α)) (k T : ℕ)
    (uniform : ∀ E ∈ H, E.card = k) (p : Seven H) (r : Avoids H T)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    (A B : Finset α) (a : A ∈ H) (b : B ∈ H) (cap : 2*(A ∩ B).card ≤ k+1) :
    ∃ U ∈ H, ∃ V ∈ H, A ∩ B ∩ U = ∅ ∧
      3*T + 1 ≤ (A ∪ B ∪ U ∪ V).card + (k+1)/2 := by
  have res : Cobertura.Resiste H (T+1) := by
    intro W size
    obtain ⟨E,e,d⟩ := r W (by omega)
    exact ⟨E,e,disjoint_left.mpr d⟩
  obtain ⟨U,u,V,v,d,c⟩ := Spreading.wide_four (H := H) p res uniform margin tk a b (by omega)
  exact ⟨U,u,V,v,d,by omega⟩

theorem gap (H : Set (Finset α)) (k T q : ℕ)
    (uniform : ∀ E ∈ H, E.card = k) (p : Seven H) (r : Avoids H T)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    (pos : 0 < q)
    (lower : ∀ R, Admissible H R → q ≤ (Four R).card) :
    10*T + 2*q < 9*k := by
  have res : Cobertura.Resiste H (T+1) := by
    intro W size
    obtain ⟨E,e,d⟩ := r W (by omega)
    exact ⟨E,e,disjoint_left.mpr d⟩
  obtain ⟨R,mn,alt⟩ := Spreading.alternative (H := H) p res uniform margin tk
  have le : q ≤ (Seis.quad R).card := lower R mn.1
  omega

#print axioms forced_union
#print axioms gap
end Reader
