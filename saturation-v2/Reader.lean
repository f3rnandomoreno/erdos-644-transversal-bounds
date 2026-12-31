import Slack

/- Reader formulations. A pair is ordered only for counting. The ground
type need not be finite. All members of an admissible pair belong to the
six-row union because the maximum degree is at most four. -/
namespace Reader
open Finset
variable {α : Type*} [DecidableEq α]

def allowed (H : Set (Finset α)) (A : Fin 6 → Finset α) :=
  (∀ i, A i ∈ H) ∧ ∀ x, (univ.filter fun i => x ∈ A i).card ≤ 4

def high (A : Fin 6 → Finset α) :=
  (univ.biUnion A).filter fun x => (univ.filter fun i => x ∈ A i).card = 4

def active (A : Fin 6 → Finset α) :=
  (high A).biUnion fun x => univ.filter fun i => x ∈ A i

noncomputable def links (A : Fin 6 → Finset α) : Finset (α × α) := by
  classical
  exact ((univ.biUnion A) ×ˢ (univ.biUnion A)).filter
    fun p => ∀ i, p.1 ∈ A i ∨ p.2 ∈ A i

theorem link_eq (A : Fin 6 → Finset α) : links A = Layer.pairs (Seis.base A) A := by
  classical
  ext ⟨x,y⟩
  simp only [links,mem_filter,mem_product,Layer.pair_iff,Seis.Par,Seis.base,and_assoc]

theorem deletion (H : Set (Finset α)) (A : Fin 6 → Finset α) (d l r : ℕ)
    (uniform : ∀ F ∈ H, F.card = 4*d+l)
    (avoid : ∀ V : Finset α, V.card ≤ 3*d+l → ∃ F ∈ H, ∀ x ∈ F, x ∉ V)
    (ok : allowed H A)
    (first : ∀ B, allowed H B → (high A).card ≤ (high B).card)
    (second : ∀ B, allowed H B → (high B).card = (high A).card →
      (links A).card ≤ (links B).card)
    (four : (active A).card = 4) (q : (high A).card + r = 3*d)
    (gap : l+2*r < d) :
    3 ≤ r ∧ ∀ i ∈ active A,
      3*d+l < (((univ.biUnion A).filter
        fun x => 3 ≤ (univ.filter fun j => x ∈ A j).card) \ A i).card := by
  have res : Cobertura.Resiste H (3*d+l+1) := by
    intro V n
    obtain ⟨F,u,f⟩ := avoid V (by omega)
    exact ⟨F,u,disjoint_left.mpr f⟩
  simp only [link_eq] at second
  have best : Slack.BestSix H A := ⟨⟨ok,first⟩,second⟩
  exact ⟨(Slack.joint uniform res best four q gap).2,
         fun _ hi => Slack.positive uniform res best four q gap hi⟩

theorem complete (G : Finset α) (m : ℕ) (large : 2 ≤ m)
    (n : G.card = 7*m+2) (A : Fin 6 → Finset α)
    (ok : allowed {F | F ⊆ G ∧ F.card = 4*m+1} A)
    (first : ∀ B, allowed {F | F ⊆ G ∧ F.card = 4*m+1} B →
      (high A).card ≤ (high B).card)
    (second : ∀ B, allowed {F | F ⊆ G ∧ F.card = 4*m+1} B →
      (high B).card = (high A).card →
      (Layer.pairs G A).card ≤ (Layer.pairs G B).card) :
    (high A).card = 3*m ∧ (active A).card ≠ 4 :=
  Layer.reviewedLayer m large n ⟨⟨ok,first⟩,second⟩

#print axioms deletion
#print axioms complete
end Reader
