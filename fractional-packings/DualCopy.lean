import DualProbes

/-!
Second option for the final pair of vetoes. Copy K into the second
veto and remove CE from the first. This gains twice the triple contact
when accounting for C, E and F. OpenAI Codex R9 independent audit.
-/
namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D E F U V : Finset α}
variable {H : Set (Finset α)} {x y : α} {T : ℕ}

def dup1 (C B D E F U : Finset α) :=
  side C B D ∪ ((B ∩ D) ∩ E) ∪ ((C ∩ F) \ E) ∪ U
def dup2 (C B D E V : Finset α) :=
  side C B D ∪ (B ∩ D) ∪ (C ∩ E) ∪ V

theorem Free.dupCover (L : Free A C B D E F) (split : (E ∩ F) \ C ⊆ U ∪ V)
    (c : x ∈ C ∨ y ∈ C)
    (b : x ∈ B ∨ y ∈ B) (d : x ∈ D ∨ y ∈ D) (e : x ∈ E ∨ y ∈ E) (f : x ∈ F ∨ y ∈ F) :
    (x ∈ dup1 C B D E F U ∧ y ∈ dup1 C B D E F U) ∨
    (x ∈ dup2 C B D E V ∧ y ∈ dup2 C B D E V) := by
  have hx := L.localFacts x
  have hy := L.localFacts y
  have sx : x ∈ (E ∩ F) \ C → x ∈ U ∪ V := fun h => split h
  have sy : y ∈ (E ∩ F) \ C → y ∈ U ∪ V := fun h => split h
  simp only [dup1,dup2,side,mem_inter,mem_union,mem_sdiff] at sx sy ⊢
  grind

private theorem fourCost (A B C D : Finset α) :
    (A ∪ B ∪ C ∪ D).card ≤ A.card+B.card+C.card+D.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (tresCard ..) _)

theorem Free.duplicate (L : Free A C B D E F) (hp : P7 H) (hr : Resiste H (T+1))
    (c : C ∈ H) (b : B ∈ H) (d : D ∈ H) (e : E ∈ H) (f : F ∈ H)
    (first : (side C B D).card+((B ∩ D) ∩ E).card+(C ∩ F).card ≤ T+((E ∩ F) ∩ C).card)
    (last : (side C B D).card+(B ∩ D).card+(C ∩ E).card ≤ T)
    (total : 2*(side C B D).card+(B ∩ D).card+((B ∩ D) ∩ E).card+
      (C ∩ F).card+(C ∩ E).card+(E ∩ F).card ≤ 2*T+2*((E ∩ F) ∩ C).card) : False := by
  have q := card_sdiff_add_card_inter (C ∩ F) E
  have j := card_sdiff_add_card_inter (E ∩ F) C
  have eq : (C ∩ F) ∩ E = (E ∩ F) ∩ C := by
    ext x
    simp only [mem_inter]
    grind
  rw [eq] at q
  exact twoQueries hp hr c b d e f ((E ∩ F) \ C) (dup1 C B D E F) (dup2 C B D E)
    _ _ (fun U => fourCost ..) (fun V => fourCost ..)
    (fun U V z _ _ => L.dupCover z) (by omega) last (by omega)

#print axioms Free.dupCover
#print axioms Free.duplicate
end FractionalDual.Query
