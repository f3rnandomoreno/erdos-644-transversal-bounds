import Erdos644.Canonico
import Erdos644.Alcanzables

namespace Erdos644

open Finset Alcanzables

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The first edge and the point are chosen after the reduction.
theorem critical_scale (H : Finset (Finset V)) (k : ℕ) (hu : IsUniform H k) (p7 : P7 H)
    (margin : 3 * k + 68 ≤ 4 * tau H) :
    ∃ k' n, ∃ G : Finset (Finset (Fin n)), k' ≤ k ∧ IsUniform G k' ∧ P7 G ∧ tau G = tau H ∧
      (∀ E ∈ G, tau (G.erase E) < tau G) ∧ k' + tau G ≤ n ∧ (∀ x y, ¬ Domina G x y) ∧
      ∀ E ∈ G, ∃ T : Finset (Fin n), T.card + 1 = tau G ∧ Disjoint E T ∧
      IsTransversal (G.erase E) T ∧
      ∀ x ∈ E, let b := (4*tau G - 3*k' - 40)/28
               ∃ D : Finset (Fin n), ∃ A : Finset (Finset (Fin n)),
               x ∈ D ∧ D.card + b ≤ tau G ∧ (D \ T).card ≤ 3*((k'+6)/7)+3*b+1 ∧
               A ⊆ G ∧ b ≤ tau A ∧ ∀ F ∈ A, b < (F \ (T ∪ E)).card ∧ Llega G T E x D b F := by
  obtain ⟨k', n, G, hk, u, p, ht, crit, hn, red⟩ :=
    canonico_reducido H k hu p7 (by omega)
  refine ⟨k',n,G,hk,u,p,ht,crit,hn,red,?_⟩
  intro E he
  obtain ⟨T, hits, size⟩ := exists_min_transversal (G.erase E)
    (fun F hF => P7_nonempty p F (mem_of_mem_erase hF))
  have small := crit E he
  have hd : Disjoint E T := by
    by_contra neg
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.mp neg
    have hr : IsTransversal G T := by
      intro F hF
      by_cases eq : F = E
      · exact ⟨z, hz', eq.symm ▸ hz⟩
      · exact hits F (mem_erase.mpr ⟨eq,hF⟩)
    have := tau_le_card hr
    omega
  obtain ⟨z,hz⟩ := P7_nonempty p E he
  have plus : T.card + 1 = tau G := by
    have hr : IsTransversal G (insert z T) := by
      intro F hF
      by_cases eq : F = E
      · exact ⟨z, mem_insert_self _ _, eq.symm ▸ hz⟩
      · obtain ⟨y,hy,hy'⟩ := hits F (mem_erase.mpr ⟨eq,hF⟩)
        exact ⟨y,mem_insert_of_mem hy,hy'⟩
    have := (tau_le_card hr).trans (card_insert_le _ _)
    omega
  refine ⟨T,plus,hd,hits,?_⟩
  intro x hx
  have hcard := u E he
  have result := escala p he hd hx plus (by omega)
  rw [hcard] at result
  exact result

end Erdos644
