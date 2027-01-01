import EscapeCut
import EscapeLaw

/-! Resistance after a veto and a six-list of the original family.
Research directed by Fernando Moreno Ruiz. -/
open Finset Cobertura Seis Escape
namespace ExteriorChain
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {k T r u c : ℕ} {Y Z : Finset α} {S : Lista α}

theorem residual (hr : Resiste H (T+1)) (sz : Z.card ≤ T) :
    Resiste (Replies H Z) (T-Z.card+1) := by
  intro W w
  obtain ⟨F,f,d⟩ := hr (Z ∪ W) (by have := card_union_le Z W; omega)
  rw [disjoint_union_right] at d
  exact ⟨F,⟨f,d.1⟩,d.2⟩

theorem bill (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ Replies H Z, F.card ≤ k) (ok : Corta H S)
    (p1 : k+3+2*Z.card+2*u ≤ 2*T) (p2 : k+3+6*u ≤ 2*T)
    (cut : ∀ F ∈ H, Disjoint F Z → ¬ Next H (Common Y) u u F) :
    468*T ≤ 159*Y.card+(quad S).card+72*k+21*Z.card+159*(Z \ Y).card+1008*u+186 := by
  have rs := residual (Z:=Z) hr (by omega)
  let b := k+2*Y.card+2*(Z \ Y).card+14*u+2
  have one (F : Finset α) (f : F ∈ Replies H Z) :
      (F \ (Y \ Z)).card+6*T ≤ b := by
    have eq : F \ (Y \ Z) = F \ Y := by
      ext x
      have d : x ∈ F → x ∉ Z := fun hx => disjoint_left.mp f.2 hx
      simp only [mem_sdiff]
      tauto
    have kf := rank F f
    have sz := card_sdiff_add_card_inter F Y
    have rd : rounding (F ∩ Y).card ≤ 3 := by unfold rounding; split_ifs <;> omega
    have c := contact hp hr f.1 f.2 (Y:=Y) (u:=u) (by omega) (by omega) cut
    rw [eq]
    unfold b
    omega
  obtain ⟨F,f,_⟩ := rs ∅ (by simp)
  have floor := one F f
  have bound : ∀ E ∈ Replies H Z, (E \ (Y \ Z)).card ≤ b-6*T := by
    intro E e
    have := one E e
    omega
  have gain := Transfer.arbitrary (K:=Replies H Z) hp ok (fun _ h => h.1) rs bound
  have y := card_sdiff_add_card_inter Y Z
  have z := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at z
  unfold b at *
  omega

theorem chain (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ H, F.card ≤ k) (ok : Corta H S)
    (p1 : k+3+2*r+2*u ≤ 2*T) (p2 : k+3+6*u ≤ 2*T)
    (room : 159*Y.card+(quad S).card+72*k+180*r+1008*u+186 < 468*T) :
    Game H (Common Y) r u u := by
  intro Z z
  by_contra! h
  have cut : ∀ F ∈ H, Disjoint F Z → ¬ Next H (Common Y) u u F := by
    intro F f d n
    exact h F ⟨f,n⟩ d
  have b := bill hp hr (Z:=Z) (fun F f => rank F f.1) ok (by omega) p2 cut
  have vz : (Z \ Y).card ≤ Z.card := card_le_card sdiff_subset
  omega

theorem equal (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ H, F.card ≤ k) (ok : Corta H S)
    (cap : k+3+6*u ≤ 2*T) (ny : Y.card ≤ k+T+c)
    (room : 231*k+(quad S).card+159*c+1188*u+186 < 309*T) :
    Game H (Common Y) u u u :=
  chain hp hr rank ok (by omega) cap (by omega)

#print axioms residual
#print axioms bill
#print axioms chain
#print axioms equal
end ExteriorChain
