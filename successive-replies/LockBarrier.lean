import EscapeBoard

/-!
Forcing all later queries to contain S is expensive. Even if actual
replies avoid S without being asked to, one literal star of a board
must pay for escape from every support containing its anchor.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Escape
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T k j c r s t : ℕ} {D F G R S Y U : Finset α} {M : Board α}

theorem opposite {X Z : Finset α} (cov : D ⊆ X ∪ Z) (left : S ⊆ X) (right : S ⊆ Z)
    (cx : X.card + r ≤ T) (cz : Z.card + r ≤ T) :
    D.card + S.card + 2*r ≤ 2*T := by
  have cap := card_le_card cov
  have inc := card_le_card (subset_inter left right)
  have := card_union_add_card_inter X Z
  omega

theorem forced (cov : M.Covers D Y) (fit : M.Fits T r s t)
    (a : S ⊆ M.x02) (b : S ⊆ M.x13) (e : S ⊆ M.x03) (f : S ⊆ M.x12) :
    D.card + S.card + 4*max s t ≤ 2*T := by
  have p : D ⊆ M.x02 ∪ M.x13 := by
    intro x h
    have := cov.1 h
    simp only [Board.x02,Board.x13,mem_union] at this ⊢
    tauto
  have q : D ⊆ M.x03 ∪ M.x12 := by
    intro x h
    have := cov.1 h
    simp only [Board.x03,Board.x12,mem_union] at this ⊢
    tauto
  obtain ⟨_,_,u,v,w,z⟩ := fit
  have l := opposite p a b u v
  have h := opposite q e f w z
  omega

set_option maxHeartbeats 650000 in
theorem avoids (cov : M.Covers D Y) (hit : Live H D Y M F G R) :
    Disjoint D (F ∩ G ∩ R) := by
  obtain ⟨Q,⟨⟨_,d01⟩,⟨_,d23⟩,⟨_,d02⟩,⟨_,d13⟩,⟨_,d03⟩,⟨_,d12⟩⟩,_,_,_,_,path,_⟩ := hit
  apply disjoint_left.mpr
  intro x xd hx
  have inD := cov.1 xd
  simp only [disjoint_left,Board.x01,Board.x23,Board.x02,Board.x13,Board.x03,Board.x12,
    mem_union,mem_inter] at d01 d23 d02 d13 d03 d12 inD hx
  rcases path with ⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩|⟨_,rfl,rfl,rfl⟩ <;>
    grind

theorem omission (du : D ⊆ U) (sd : S ⊆ D) (size : S.card+j=T)
    (un : F.card=k) (free : Disjoint F S) (small : U.card ≤ k+T+c) :
    ((D \ S) \ F).card ≤ c+j+(F \ U).card := by
  have sub : (D \ S) \ F ⊆ U \ (S ∪ (F ∩ U)) := by
    intro x h
    obtain ⟨d,n⟩ := mem_sdiff.mp h
    obtain ⟨xd,ns⟩ := mem_sdiff.mp d
    exact mem_sdiff.mpr ⟨du xd,by simp [ns,n]⟩
  have le := card_le_card sub
  rw [card_sdiff_of_subset (union_subset (sd.trans du) inter_subset_right),
      card_union_of_disjoint (free.symm.mono_right inter_subset_left)] at le
  have sum := card_sdiff_add_card_inter F U
  omega

theorem necessary (du : D ⊆ U) (sd : S ⊆ D) (size : S.card+j=T)
    (dk : D.card=k) (kf : F.card=k) (kg : G.card=k) (kr : R.card=k)
    (f : Disjoint F S) (g : Disjoint G S) (o : Disjoint R S)
    (small : U.card ≤ k+T+c) (empty : Disjoint D (F ∩ G ∩ R)) :
    k ≤ T + 3*c + 2*j + (F \ U).card + (G \ U).card + (R \ U).card := by
  have a := omission du sd size kf f small
  have b := omission du sd size kg g small
  have e := omission du sd size kr o small
  have cover : D \ S ⊆ ((D \ S) \ F) ∪ ((D \ S) \ G) ∪ ((D \ S) \ R) := by
    intro x h
    have n := disjoint_left.mp empty (mem_sdiff.mp h).1
    simp only [mem_sdiff,mem_union,mem_inter] at h n ⊢
    tauto
  have l := (card_le_card cover).trans (tresCard _ _ _)
  have := card_sdiff_add_card_eq_card sd
  omega

theorem literal (cov : M.Covers D Y) (hit : Live H D Y M F G R)
    (du : D ⊆ U) (sd : S ⊆ D) (size : S.card+j=T)
    (dk : D.card=k) (kf : F.card=k) (kg : G.card=k) (kr : R.card=k)
    (f : Disjoint F S) (g : Disjoint G S) (o : Disjoint R S)
    (small : U.card ≤ k+T+c) :
    k ≤ T + 3*c + 2*j + (F \ U).card + (G \ U).card + (R \ U).card :=
  necessary du sd size dk kf kg kr f g o small (avoids cov hit)

#print axioms forced
#print axioms avoids
#print axioms necessary
#print axioms literal
end Lock
