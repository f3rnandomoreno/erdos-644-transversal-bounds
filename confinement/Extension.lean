import Confinement

/-!
Large four-row unions at every prescribed first row, and their
consequence for positive six-row minima. No finiteness of the ground
type or of the family is assumed. Fernando Moreno Ruiz, project lead.
-/

namespace Extension
open Finset Cobertura Seis Confinement
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B W : Finset α} {k T N ρ s l h : ℕ}

/-- Two blocks of size s−e, with e the unused capacity in the triple. -/
theorem clash (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (a : A ∈ H) (b : B ∈ H) (w : W ∈ H) (ab : (A ∩ B).card + T ≤ k)
    (aw : (A ∩ W).card ≤ s) (low : s ≤ (A ∩ W).card + ρ)
    (price : s+k+ρ = 2*T) (slack : 2*s+h=k) (pos : 0<h)
    (room : T+8*h ≤ k+4) (gap : 14*h ≤ ρ+8)
    (full : k+T+ρ+2 ≤ (A ∪ B ∪ W).card + 3*h)
    (bound : ∀ D ∈ H, (A ∪ B ∪ W ∪ D).card ≤ k+T+ρ) : False := by
  let Y := A ∪ B ∪ W
  let e := k+T+ρ-Y.card
  have ay : A ⊆ Y := subset_union_left.trans subset_union_left
  have wy : W ⊆ Y := subset_union_right
  have upper : Y.card ≤ k+T+ρ := (card_le_card (show Y ⊆ Y ∪ W from
    subset_union_left)).trans (bound W w)
  have lower : k+T ≤ Y.card := by
    have := card_union_add_card_inter A B
    have := card_le_card (show A ∪ B ⊆ Y from subset_union_left)
    have ka := un A a
    have kb := un B b
    omega
  have fill : Y.card+e=k+T+ρ := by unfold e; omega
  have esc : ∀ D ∈ H, (D \ Y).card ≤ e := by
    intro D d
    have big : (Y ∪ D).card ≤ k+T+ρ := bound D d
    have t := card_sdiff_add_card D Y
    rw [union_comm D] at t
    omega
  change k+T+ρ+2 ≤ Y.card + 3*h at full
  let R := s-e
  have size : R+e=s := by unfold R; omega
  have cy : Y.card ≤ k+T+(ρ-e) := by omega
  obtain ⟨G,g,alt⟩ := PairGap.contact (R := R) hr un a w ay wy cy esc
    (by omega) (by omega) (by omega)
  rcases alt with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact PairGap.interior_forbidden hp hr un a g ay cy esc
      (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact PairGap.interior_forbidden hp hr un w g wy cy esc
      (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A bound for quartets through A with an empty first triple. -/
theorem price (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (a : A ∈ H)
    (bound : ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ N) :
    83*T+8 < 27*N+15*k ∨ 47*T+4 < 16*N+7*k := by
  obtain ⟨B,b,ab⟩ := Spreading.distant hr un tk a
  obtain ⟨U,u,V,v,z,large⟩ := Spreading.wide_four hp hr un margin tk a b (by omega)
  have old := bound B b U u V v (disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact z))
  by_contra! no
  rcases no with ⟨first,second⟩
  let ρ := N-(k+T)
  have n : k+T+ρ=N := by unfold ρ; omega
  let s := 2*T-k-ρ
  let l := T+s-k
  let h := 2*ρ+3*k-4*T
  have e1 : s+k+ρ=2*T := by unfold s; omega
  have e2 : k+l=T+s := by unfold l; omega
  have e3 : 2*s+h=k := by unfold h; omega
  have p : Scope H A k T ρ s l h := by
    refine ⟨un,hp,hr,?_,by omega,by omega,e2,e1,⟨by omega,by omega⟩,
      by omega,by omega,by omega,by omega⟩
    intro F C D f c d fc
    rw [n]
    exact bound F f C c D d fc
  obtain ⟨W,w,wp,aw,lo,full⟩ := confine p a b ab
  apply clash hp hr un a b w ab aw lo e1 e3 (by omega) (by omega) (by omega) full
  intro D d
  rw [n]
  exact bound B b W w D d wp

/-- This conclusion applies to every row, independently of the minimum. -/
theorem four (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (a : A ∈ H) :
    ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H, A ∩ B ∩ C = ∅ ∧
      (83*T+8 < 27*(A ∪ B ∪ C ∪ D).card + 15*k ∨
       47*T+4 < 16*(A ∪ B ∪ C ∪ D).card + 7*k) := by
  by_contra! bad
  let N := min ((83*T+8-15*k)/27) ((47*T+4-7*k)/16)
  have bound : ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      Disjoint C (A ∩ B) → (A ∪ B ∪ C ∪ D).card ≤ N := by
    intro B b C c D d bc
    have := bad B b C c D d (disjoint_iff_inter_eq_empty.mp bc.symm)
    unfold N
    omega
  have alt := price hp hr un margin tk a bound
  unfold N at alt
  omega

theorem six (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    {R : Lista α} (mn : Minima H R) (pos : 0 < (quad R).card) :
    137*T+27*(quad R).card+8 < 123*k ∨
    79*T+16*(quad R).card+4 < 71*k := by
  have old := Spreading.strict_pressure hp hr un margin tk mn pos
  obtain ⟨A,a,_⟩ := hr ∅ (by simp)
  obtain ⟨B,b,C,c,D,d,z,alt⟩ := four hp hr un margin tk a
  have pr := NucleoMenor.amplitud hr un a b c d mn (by omega)
    (by rw [z,empty_inter,card_empty]; exact pos)
  omega

theorem slope (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (upper : 59*T+20 ≤ 51*k)
    {R : Lista α} (mn : Minima H R) (pos : 0 < (quad R).card) :
    137*T+27*(quad R).card+8 < 123*k := by
  have := six hp hr un margin tk mn pos
  omega

#print axioms clash
#print axioms price
#print axioms four
#print axioms six
#print axioms slope

end Extension
