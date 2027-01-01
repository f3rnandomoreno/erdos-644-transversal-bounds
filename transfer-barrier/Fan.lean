import Guard
open Finset Cobertura Seis
namespace Transfer
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
variable {A Y F G D P Q R I J L M X B C : Finset α} {k T s t w : ℕ}

theorem splitFour (S : Finset α) (size : S.card ≤ 4*s) :
    ∃ I J L M : Finset α, S ⊆ I ∪ J ∪ L ∪ M ∧
      I.card ≤ s ∧ J.card ≤ s ∧ L.card ≤ s ∧ M.card ≤ s := by
  obtain ⟨V,M,v,b,m⟩ := ThreeStars.split (a:=3*s) (b:=s) S (by omega)
  obtain ⟨W,L,u,c,l⟩ := ThreeStars.split (a:=2*s) (b:=s) V (by omega)
  obtain ⟨I,J,j,d,e⟩ := ThreeStars.split (a:=s) (b:=s) W (by omega)
  exact ⟨I,J,L,M,v.trans (union_subset_union (u.trans (union_subset_union j (Subset.refl _))) (Subset.refl _)),d,e,l,m⟩

theorem getRow (hr : Resiste K (T+1)) (cap : 2*s+t+2*w ≤ T)
    (i : I.card ≤ s) (j : J.card ≤ s) (b : X.card ≤ t)
    (c : F.card ≤ w) (d : G.card ≤ w) :
    ∃ E ∈ K, Disjoint E (I ∪ J ∪ X) ∧ Disjoint E (F ∪ G) := by
  obtain ⟨E,e,avoid⟩ := hr (I ∪ J ∪ X ∪ (F ∪ G)) (by
    have := tresCard I J X
    have := card_union_le (I ∪ J ∪ X) (F ∪ G)
    have := card_union_le F G
    omega)
  exact ⟨E,e,disjoint_union_right.mp avoid⟩

set_option maxHeartbeats 1500000 in
theorem fan (hp : P7 H) (ha : A ∈ H) (sub : K ⊆ H) (hr : Resiste K (T+1))
    (outside : ∀ E ∈ K, (E \ Y).card ≤ w)
    (sa : (A ∩ Y).card ≤ 4*s) (sb : (Y \ A).card ≤ 3*t)
    (cap : 2*s+t+2*w ≤ T) : False := by
  obtain ⟨I,J,L,M,ac,i,j,l,m⟩ := splitFour _ sa
  obtain ⟨W,C,cov,cw,c⟩ := ThreeStars.split (a:=2*t) (b:=t) (Y \ A) (by omega)
  obtain ⟨X,B,xs,x,b⟩ := ThreeStars.split (a:=t) (b:=t) W (by omega)
  have yc : Y \ A ⊆ X ∪ B ∪ C := cov.trans (union_subset_union xs (Subset.refl _))
  have z : (∅ : Finset α).card ≤ w := by simp
  obtain ⟨F,hf,f,_⟩ := getRow hr cap i j x z z
  have fe := outside F hf
  obtain ⟨G,hg,g,fg⟩ := getRow hr cap i l b fe z
  have ge := outside G hg
  obtain ⟨D,hd,d,df⟩ := getRow hr cap i m c fe ge
  have de := outside D hd
  obtain ⟨P,hp',p,pu⟩ := getRow hr cap l m x fe ge
  obtain ⟨Q,hq,q,qu⟩ := getRow hr cap j m b ge de
  obtain ⟨R,hr',r,ru⟩ := getRow hr cap j l c de fe
  exact blocked hp ha (sub hf) (sub hg) (sub hq) (sub hd) (sub hr') (sub hp')
    ac yc f g q d r p (fg.mono_right subset_union_left) df pu qu ru

theorem transfer (hp : P7 H) (ha : A ∈ H) (ka : A.card=k) (sub : K ⊆ H)
    (hr : Resiste K (T+1)) (ny : Y.card=k+T)
    (outside : ∀ E ∈ K, (E \ Y).card ≤ w) :
    4*T+(A \ Y).card ≤ 3*k+12*w+12 := by
  have u := card_sdiff_add_card_inter A Y
  have v := card_sdiff_add_card_inter Y A
  rw [inter_comm Y A] at v
  by_contra! no
  exact fan (s:=((A ∩ Y).card+3)/4) (t:=((Y \ A).card+2)/3) hp ha sub hr outside
    (by omega) (by omega) (by omega)

#print axioms fan
#print axioms transfer
end Transfer
