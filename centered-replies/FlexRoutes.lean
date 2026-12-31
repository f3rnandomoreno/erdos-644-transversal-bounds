import Moves

/-!
After two replies, the common edge 12 pays for two sets of
exterior points. Two of the other three edges can be chosen last
to dispose of the remaining star. All capacities are integral.
Research directed by Fernando Moreno Ruiz.
-/
namespace FlexRoutes
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A Y P Q U X Z V F G A0 A1 A2 A3 T1 T2 T3 : Finset α}
variable {T w h l c03 c12 c13 c23 : ℕ}

/-- An early veto leaving at most h and l points of the two sets.
Take the overlap first. -/
theorem center (hr : Resiste H (T+1)) (cu : U.card+c12 ≤ T)
    (pp : P.card ≤ c12+h) (qq : Q.card ≤ c12+l)
    (both : (P ∪ Q).card ≤ c12+h+l) :
    ∃ B ∈ H, Disjoint B U ∧ (P ∩ B).card ≤ h ∧ (Q ∩ B).card ≤ l := by
  obtain ⟨I,ip,ci⟩ := exists_subset_card_eq (s:=P ∩ Q)
    (n:=min (P ∩ Q).card (P.card-h)) (min_le_left _ _)
  obtain ⟨J,ij,jp,cj⟩ := exists_subsuperset_card_eq
    (ip.trans inter_subset_left) (n:=P.card-h) (by omega) (by omega)
  have incl : I ⊆ Q ∩ J := fun _ h =>
    mem_inter.mpr ⟨(mem_inter.mp (ip h)).2, ij h⟩
  have lower := card_le_card incl
  have count := card_sdiff_add_card_inter Q J
  have joint := card_union_add_card_inter P Q
  obtain ⟨K,kq,ck⟩ := exists_subset_card_eq (s:=Q \ J)
    (n:=(Q \ J).card-l) (by omega)
  obtain ⟨B,hb,d⟩ := hr (U ∪ J ∪ K) (by have := tresCard U J K; omega)
  obtain ⟨e,bk⟩ := disjoint_union_right.mp d
  obtain ⟨bu,bj⟩ := disjoint_union_right.mp e
  have sub : P ∩ B ⊆ P \ J := fun _ p =>
    mem_sdiff.mpr ⟨(mem_inter.mp p).1,disjoint_left.mp bj (mem_inter.mp p).2⟩
  have sub' : Q ∩ B ⊆ (Q \ J) \ K := by
    intro x p
    obtain ⟨q,b⟩ := mem_inter.mp p
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨q,disjoint_left.mp bj b⟩,disjoint_left.mp bk b⟩
  have p := card_le_card sub
  have q := card_le_card sub'
  rw [card_sdiff_of_subset jp] at p
  rw [card_sdiff_of_subset kq] at q
  exact ⟨B,hb,bu,by omega,by omega⟩

private theorem close (hr : Resiste H (T+1)) (esc : ∀ F ∈ H, (F \ Y).card ≤ w)
    (x : X.card ≤ T) (z : Z.card ≤ T) (v : V.card ≤ T)
    (room : Z.card+V.card+w≤2*T) :
    ∃ C∈H, ∃ D∈H, ∃ E∈H, Disjoint C X ∧ Disjoint D Z ∧ Disjoint E V ∧
      ∀ a, a∈C → a∈D → a∈E → a∈Y := by
  obtain ⟨C,hc,cx⟩ := hr X (by omega)
  obtain ⟨L,R,cover,left,right⟩ := ThreeStars.split (C \ Y)
    (a:=T-Z.card) (b:=T-V.card) (by have := esc C hc; omega)
  obtain ⟨D,hd,d⟩ := hr (Z ∪ L) (by have := card_union_le Z L; omega)
  obtain ⟨E,he,e⟩ := hr (V ∪ R) (by have := card_union_le V R; omega)
  obtain ⟨dz,dl⟩ := disjoint_union_right.mp d
  obtain ⟨ev,er⟩ := disjoint_union_right.mp e
  refine ⟨C,hc,D,hd,E,he,cx,dz,ev,?_⟩
  intro a ac ad ae
  by_contra ny
  exact (mem_union.mp (cover (mem_sdiff.mpr ⟨ac,ny⟩))).elim
    (disjoint_left.mp dl ad) (disjoint_left.mp er ae)

theorem leaves (hr : Resiste H (T+1)) (esc : ∀ F ∈ H, (F \ Y).card ≤ w)
    (x : X.card ≤ T) (z : Z.card ≤ T) (v : V.card ≤ T)
    (room : X.card+Z.card+w≤2*T ∨ Z.card+V.card+w≤2*T ∨ X.card+V.card+w≤2*T) :
    ∃ C∈H, ∃ D∈H, ∃ E∈H, Disjoint C X ∧ Disjoint D Z ∧ Disjoint E V ∧
      ∀ a, a∈C → a∈D → a∈E → a∈Y := by
  rcases room with a|b|c
  · obtain ⟨E,he,C,hc,D,hd,ev,cx,dz,all⟩ := close hr esc v x z a
    exact ⟨C,hc,D,hd,E,he,cx,dz,ev,fun _ f g h => all _ h f g⟩
  · exact close hr esc x z v b
  obtain ⟨D,hd,C,hc,E,he,dz,cx,ev,all⟩ := close hr esc z x v c
  exact ⟨C,hc,D,hd,E,he,cx,dz,ev,fun _ f g h => all _ g f h⟩

set_option maxHeartbeats 800000 in
theorem finish (hp : P7 H) (hr : Resiste H (T+1)) (ha : A∈H)
    (esc : ∀ F ∈ H, (F \ Y).card ≤ w) (h01 : F∈H) (h02 : G∈H)
    (d01 : Disjoint F (A0 ∪ A1 ∪ T1)) (d02 : Disjoint G (A0 ∪ A2 ∪ T2))
    (ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3) (yc : Y \ A ⊆ T1 ∪ T2 ∪ T3)
    (cap03 : A0.card+A3.card+T3.card+c03 ≤ T)
    (cap12 : A1.card+A2.card+T3.card+c12 ≤ T)
    (cap13 : A1.card+A3.card+T2.card+c13 ≤ T)
    (cap23 : A2.card+A3.card+T1.card+c23 ≤ T)
    (route : Moves.Route (F \ Y) (G \ Y) w c03 c12 c13 c23) : False := by
  obtain ⟨h,l,pp,qq,both,common,hh,ll,paths⟩ := route
  obtain ⟨B,hb,bu,pb,qb⟩ := center (U:=A1 ∪ A2 ∪ T3) hr
    (by have := tresCard A1 A2 T3; omega) pp qq both
  let X := A1 ∪ A3 ∪ T2 ∪ ((F \ Y) ∩ B)
  let Z := A2 ∪ A3 ∪ T1 ∪ ((G \ Y) ∩ B)
  let V := A0 ∪ A3 ∪ T3 ∪ ((F \ Y) ∩ (G \ Y))
  have cx : X.card ≤ A1.card+A3.card+T2.card+h :=
    (card_union_le _ _).trans (Nat.add_le_add (tresCard A1 A3 T2) pb)
  have cz : Z.card ≤ A2.card+A3.card+T1.card+l :=
    (card_union_le _ _).trans (Nat.add_le_add (tresCard A2 A3 T1) qb)
  have cv : V.card ≤ A0.card+A3.card+T3.card+((F \ Y) ∩ (G \ Y)).card :=
    (card_union_le _ _).trans (Nat.add_le_add (tresCard A0 A3 T3) (le_refl _))
  obtain ⟨C,hc,D,hd,E,he,dx,dz,dv,all⟩ := leaves (X:=X) (Z:=Z) (V:=V) hr esc
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨d13,star1⟩ := disjoint_union_right.mp dx
  obtain ⟨d23,star2⟩ := disjoint_union_right.mp dz
  obtain ⟨d03,star0⟩ := disjoint_union_right.mp dv
  apply StarBlock.blocked hp ha h01 h02 hc he hb hd ac yc d01 d02 d13 d03 bu d23 star0
  · exact disjoint_left.mpr fun _ b o =>
      disjoint_left.mp star1 (mem_sdiff.mp (mem_inter.mp o).2).1 (mem_inter.mpr ⟨(mem_inter.mp o).1,b⟩)
  exact disjoint_union_right.mpr ⟨star2,disjoint_left.mpr (fun x d q =>
    (mem_sdiff.mp (mem_inter.mp q).1).2 (all x (mem_sdiff.mp (mem_inter.mp q).1).1 d
      (mem_inter.mp q).2))⟩

#print axioms center
#print axioms leaves
#print axioms finish
end FlexRoutes
