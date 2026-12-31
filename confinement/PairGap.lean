import StrictTriple

/-!
A deterministic contradiction from a core with bounded exterior traces.
Fernando Moreno Ruiz, project lead. See the accompanying article for credits.
The ground type is arbitrary. No lower bound on the core size is assumed.
-/

namespace PairGap

open Finset Cobertura

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T k ρ E : ℕ} {Y F G W : Finset α}

/-- The three colour classes partition the union when the triple has empty core. -/
theorem triple_lower (hp : P7 H) (hr : Resiste H (T+1))
    (f : F ∈ H) (g : G ∈ H) (w : W ∈ H) (dw : Disjoint W (F ∩ G)) :
    2*T ≤ (F ∪ G ∪ W).card := by
  let J := F ∪ G ∪ W
  have fj : F ⊆ J := subset_union_left.trans subset_union_left
  have col : Spreading.Colours F G W (J \ F) (F ∩ W) (F \ W) := by
    refine ⟨?_,sdiff_disjoint,?_,sdiff_disjoint⟩
    · intro x hx
      by_cases xf : x ∈ F
      · by_cases xw : x ∈ W
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨xf,xw⟩))
        · exact mem_union_right _ (mem_sdiff.mpr ⟨xf,xw⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,xf⟩))
    · refine disjoint_left.mpr ?_
      intro x hx xg
      obtain ⟨xf,xw⟩ := mem_inter.mp hx
      exact disjoint_left.mp dw xw (mem_inter.mpr ⟨xf,xg⟩)
  have size := card_sdiff_add_card_inter F W
  have eq := card_sdiff_of_subset fj
  have le := card_le_card fj
  change 2*T ≤ J.card
  by_contra! h
  exact Spreading.four_vetoes hp hr f g w col (.inl (by omega))

/-- Spend the mandatory veto first. Any unused capacity removes points
from the part of the core beyond the prescribed union J. -/
private theorem fill (hr : Resiste H (T+1))
    (esc : ∀ W ∈ H, (W \ Y).card ≤ E) (J C : Finset α) (cap : C.card ≤ T) :
    ∃ W ∈ H, Disjoint W C ∧
      (W \ J).card ≤ E + ((Y \ J).card - (T - C.card)) := by
  obtain ⟨S,sub,cs⟩ := exists_subset_card_eq
    (s := Y \ J) (n := min (Y \ J).card (T-C.card)) (min_le_left _ _)
  have cu := card_union_le C S
  obtain ⟨W,w,dis⟩ := hr (C ∪ S) (by omega)
  obtain ⟨wc,ws⟩ := disjoint_union_right.mp dis
  have incl : W \ J ⊆ (W \ Y) ∪ ((Y \ J) \ S) := by
    intro x hx
    obtain ⟨xw,nj⟩ := mem_sdiff.mp hx
    by_cases xy : x ∈ Y
    · exact mem_union_right _ (mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨xy,nj⟩,disjoint_left.mp ws xw⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨xw,xy⟩)
  have bound := (card_le_card incl).trans (card_union_le _ _)
  have outside := esc W w
  rw [card_sdiff_of_subset sub] at bound
  exact ⟨W,w,wc,by omega⟩

/-- Exclude contacts in the indicated interval for a core row and an arbitrary row.
Only G and the additional reply can have exterior points. -/
theorem interior_forbidden (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (f : F ∈ H) (g : G ∈ H) (fy : F ⊆ Y)
    (cy : Y.card ≤ k+T+ρ) (esc : ∀ W ∈ H, (W \ Y).card ≤ E)
    (lo : 2*k + E ≤ 2*T + (F ∩ G).card) (inner : 2*k < 2*T + (F ∩ G).card)
    (hi : k + ρ + (F ∩ G).card + 2*E ≤ 2*T) (positive : 0 < ρ) (tk : T ≤ k) : False := by
  obtain ⟨W,w,dw,bound⟩ := fill hr esc (F ∪ G) (F ∩ G) (by omega)
  have lower := StrictTriple.interior hp hr un f g w dw (by omega) (by omega)
  have cf := un F f
  have cg := un G g
  have cu := card_union_add_card_inter F G
  have sub : (F ∪ G) \ Y ⊆ G \ Y := by
    intro x hx
    obtain ⟨hu,hy⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_union.mp hu).resolve_left (fun h => hy (fy h)),hy⟩
  have out := (card_le_card sub).trans (esc G g)
  have coy := card_sdiff_add_card_inter (F ∪ G) Y
  have cyo := card_sdiff_add_card_inter Y (F ∪ G)
  rw [inter_comm Y (F ∪ G)] at cyo
  have join := card_union_add_card_inter (F ∪ G) W
  have extra := card_sdiff_add_card_inter W (F ∪ G)
  rw [inter_comm W (F ∪ G)] at extra
  omega

/-- Select two disjoint blocks in the exclusive regions, then cover the
remaining points of the union by one veto. The reply must occupy a large
part of at least one of the two blocks. -/
theorem contact {A U : Finset α} {R : ℕ} (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (a : A ∈ H) (u : U ∈ H)
    (ay : A ⊆ Y) (uy : U ⊆ Y) (cy : Y.card ≤ k+T+ρ)
    (esc : ∀ W ∈ H, (W \ Y).card ≤ E)
    (room : R + (A ∩ U).card ≤ k) (blocks : 2*R ≤ k)
    (cost : 2*k ≤ T+(A ∩ U).card+2*R) :
    ∃ W ∈ H,
      (2*R ≤ 2*(A ∩ W).card+ρ+E ∧ (A ∩ W).card ≤ R) ∨
      (2*R ≤ 2*(U ∩ W).card+ρ+E ∧ (U ∩ W).card ≤ R) := by
  have ka := un A a
  have ku := un U u
  have da := card_sdiff_add_card_inter A U
  have du := card_sdiff_add_card_inter U A
  rw [inter_comm U A] at du
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (s := A \ U) (n := R) (by omega)
  obtain ⟨C,hc,cc⟩ := exists_subset_card_eq (s := U \ A) (n := R) (by omega)
  have bu : Disjoint B U := sdiff_disjoint.mono_left hb
  have ca : Disjoint C A := sdiff_disjoint.mono_left hc
  have ba : B ⊆ A := hb.trans sdiff_subset
  have cu : C ⊆ U := hc.trans sdiff_subset
  have bc : Disjoint B C := bu.mono_right cu
  have ss : B ∪ C ⊆ A ∪ U :=
    union_subset (ba.trans subset_union_left) (cu.trans subset_union_right)
  have cs := card_sdiff_of_subset ss
  rw [card_union_of_disjoint bc,cb,cc] at cs
  have cj := card_union_add_card_inter A U
  obtain ⟨W,w,dis,bound⟩ :=
    fill hr esc (A ∪ U) ((A ∪ U) \ (B ∪ C)) (by omega)
  have jy : A ∪ U ⊆ Y := union_subset ay uy
  have size := card_le_card jy
  rw [card_sdiff_of_subset jy] at bound
  have restrict : ∀ x ∈ W, x ∈ A ∪ U → x ∈ B ∪ C := by
    intro x xw xj
    by_contra no
    exact disjoint_left.mp dis xw (mem_sdiff.mpr ⟨xj,no⟩)
  have ab : A ∩ W ⊆ B := by
    intro x hx
    obtain ⟨xa,xw⟩ := mem_inter.mp hx
    exact (mem_union.mp (restrict x xw (mem_union_left _ xa))).resolve_right
      (disjoint_left.mp ca.symm xa)
  have uc : U ∩ W ⊆ C := by
    intro x hx
    obtain ⟨xu,xw⟩ := mem_inter.mp hx
    exact (mem_union.mp (restrict x xw (mem_union_right _ xu))).resolve_left
      (disjoint_left.mp bu.symm xu)
  have sum : W ∩ (A ∪ U) ⊆ (A ∩ W) ∪ (U ∩ W) := by
    intro x hx
    obtain ⟨xw,xj⟩ := mem_inter.mp hx
    rcases mem_union.mp xj with xa|xu
    · exact mem_union_left _ (mem_inter.mpr ⟨xa,xw⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨xu,xw⟩)
  have sa := card_le_card ab
  have su := card_le_card uc
  have bi := (card_le_card sum).trans (card_union_le _ _)
  have split := card_sdiff_add_card_inter W (A ∪ U)
  have kw := un W w
  exact ⟨W,w,by omega⟩

#print axioms triple_lower
#print axioms interior_forbidden
#print axioms contact

end PairGap
