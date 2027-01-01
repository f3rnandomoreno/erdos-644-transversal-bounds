import PositiveLayers

/-!
A pair of rows that miss an assigned part of a reference row and have
no common point on the reference. Both classes of exterior intersections
retain resistance. The same two chosen pairs satisfy a six-position
lower bound and a seven-row alternative for contacts with the other pair.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F G I J U V : Finset α} {k T t : ℕ} {R : Lista α}

def admissiblePair (H : Set (Finset α)) (A I B C : Finset α) : Prop :=
  B ∈ H ∧ C ∈ H ∧ Disjoint B I ∧ Disjoint C I ∧ Disjoint (B ∩ C) A

def contacts (H : Set (Finset α)) (A I : Finset α) : Set (Finset α) :=
  {U | ∃ B C, admissiblePair H A I B C ∧ U = B ∩ C}

theorem contactsResist (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (s : k+I.card+t ≤ 2*T) (ha : A ∈ H) (ia : I ⊆ A) :
    Resiste (contacts H A I) (t+1) := by
  intro Z z
  obtain ⟨U,hu,miss⟩ := layerResist (S:=A) hr un tk s ha Z z
  obtain ⟨B,hb,C,hc,bi,ci,bc,rfl,_⟩ := localPair hu ia
  exact ⟨_,⟨B,C,⟨hb,hc,bi,ci,bc⟩,rfl⟩,miss⟩

private theorem toDouble (ha : A ∈ H) (ab : admissiblePair H A I B C) :
    doubles A B C ∈ doublesOf H A ∧ Disjoint (doubles A B C) I ∧
    doubles A B C \ A = B ∩ C := by
  obtain ⟨hb,hc,bi,ci,bc⟩ := ab
  have n : Disjoint (A ∩ B) C := by
    refine disjoint_left.mpr fun x h xc => ?_
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact disjoint_left.mp bc (mem_inter.mpr ⟨xb,xc⟩) xa
  refine ⟨⟨ha,B,hb,C,hc,n,rfl⟩,disjoint_union_left.mpr
    ⟨bi.mono_left inter_subset_right,ci.mono_left inter_subset_right⟩,?_⟩
  ext x
  have := (disjoint_left.mp bc) (a:=x)
  simp only [mem_sdiff,mem_union,mem_inter,doubles] at this ⊢
  tauto

theorem contactsCross (mn : Minima H R) (ha : A ∈ H) (part : A ⊆ I ∪ J)
    (hu : U ∈ contacts H A I) (hv : V ∈ contacts H A J) :
    (quad R).card ≤ (U ∩ V).card := by
  obtain ⟨B,C,ab,rfl⟩ := hu
  obtain ⟨D,E,ad,rfl⟩ := hv
  obtain ⟨p,pi,eq⟩ := toDouble ha ab
  obtain ⟨q,qj,eq'⟩ := toDouble ha ad
  rw [← eq,← eq']
  apply (selfCross mn p q).trans
  apply card_le_card
  intro x hx
  obtain ⟨xp,xq⟩ := mem_inter.mp hx
  have ns : x ∉ A := fun xs => (mem_union.mp (part xs)).elim
    (disjoint_left.mp pi xp) (disjoint_left.mp qj xq)
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xp,ns⟩,mem_sdiff.mpr ⟨xq,ns⟩⟩

private theorem sevenRows (hp : P7 H) (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (hd : D ∈ H) (he : E ∈ H) (hf : F ∈ H) (hg : G ∈ H) :
    ∃ x ∈ A, ∃ y : α, (x ∈ B ∨ y ∈ B) ∧ (x ∈ C ∨ y ∈ C) ∧
      (x ∈ D ∨ y ∈ D) ∧ (x ∈ E ∨ y ∈ E) ∧ (x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) := by
  let L : Finset (Finset α) := {A,B,C,D,E,F,G}
  have sub : (L : Set (Finset α)) ⊆ H := by
    intro W hw
    simp only [L,Finset.mem_coe,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have sz : L.card ≤ 7 := by
    unfold L
    calc
      _ ≤ _ := card_insert_le _ _
      _ ≤ _ := Nat.add_le_add_right (card_insert_le _ _) 1
      _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) 1) 1
      _ ≤ _ := by
        have p := card_insert_le D ({E,F,G} : Finset (Finset α))
        have q := card_insert_le E ({F,G} : Finset (Finset α))
        have r := card_insert_le F ({G} : Finset (Finset α))
        rw [card_singleton] at r
        omega
  obtain ⟨x,y,cov⟩ := hp L sub sz
  rcases cov A (by simp [L]) with xa|ya
  · exact ⟨x,xa,y,cov _ (by simp [L]),cov _ (by simp [L]),cov _ (by simp [L]),
      cov _ (by simp [L]),cov _ (by simp [L]),cov _ (by simp [L])⟩
  exact ⟨y,ya,x,(cov B (by simp [L])).symm,(cov C (by simp [L])).symm,
    (cov D (by simp [L])).symm,(cov E (by simp [L])).symm,
    (cov F (by simp [L])).symm,(cov G (by simp [L])).symm⟩

/-- Only the points live on the opposite pair are charged. -/
theorem live (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H) (part : A ⊆ I ∪ J)
    (ab : admissiblePair H A I B C) (ad : admissiblePair H A J D E) :
    T < I.card + ((B ∩ C) ∩ (D ∪ E)).card ∨
    T < J.card + ((D ∩ E) ∩ (B ∪ C)).card := by
  by_contra! no
  obtain ⟨F,hf,miss⟩ := hr (I ∪ ((B ∩ C) ∩ (D ∪ E))) ((card_union_le ..).trans_lt (by omega))
  obtain ⟨G,hg,away⟩ := hr (J ∪ ((D ∩ E) ∩ (B ∪ C))) ((card_union_le ..).trans_lt (by omega))
  obtain ⟨hb,hc,bi,ci,bc⟩ := ab
  obtain ⟨hd,he,dj,ej,de⟩ := ad
  obtain ⟨x,xa,y,b,c,d,e,f,g⟩ := sevenRows hp ha hb hc hd he hf hg
  rcases mem_union.mp (part xa) with xi|xj
  · have yb := b.resolve_left (fun h => disjoint_left.mp bi h xi)
    have yc := c.resolve_left (fun h => disjoint_left.mp ci h xi)
    have yf := f.resolve_left (fun h => disjoint_left.mp miss h (mem_union_left _ xi))
    have yde : y ∈ D ∪ E := by
      by_contra h
      rw [mem_union,not_or] at h
      exact disjoint_left.mp de (mem_inter.mpr ⟨d.resolve_right h.1,e.resolve_right h.2⟩) xa
    exact disjoint_left.mp miss yf (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨yb,yc⟩,yde⟩))
  · have yd := d.resolve_left (fun h => disjoint_left.mp dj h xj)
    have ye := e.resolve_left (fun h => disjoint_left.mp ej h xj)
    have yg := g.resolve_left (fun h => disjoint_left.mp away h (mem_union_left _ xj))
    have ybc : y ∈ B ∪ C := by
      by_contra h
      rw [mem_union,not_or] at h
      exact disjoint_left.mp bc (mem_inter.mpr ⟨b.resolve_right h.1,c.resolve_right h.2⟩) xa
    exact disjoint_left.mp away yg (mem_union_right _ (mem_inter.mpr ⟨mem_inter.mpr ⟨yd,ye⟩,ybc⟩))

/-- A small pair on one side makes every pair on the other side pay on
one fixed support. The support may be chosen before the opposite reply. -/
theorem confinedContact (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H) (part : A ⊆ I ∪ J)
    (ab : admissiblePair H A I B C) (small : I.card + (B ∩ C).card ≤ T)
    (hv : V ∈ contacts H A J) : T < J.card + (V ∩ ((B ∪ C) \ A)).card := by
  obtain ⟨D,E,ad,rfl⟩ := hv
  have cap := card_le_card (inter_subset_left : (B ∩ C) ∩ (D ∪ E) ⊆ B ∩ C)
  have pay := (live hp hr ha part ab ad).resolve_left (by omega)
  have sub : (D ∩ E) ∩ (B ∪ C) ⊆ (D ∩ E) ∩ ((B ∪ C) \ A) := by
    intro x h
    obtain ⟨de,bc⟩ := mem_inter.mp h
    exact mem_inter.mpr ⟨de,mem_sdiff.mpr ⟨bc,disjoint_left.mp ad.2.2.2.2 de⟩⟩
  exact pay.trans_le (Nat.add_le_add_left (card_le_card sub) _)

theorem oneSide (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H) (part : A ⊆ I ∪ J) :
    (∀ U ∈ contacts H A I, T < I.card+U.card) ∨
    (∃ B C, admissiblePair H A I B C ∧ I.card + (B ∩ C).card ≤ T ∧
      ∀ V ∈ contacts H A J, T < J.card+(V ∩ ((B ∪ C) \ A)).card) := by
  by_cases all : ∀ U ∈ contacts H A I, T < I.card+U.card
  · exact Or.inl all
  push Not at all
  obtain ⟨U,⟨B,C,ab,rfl⟩,small⟩ := all
  exact Or.inr ⟨B,C,ab,small,fun _ hv => confinedContact hp hr ha part ab small hv⟩

#print axioms confinedContact
#print axioms oneSide
#print axioms contactsResist
#print axioms contactsCross
#print axioms live
end Positive
