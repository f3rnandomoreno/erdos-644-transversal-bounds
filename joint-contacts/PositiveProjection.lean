import PositiveTriple

/-!
Directed projections of three families. All subsets of the indicated
size are targets. The same choice accounts for the simultaneous error
on any partition of the target.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H G : Set (Finset α)}
variable {A B C D E F P L J Z W Q V U I X Y : Finset α} {k T t r q a b d m : ℕ} {R : Lista α}

def projects (G : Set (Finset α)) (P : Finset α) (t q : ℕ) : Prop :=
  ∀ J : Finset α, J ⊆ P → J.card+t=P.card →
    ∃ Q ∈ G, P ∩ Q ⊆ J ∧ q ≤ (P ∩ Q).card ∧ (J \ Q).card + q + t ≤ P.card

theorem project (reply : ∀ Z : Finset α, Z ⊆ P → Z.card ≤ t → ∃ Q ∈ G, Disjoint Q Z)
    (floor : ∀ Q ∈ G, q ≤ (P ∩ Q).card) : projects G P t q := by
  intro J jp size
  have sj := card_sdiff_add_card_eq_card jp
  obtain ⟨Q,hq,avoid⟩ := reply (P \ J) sdiff_subset (by omega)
  have sub : P ∩ Q ⊆ J := by
    intro x hx
    by_contra xj
    exact disjoint_left.mp avoid (mem_inter.mp hx).2 (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,xj⟩)
  have cap := card_le_card (show P ∩ Q ⊆ J ∩ Q from
    subset_inter sub inter_subset_right)
  have eq := card_sdiff_add_card_inter J Q
  have := floor Q hq
  exact ⟨Q,hq,sub,this,by omega⟩

theorem direct (hr : Resiste H (T+1)) (mn : Minima H R) (hl : L ∈ centres H) :
    projects H L T (quad R).card :=
  project (fun Z _ zs => hr Z (by omega)) (fun _ hf => cross mn hl hf)

theorem reverseFixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (s : 7*k+2*r+1 ≤ 10*T) (u : k+r ≤ 2*T)
    (mn : Minima H R) (hf : F ∈ H) (ha : A ∈ H) (fa : (F ∩ A).card ≤ T) :
    ∃ B ∈ H, (A ∩ B).card + T ≤ k ∧ Disjoint (A ∩ B) F ∧
      ∃ C ∈ H, 3*k+r ≤ 2*T+(A ∪ B ∪ C).card ∧
        projects (fixedFamily H k T r A B C) F r (quad R).card := by
  obtain ⟨B,hb,ab,miss,C,hc,width,reply⟩ := anchored hp hr un rank tk s u ha fa
  refine ⟨B,hb,ab,miss,C,hc,width,project reply ?_⟩
  intro L hl
  rw [inter_comm]
  exact cross mn hl.1.1 hf

theorem selfProject (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (s : k+r ≤ 2*T) (mn : Minima H R)
    (hp : P ∈ doublesOf H A) (hd : D ∈ H) :
    projects (thin H k T D) P r (quad R).card :=
  project (fun Z _ zs => thinResistance hr un tk s hd Z (by omega))
    (fun _ hq => selfCross mn hp hq.1)

theorem exteriorContact (mn : Minima H R) (hu : Q ∈ doublesOf H A)
    (hv : W ∈ doublesOf H B) (di : Disjoint Q Z) (dj : Disjoint W J)
    (zp : Z ⊆ P) (jp : J ⊆ P) (sep : Disjoint Z J) :
    (quad R).card + Z.card + J.card ≤ P.card + ((Q ∩ W) \ P).card := by
  have incl := union_subset zp jp
  have avoid : Disjoint (Q ∩ W) (Z ∪ J) :=
    disjoint_union_right.mpr ⟨di.mono_left inter_subset_left,dj.mono_left inter_subset_right⟩
  have u := recorte incl avoid
  rw [card_union_of_disjoint sep,inter_comm] at u
  have v := card_sdiff_add_card_inter (Q ∩ W) P
  have w := selfCross mn hu hv
  omega

theorem exteriorPrice (mn : Minima H R) (small : P.card + T ≤ 2*k)
    (hu : Q ∈ doublesOf H A) (hv : W ∈ doublesOf H B)
    (di : Disjoint Q Z) (dj : Disjoint W J)
    (zp : Z ⊆ P) (jp : J ⊆ P) (sep : Disjoint Z J)
    (sz : Z.card+k=2*T) (sj : J.card+k=2*T) :
    (quad R).card + 5*T ≤ 4*k + ((Q ∩ W) \ P).card := by
  have := exteriorContact mn hu hv di dj zp jp sep
  omega

#print axioms direct
#print axioms reverseFixed
#print axioms selfProject
#print axioms exteriorPrice
end Positive
