import ReviewSingle
import EscapeSeparation

/- A permitted overlap between one special petal and ordinary petals.
This tests sharpness even if the smaller support must contain a row.
Based on the abstract Palette and the private realization by pesos_lean.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {W B X : Finset α} {x : α → α}

def Separate : Prop := ∀ S ⊆ P.U, ∀ B ⊆ P.U, S ≠ B →
    Disjoint (P.petal S) (P.petal B)

theorem deletion_valid (wu : W ⊆ P.U) (cw : W.card=108*m+1) (aw : P.A 0 ⊆ W)
    {i : α} (h : i ∈ P.A 0) : Valid m P.U P.A (W.erase i) := by
  refine .inl ⟨(erase_subset _ _).trans wu,by rw [card_erase_of_mem (aw h)]; omega,?_⟩
  intro j sub
  have eq := P.unique_special (by omega) aw (sub.trans (erase_subset _ _))
  subst j
  exact notMem_erase i W (sub h)

theorem distinguished (sep : P.Separate) (wu : W ⊆ P.U) (cw : W.card=108*m+1)
    (aw : P.A 0 ⊆ W) :
    ∃ x : α → α, (∀ i ∈ P.A 0, x i ∈ P.petal (W.erase i)) ∧
      ((P.A 0).image x).card=100*m ∧ Disjoint ((P.A 0).image x) P.U := by
  have pos := P.pos
  have ex (i : α) : ∃ a, i ∈ P.A 0 → a ∈ P.petal (W.erase i) := by
    by_cases h : i ∈ P.A 0
    · have := P.total _ (P.deletion_valid wu cw aw h)
      rw [card_erase_of_mem (aw h)] at this
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<(P.petal (W.erase i)).card by omega)
      exact ⟨a,fun _ => ha⟩
    exact ⟨i,fun e => (h e).elim⟩
  choose x hx using ex
  refine ⟨x,hx,?_,?_⟩
  · rw [← P.half 0]
    apply card_image_of_injOn
    intro i hi j hj eq
    by_contra n
    have ne : W.erase i ≠ W.erase j := by
      intro he
      have g := mem_erase.mpr ⟨n,aw hi⟩
      rw [← he] at g
      exact notMem_erase i W g
    have di := sep _ ((erase_subset i W).trans wu) _ ((erase_subset j W).trans wu) ne
    exact disjoint_left.mp di (hx i hi) (eq.symm ▸ hx j hj)
  apply disjoint_left.mpr
  intro y hy yu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
  exact disjoint_left.mp (P.dis _ (P.deletion_valid wu cw aw hi)) (hx i hi) yu

theorem classified (sep : P.Separate) (wu : W ⊆ P.U)
    (hx : ∀ i ∈ P.A 0, x i ∈ P.petal (W.erase i)) (sub : X ⊆ (P.A 0).image x)
    (bu : B ⊆ P.U) (hit : ¬Disjoint (P.petal B) X) :
    ∃ i ∈ P.A 0, B=W.erase i := by
  obtain ⟨y,hb,hy⟩ := not_disjoint_iff.mp hit
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub hy)
  refine ⟨i,hi,?_⟩
  by_contra ne
  exact disjoint_left.mp (sep _ bu _ ((erase_subset i W).trans wu) ne) hb (hx i hi)

def revised (X S : Finset α) := if S=P.A 0 then X else P.petal S

theorem revised_tags (sep : P.Separate) (wu : W ⊆ P.U) (aw : P.A 0 ⊆ W)
    (hx : ∀ i ∈ P.A 0, x i ∈ P.petal (W.erase i)) (sub : X ⊆ (P.A 0).image x) :
    ∀ S, Valid m P.U P.A S → ∃ E : Finset α, E.card ≤ 2 ∧
      ∀ B, Valid m P.U P.A B → ¬ Disjoint (P.revised X S) (P.revised X B) →
        ¬ Disjoint B E := by
  have pos := P.pos
  obtain ⟨E,ea,ce⟩ := exists_subset_card_eq (s:=P.A 0) (n:=2) (by rw [P.half]; omega)
  have cut {B : Finset α} (valid : Valid m P.U P.A B)
      (h : ¬Disjoint (P.revised X B) X) : ¬ Disjoint B E := by
    by_cases eq : B=P.A 0
    · rw [eq]
      obtain ⟨a,ha⟩ := card_pos.mp (show 0<E.card by omega)
      exact not_disjoint_iff.mpr ⟨a,ea ha,ha⟩
    rw [revised,ite_eq_right eq] at h
    obtain ⟨i,_,rfl⟩ := P.classified sep wu hx sub (P.basic valid).1 h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<(E.erase i).card by
      by_cases hi : i ∈ E
      · rw [card_erase_of_mem hi]; omega
      rw [erase_eq_of_notMem hi]; omega)
    obtain ⟨ne,g⟩ := mem_erase.mp ha
    exact not_disjoint_iff.mpr ⟨a,mem_erase.mpr ⟨ne,aw (ea g)⟩,g⟩
  intro S hs
  by_cases eq : S=P.A 0
  · refine ⟨E,ce.le,?_⟩
    intro B h hit
    rw [revised,ite_eq_left eq] at hit
    exact cut h (fun d => hit d.symm)
  have self : ∃ V : Finset α, V.card ≤ 2 ∧ ¬ Disjoint S V ∧
       (¬ Disjoint (P.revised X S) X → V=E) := by
    by_cases h : ¬ Disjoint (P.revised X S) X
    · exact ⟨E,ce.le,cut hs h,fun _ => rfl⟩
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<S.card by have := (P.basic hs).2.1; omega)
    exact ⟨{a},by simp,not_disjoint_iff.mpr ⟨a,ha,mem_singleton_self _⟩,fun g => (h g).elim⟩
  obtain ⟨V,v,vs,ve⟩ := self
  refine ⟨V,v,?_⟩
  intro B h hit
  by_cases b : B=P.A 0
  · rw [show P.revised X B=X by rw [revised,ite_eq_left b]] at hit
    rw [ve hit,b]
    obtain ⟨a,ha⟩ := card_pos.mp (show 0<E.card by omega)
    exact not_disjoint_iff.mpr ⟨a,ea ha,ha⟩
  by_cases sb : S=B
  · exact sb ▸ vs
  rw [revised,ite_eq_right eq,revised,ite_eq_right b] at hit
  exact (hit (sep S (P.basic hs).1 B (P.basic h).1 sb)).elim

#print axioms distinguished
#print axioms revised_tags
end Escape.Palette
