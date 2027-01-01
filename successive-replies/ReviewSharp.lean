import ReviewFamily

/- Exact exterior resistance for anchored sites in the separation example.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Palette
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (P : Palette α m)
variable {V R W L Z Y : Finset α}
variable {e : ℕ}

theorem nearly_full (cost : Z.card ≤ 92*m)
    (space : 108*m+1 ≤ (P.U \ Z).card) (ny : Y.card ≤ 220*m) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 5*m < (F \ Y).card ∧ 12*m ≤ (F \ Y).card + 7 := by
  have pos := P.pos
  have cap := card_sdiff_add_card_inter Y P.U
  let b := min (7*m) 8
  by_cases small : (Y \ P.U).card < (16*m+1)*b
  · obtain ⟨F,f,d,h,_,_⟩ := P.deletion_reply cost space small
    exact ⟨F,f,d,by unfold b at h; omega,by unfold b at h; omega⟩
  have high : (Y ∩ P.U).card < 103*m ∧ (Y ∩ P.U).card ≤ 96*m+7 := by
    by_cases one : m = 1
    · subst m
      change ¬ (Y \ P.U).card < 119 at small
      omega
    have eight : b=8 := by unfold b; omega
    rw [eight] at small
    omega
  obtain ⟨F,f,d,_,cnt,cf⟩ := P.deletion_reply (Y:=Y) (b:=221) cost space (by omega)
  exact ⟨F,f,d,by omega,by omega⟩

theorem full_outside (cost : Z.card ≤ 92*m) (space : 108*m+1 ≤ (P.U \ Z).card)
    (outer : (Y \ P.U).card ≤ 16*m) :
    ∃ F ∈ P.H, Disjoint F Z ∧ 12*m ≤ (F \ Y).card := by
  obtain ⟨F,f,d,h,_,_⟩ := P.deletion_reply (b:=1) (Y:=Y) cost space (by omega)
  exact ⟨F,f,d,by omega⟩

def Broad (Y : Finset α) (e : ℕ) := {F | F ∈ P.H ∧ e < (F \ Y).card}

theorem exact_threshold
    (reach : ∀ Z : Finset α, Z.card ≤ 92*m → 108*m+1 ≤ (P.U \ Z).card →
      ∃ F ∈ P.H, Disjoint F Z ∧ e < (F \ Y).card) :
    Resiste (P.Broad Y e) (92*m) ∧
    (∀ Z : Finset α, Z.card ≤ 92*m → (∀ F ∈ P.Broad Y e, ¬Disjoint F Z) →
      Z.card = 92*m ∧ Z ⊆ P.U) ∧
    ((∃ F ∈ P.H, (F \ Y).card ≤ e) →
      ∃ Z : Finset α, Z.card = 92*m ∧ Z ⊆ P.U ∧ ∀ F ∈ P.Broad Y e, ¬Disjoint F Z) := by
  have necessary (Z : Finset α) (cost : Z.card ≤ 92*m)
      (hits : ∀ F ∈ P.Broad Y e, ¬Disjoint F Z) : Z.card = 92*m ∧ Z ⊆ P.U := by
    have low : (P.U \ Z).card < 108*m+1 := by
      by_contra! h
      obtain ⟨F,f,d,wide⟩ := reach Z cost h
      exact hits F ⟨f,wide⟩ d
    have sz := P.size
    have one := card_sdiff_add_card_inter P.U Z
    have two := card_sdiff_add_card_inter Z P.U
    rw [inter_comm Z P.U] at two
    exact ⟨by omega,sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))⟩
  refine ⟨?_,necessary,?_⟩
  · intro Z h
    by_contra! no
    have := (necessary Z h.le no).1
    omega
  rintro ⟨F,f,small⟩
  obtain ⟨Z,cost,_,unique⟩ := P.critical F f
  have hits : ∀ G ∈ P.Broad Y e, ¬ Disjoint G Z := by
    rintro G ⟨g,big⟩ d
    rw [unique G g d] at big
    omega
  exact ⟨Z,cost,(necessary Z cost.le hits).2,hits⟩

theorem sharp_wide (ny : Y.card ≤ 220*m) :
    Resiste (P.Broad Y (max (5*m) (12*m-8))) (92*m) ∧
    (∀ Z : Finset α, Z.card ≤ 92*m →
      (∀ F ∈ P.Broad Y (max (5*m) (12*m-8)), ¬Disjoint F Z) →
      Z.card = 92*m ∧ Z ⊆ P.U) ∧
    ((∃ F ∈ P.H, (F \ Y).card ≤ max (5*m) (12*m-8)) →
      ∃ Z : Finset α, Z.card = 92*m ∧ Z ⊆ P.U ∧
      ∀ F ∈ P.Broad Y (max (5*m) (12*m-8)), ¬Disjoint F Z) := by
  apply P.exact_threshold
  intro Z c s
  obtain ⟨F,f,d,h,g⟩ := P.nearly_full c s ny
  exact ⟨F,f,d,by omega⟩

theorem sharp_full (outer : (Y \ P.U).card ≤ 16*m) :
    Resiste (P.Broad Y (12*m-1)) (92*m) ∧
    (∀ Z : Finset α, Z.card ≤ 92*m →
      (∀ F ∈ P.Broad Y (12*m-1), ¬Disjoint F Z) →
      Z.card = 92*m ∧ Z ⊆ P.U) ∧
    ((∃ F ∈ P.H, (F \ Y).card ≤ 12*m-1) →
      ∃ Z : Finset α, Z.card = 92*m ∧ Z ⊆ P.U ∧
      ∀ F ∈ P.Broad Y (12*m-1), ¬Disjoint F Z) := by
  apply P.exact_threshold
  intro Z c s
  obtain ⟨F,f,d,h⟩ := P.full_outside c s outer
  have := P.pos
  exact ⟨F,f,d,by omega⟩

#print axioms nearly_full
#print axioms sharp_wide
#print axioms sharp_full
end Escape.Palette
