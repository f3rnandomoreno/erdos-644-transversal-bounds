import LockSupport
import LockPair

/-!
Prescribe the first reply. A common veto is paid once, and each
further terminal veto is paid once. All continuations stay in the
same subfamily.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Escape CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {T k s t j h n b : ℕ} {D F S L W : Finset α}

private theorem collect (res : Resiste M (j+1)) (lf : L ⊆ F)
    (wide : ∀ G ∈ M, h ≤ (G ∩ L).card) (no : ¬ Next M (Heavy L b) s t F)
    (budget : s+n*t ≤ j) :
    ∃ X A : Finset α, X.card ≤ s+(n+1)*t ∧ A ⊆ L ∧
      (n+1)*h ≤ A.card + charge 0 b (n+1) ∧
      ∀ G ∈ M, Disjoint G X → ¬ Last M (Heavy L b) t F G ∧ (G ∩ A).card ≤ (n+1)*b := by
  induction n with
  | zero =>
    obtain ⟨U,u,p⟩ := stopLast no
    obtain ⟨G,g,gu⟩ := res U (by omega)
    obtain ⟨E,e,c⟩ := stopTriple (p _ g gu)
    refine ⟨U ∪ E,G ∩ L,by have := card_union_le U E; omega,inter_subset_right,
      by simpa [charge] using wide _ g,?_⟩
    intro R o d
    obtain ⟨ru,re⟩ := disjoint_union_right.mp d
    have low : (F ∩ G ∩ R ∩ L).card ≤ b := le_of_not_gt (c R o re)
    have sub : R ∩ (G ∩ L) ⊆ F ∩ G ∩ R ∩ L := by
      intro x hx
      have := @lf x
      simp only [mem_inter] at hx ⊢
      tauto
    exact ⟨p R o ru,by simpa using (card_le_card sub).trans low⟩
  | succ n ih =>
    obtain ⟨X,A,x,al,a,prop⟩ := ih (by rw [Nat.succ_mul] at budget; omega)
    obtain ⟨G,g,gx⟩ := res X (by omega)
    obtain ⟨no2,small⟩ := prop G g gx
    obtain ⟨E,e,c⟩ := stopTriple no2
    refine ⟨X ∪ E,A ∪ (G ∩ L),?_,union_subset al inter_subset_right,?_,?_⟩
    · have := card_union_le X E
      rw [Nat.succ_mul _ t]
      omega
    · have i : A ∩ (G ∩ L) ⊆ G ∩ A := by intro x h'; simp only [mem_inter] at h' ⊢; tauto
      have le := card_le_card i
      have eq := card_union_add_card_inter A (G ∩ L)
      have cnt := wide G g
      rw [Nat.succ_mul _ h,charge]
      omega
    intro R o d
    obtain ⟨rx,re⟩ := disjoint_union_right.mp d
    obtain ⟨p,small'⟩ := prop R o rx
    have low : (F ∩ G ∩ R ∩ L).card ≤ b := le_of_not_gt (c R o re)
    have sub : R ∩ (A ∪ G ∩ L) ⊆ R ∩ A ∪ F ∩ G ∩ R ∩ L := by
      intro z hz
      have := @lf z
      simp only [mem_inter,mem_union] at hz ⊢
      tauto
    have le := (card_le_card sub).trans (card_union_le _ _)
    exact ⟨p,by rw [Nat.succ_mul _ b]; omega⟩

theorem fromFirst (res : Resiste M (j+1)) (lf : L ⊆ F)
    (wide : ∀ G ∈ M, h ≤ (G ∩ L).card) (budget : s+n*t ≤ j)
    (mass : L.card + charge 0 b (n+1) < (n+1)*h) :
    Next M (Heavy L b) s t F := by
  by_contra no
  obtain ⟨_,_,_,al,pay,_⟩ := collect res lf wide no budget
  have := card_le_card al
  omega

theorem firstPair (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (d : D ∈ H)
    (sub : S ⊆ D) (size : (3*k+3)/4 ≤ S.card)
    (subM : M ⊆ Contact.avoiding H S) (res : Resiste M (j+1))
    (f : F ∈ Contact.avoiding H S) (budget : s+n*t ≤ j)
    (lf : L ⊆ F \ D)
    (mass : L.card + charge 0 b (n+1) <
      (n+1)*((2*T+2-k)/2-((F \ D) \ L).card)) :
    Next M (Heavy L b) s t F := by
  apply fromFirst res (lf.trans sdiff_subset) _ budget mass
  intro G g
  have big := sharedPair hp hr un rank tk d sub size f (subM g)
  have cut : (F ∩ G) \ D ⊆ G ∩ L ∪ ((F \ D) \ L) := by
    intro x h'
    simp only [mem_inter,mem_union,mem_sdiff] at h' ⊢
    tauto
  have le := (card_le_card cut).trans (card_union_le _ _)
  omega

theorem thirteen (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (d : D ∈ H)
    (sub : S ⊆ D) (size : (3*k+3)/4 ≤ S.card)
    (subM : M ⊆ Contact.avoiding H S) (res : Resiste M (j+1))
    (f : F ∈ Contact.avoiding H S) (budget : s+12*t ≤ j)
    (lf : L ⊆ F \ D) (loss : 8*((F \ D) \ L).card ≤ k) :
    Next M (Heavy L (k/104)) s t F := by
  apply firstPair hp hr un rank tk d sub size subM res f (n:=12) budget lf
  have small := card_le_card (show F \ D ⊆ F from sdiff_subset)
  have split := card_sdiff_add_card_eq_card lf
  rw [un _ f.1] at small
  rw [charge_eq,show charge 0 1 (12+1)=78 by decide]
  omega

#print axioms fromFirst
#print axioms firstPair
#print axioms thirteen
end Lock
