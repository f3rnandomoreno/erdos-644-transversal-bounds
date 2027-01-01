import EscapeGame

/-!
Repeated avoidance inside a common residual family. Only one
first veto is charged, and the later charges are triangular.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Escape
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t n j h b : ℕ} {L X A B F : Finset α}

def Heavy (L : Finset α) (b : ℕ) : Relation α :=
  fun F G R => b < (F ∩ G ∩ R ∩ L).card

def Ready (H : Set (Finset α)) (L : Finset α) (h b s t : ℕ) :=
  {F | F ∈ H ∧ ∀ P ⊆ L, h ≤ (F ∩ P).card → Next H (Heavy P b) s t F}

def charge (s t : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => charge s t n + s + n*t

def loss (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => loss b n + charge 0 b n

theorem rising (s t n : ℕ) : charge s t n ≤ charge s t (n+1) := by
  rw [charge]
  omega

/-- A records the chosen target points. B records points of an earlier
chosen target seen on a later row.
A later row meets B in at most the total pair allowance. All dangerous
third rows can be blocked at the indicated price. -/
structure State (H : Set (Finset α)) (L X A B : Finset α) (n r s t h b : ℕ) : Prop where
  use : X.card ≤ r + charge s t n
  first : ∀ F ∈ H, Disjoint F X → ∃ P ⊆ L, h ≤ (F ∩ P).card ∧ ¬Next H (Heavy P b) s t F
  once : A ⊆ L
  twice : B ⊆ L
  val : n*h ≤ A.card + B.card + loss b n
  avoid : ∀ F ∈ H, Disjoint F X → (F ∩ B).card ≤ charge 0 b n
  future : ∀ G ∈ H, Disjoint G X → ∃ E : Finset α, E.card ≤ n*t ∧
    ∀ R ∈ H, Disjoint R E → (R ∩ G ∩ A).card ≤ n*b

theorem beginState (no : ¬Resiste (Ready H L h b s t) (r+1)) :
    ∃ X A B, State H L X A B 0 r s t h b := by
  obtain ⟨X,x,c⟩ := failed no
  refine ⟨X,∅,∅,by simpa [charge] using x,?_,
    empty_subset _,empty_subset _,by simp [loss],by simp [charge],?_⟩
  · intro F f d
    by_contra n
    push Not at n
    exact c F ⟨f,n⟩ d
  intro _ _ _
  exact ⟨∅,by simp⟩

theorem advance (st : State H L X A B n r s t h b)
    (f : F ∈ H) (dx : Disjoint F X) :
    ∃ X' A' B', State H L X' A' B' (n+1) r s t h b := by
  obtain ⟨P,pl,now,fail⟩ := st.first _ f dx
  obtain ⟨U,u,block⟩ := stopLast fail
  obtain ⟨V,v,past⟩ := st.future _ f dx
  let X' := X ∪ U ∪ V
  have splitD {G : Finset α} (d : Disjoint G X') :
      (Disjoint G X ∧ Disjoint G U) ∧ Disjoint G V := by
    simpa only [X',disjoint_union_right] using d
  refine ⟨X',A ∪ (F ∩ P),B ∪ (F ∩ A),?_,?_,?_,?_,?_,?_,?_⟩
  · have use := st.use
    have := tresCard X U V
    rw [charge]
    unfold X'
    omega
  · exact fun G g d => st.first G g (splitD d).1.1
  · exact union_subset st.once (inter_subset_right.trans pl)
  · exact union_subset st.twice (inter_subset_right.trans st.once)
  · have miss := st.avoid _ f dx
    have split := card_union_add_card_inter A (F ∩ P)
    have ex : A ∩ (F ∩ P) ⊆ F ∩ A := by intro x hx; simp only [mem_inter] at hx ⊢; tauto
    have le := card_le_card ex
    have q := card_union_add_card_inter B (F ∩ A)
    have sub : B ∩ (F ∩ A) ⊆ F ∩ B := by intro x hx; simp only [mem_inter] at hx ⊢; tauto
    have := card_le_card sub
    rw [Nat.succ_mul,loss]
    have prev := st.val
    omega
  · intro G g d
    obtain ⟨⟨gx,_⟩,gv⟩ := splitD d
    have a1 := st.avoid _ g gx
    have a2 := past G g gv
    have sub : G ∩ (B ∪ F ∩ A) ⊆ G ∩ B ∪ G ∩ F ∩ A := by
      intro x hx
      simp only [mem_inter,mem_union] at hx ⊢
      tauto
    have := (card_le_card sub).trans (card_union_le _ _)
    rw [charge]
    omega
  intro G g d
  obtain ⟨⟨gx,gu⟩,_⟩ := splitD d
  obtain ⟨E,e,pe⟩ := st.future _ g gx
  obtain ⟨Q,q,pq⟩ := stopTriple (block G g gu)
  refine ⟨E ∪ Q,by have := card_union_le E Q; rw [Nat.succ_mul]; omega,?_⟩
  intro R o d'
  obtain ⟨re,rq⟩ := disjoint_union_right.mp d'
  have a1 := pe R o re
  have a2 : (F ∩ G ∩ R ∩ P).card ≤ b := le_of_not_gt (pq R o rq)
  have sub : R ∩ G ∩ (A ∪ F ∩ P) ⊆ R ∩ G ∩ A ∪ F ∩ G ∩ R ∩ P := by
    intro x hx
    simp only [mem_inter,mem_union] at hx ⊢
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.succ_mul]
  omega

theorem initial (hr : Resiste H (j+1))
    (no : ¬Resiste (Ready H L h b s t) (r+1)) (room : r+charge s t n ≤ j) :
    ∃ X A B, State H L X A B n r s t h b := by
  induction n with
  | zero => exact beginState no
  | succ n ih =>
    have inc := rising s t n
    obtain ⟨X,A,B,st⟩ := ih (by omega)
    have use := st.use
    obtain ⟨F,f,dx⟩ := hr X (by omega)
    exact advance st f dx

theorem capable (hr : Resiste H (j+1))
    (room : r+charge s t n ≤ j) (mass : 2*L.card + loss b (n+1) < (n+1)*h) :
    Resiste (Ready H L h b s t) (r+1) := by
  by_contra no
  obtain ⟨X,A,B,st⟩ := initial hr no room
  have use := st.use
  obtain ⟨F,f,dx⟩ := hr X (by omega)
  obtain ⟨_,_,_,last⟩ := advance st f dx
  have a := card_le_card last.once
  have b' := card_le_card last.twice
  have v := last.val
  omega

theorem density (hr : Resiste H (j+1)) (wide : ∀ F ∈ H, h ≤ (F ∩ L).card)
    (room : r+charge s t n ≤ j) (mass : 2*L.card + loss b (n+1) < (n+1)*h) :
    Game H (Heavy L b) r s t := by
  intro X x
  obtain ⟨F,⟨f,n⟩,d⟩ := capable hr room mass X x
  exact ⟨F,⟨f,n L (Subset.refl _) (wide _ f)⟩,d⟩

#print axioms advance
#print axioms capable
#print axioms density
end Lock
