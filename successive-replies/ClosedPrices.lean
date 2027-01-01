import OrderedFrames

/-!
Select a veto that the later rows themselves still avoid. At each
stage test failure in the current residual family. The variable
surcharge pays for every permitted division of the remaining budget.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Escape
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r h b s t N c n u j : ℕ} {L X A B F P : Finset α}
variable {ok : ℕ → ℕ → Prop} {p : ℕ → ℕ}

def total (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total p n + p n

def Stable (M : Set (Finset α)) (L : Finset α) (h b : ℕ) (ok : ℕ → ℕ → Prop) :=
  ∀ F ∈ M, ∀ P ⊆ L, h ≤ (F ∩ P).card → ∀ s t : ℕ, ok s t → Next M (Heavy P b) s t F

structure Record (H : Set (Finset α)) (L X A B : Finset α) (n u h b : ℕ) : Prop where
  once : A ⊆ L
  twice : B ⊆ L
  val : n*h ≤ A.card + B.card + loss b n
  avoid : ∀ F ∈ H, Disjoint F X → (F ∩ B).card ≤ charge 0 b n
  future : ∀ G ∈ H, Disjoint G X → ∃ E : Finset α, E.card ≤ u ∧
    ∀ R ∈ H, Disjoint R X → Disjoint R E → (R ∩ G ∩ A).card ≤ n*b

theorem start (H : Set (Finset α)) (L : Finset α) (h b : ℕ) :
    Record H L ∅ ∅ ∅ 0 0 h b := by
  refine ⟨empty_subset _,empty_subset _,by simp [loss],by simp [charge],?_⟩
  intro _ _ _
  exact ⟨∅,by simp⟩

theorem extend (st : Record H L X A B n u h b)
    (f : F ∈ Replies H X) (pl : P ⊆ L) (now : h ≤ (F ∩ P).card)
    (fail : ¬ Next (Replies H X) (Heavy P b) s t F) :
    ∃ X' A' B', X ⊆ X' ∧ X'.card ≤ X.card + s + u ∧
      Record H L X' A' B' (n+1) (u+t) h b := by
  obtain ⟨U,cu,block⟩ := stopLast fail
  obtain ⟨V,cv,past⟩ := st.future _ f.1 f.2
  let X' := X ∪ U ∪ V
  have splitD {G : Finset α} (d : Disjoint G X') :
      (Disjoint G X ∧ Disjoint G U) ∧ Disjoint G V := by
    simpa only [X',disjoint_union_right] using d
  refine ⟨X',A ∪ (F ∩ P),B ∪ (F ∩ A),subset_union_left.trans subset_union_left,?_,?_,?_,?_,?_,?_⟩
  · have := tresCard X U V
    unfold X'
    omega
  · exact union_subset st.once (inter_subset_right.trans pl)
  · exact union_subset st.twice (inter_subset_right.trans st.once)
  · have miss := st.avoid _ f.1 f.2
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
    have a2 := past G g gx gv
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
  obtain ⟨Q,q,pq⟩ := stopTriple (block G ⟨g,gx⟩ gu)
  refine ⟨E ∪ Q,by have := card_union_le E Q; omega,?_⟩
  intro R o free d'
  have rx := (splitD free).1.1
  obtain ⟨re,rq⟩ := disjoint_union_right.mp d'
  have a1 := pe R o rx re
  have a2 : (F ∩ G ∩ R ∩ P).card ≤ b := le_of_not_gt (pq R ⟨o,rx⟩ rq)
  have sub : R ∩ G ∩ (A ∪ F ∩ P) ⊆ R ∩ G ∩ A ∪ F ∩ G ∩ R ∩ P := by
    intro x hx
    simp only [mem_inter,mem_union] at hx ⊢
    tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.succ_mul]
  omega

theorem build (cap : ∀ i < N, ∀ s t, ok s t → s+i*t ≤ p i)
    (no : ∀ X : Finset α, X.card ≤ total p N → ¬Stable (Replies H X) L h b ok)
    (lim : n ≤ N) : ∃ X A B u, Record H L X A B n u h b ∧
      X.card + (N-n)*u + total p (N-n) ≤ total p N := by
  induction n with
  | zero => exact ⟨∅,∅,∅,0,start H L h b,by simp⟩
  | succ n ih =>
    obtain ⟨X,A,B,u,st,price⟩ := ih (by omega)
    have bad := no X (by omega)
    unfold Stable at bad
    push Not at bad
    obtain ⟨F,f,P,pl,hp,s,t,ok',fail⟩ := bad
    obtain ⟨X',A',B',_,new,st'⟩ := extend st f pl hp fail
    refine ⟨X',A',B',u+t,st',?_⟩
    have pay := cap (N-(n+1)) (by omega) s t ok'
    rw [show N-n=N-(n+1)+1 by omega,Nat.succ_mul _ u,total] at price
    rw [Nat.mul_add _ u t]
    omega

theorem choose (H : Set (Finset α)) (cap : ∀ i < N, ∀ s t, ok s t → s+i*t ≤ p i)
    (mass : 2*L.card + loss b (N+1) < (N+1)*h) :
    ∃ X : Finset α, X.card ≤ total p N ∧ Stable (Replies H X) L h b ok := by
  by_contra! no
  obtain ⟨X,A,B,u,st,price⟩ := build cap no (le_refl N)
  have bad := no X (by omega)
  unfold Stable at bad
  push Not at bad
  obtain ⟨F,f,P,pl,hp,s,t,_,fail⟩ := bad
  obtain ⟨_,_,_,_,_,last⟩ := extend st f pl hp fail
  have a := card_le_card last.once
  have b' := card_le_card last.twice
  have v := last.val
  omega

theorem linear (n s t : ℕ) : total (fun i => s+i*t) n = charge s t n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [total,charge,ih]; omega

theorem fixedBudget (H : Set (Finset α)) (s t : ℕ)
    (mass : 2*L.card + loss b (N+1) < (N+1)*h) :
    ∃ X : Finset α, X.card ≤ charge s t N ∧
      ∀ F ∈ Replies H X, ∀ P ⊆ L, h ≤ (F ∩ P).card →
        Next (Replies H X) (Heavy P b) s t F := by
  obtain ⟨X,x,z⟩ := choose H (ok:=fun a d => a=s ∧ d=t) (p:=fun i => s+i*t)
    (fun i _ a d ad => by simp [ad.1,ad.2]) mass
  rw [linear] at x
  exact ⟨X,x,fun F f P pl v => z F f P pl v s t ⟨rfl,rfl⟩⟩

#print axioms extend
#print axioms build
#print axioms choose
#print axioms fixedBudget
end Lock.Closed
