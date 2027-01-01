import LockDensity

/-!
The second and last prices can be chosen after the first row and
the target have been fixed. This extends LockDensity by a least-price
choice. The field u below accumulates the last prices already chosen.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Ordered
open Finset Cobertura Escape
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r h b s t N c n u j : ℕ} {L X A B F : Finset α}

def Good (H : Set (Finset α)) (L : Finset α) (h b N c : ℕ) :=
  {F | F ∈ H ∧ ∀ P ⊆ L, h ≤ (F ∩ P).card → ∀ s t : ℕ,
    2*s+N*t ≤ c+t → Next H (Heavy P b) s t F}

def Fails (H : Set (Finset α)) (L : Finset α) (h b N c : ℕ) (F : Finset α) (t : ℕ) :=
  ∃ P ⊆ L, h ≤ (F ∩ P).card ∧ ∃ s : ℕ, 2*s+N*t ≤ c+t ∧ ¬Next H (Heavy P b) s t F

structure Ledger (H : Set (Finset α)) (L X A B : Finset α) (n u r N c h b : ℕ) : Prop where
  use : 2*X.card + N*u ≤ 2*r + n*c + n*u
  first : ∀ F ∈ H, Disjoint F X → ∃ t, Fails H L h b N c F t
  sorted : ∀ F ∈ H, Disjoint F X → ∀ t, Fails H L h b N c F t → u ≤ n*t
  once : A ⊆ L
  twice : B ⊆ L
  val : n*h ≤ A.card + B.card + loss b n
  avoid : ∀ F ∈ H, Disjoint F X → (F ∩ B).card ≤ charge 0 b n
  future : ∀ G ∈ H, Disjoint G X → ∃ E : Finset α, E.card ≤ u ∧
    ∀ R ∈ H, Disjoint R E → (R ∩ G ∩ A).card ≤ n*b

theorem start (no : ¬Resiste (Good H L h b N c) (r+1)) :
    ∃ X A B u, Ledger H L X A B 0 u r N c h b := by
  obtain ⟨X,x,z⟩ := failed no
  refine ⟨X,∅,∅,0,by simp; omega,?_,by simp,
    empty_subset _,empty_subset _,by simp [loss],by simp [charge],?_⟩
  · intro F f d
    by_contra nf
    refine z F ⟨f,?_⟩ d
    intro P pl wide s t st
    by_contra fail
    exact nf ⟨t,P,pl,wide,s,st,fail⟩
  intro _ _ _
  exact ⟨∅,by simp⟩

theorem cheapest (st : Ledger H L X A B n u r N c h b)
    (existsRow : ∃ F ∈ H, Disjoint F X) :
    ∃ F ∈ H, Disjoint F X ∧ ∃ t, Fails H L h b N c F t ∧
      ∀ G ∈ H, Disjoint G X → ∀ v, Fails H L h b N c G v → t ≤ v := by
  classical
  have avail : ∃ t, ∃ F ∈ H, Disjoint F X ∧ Fails H L h b N c F t := by
    obtain ⟨F,f,d⟩ := existsRow
    obtain ⟨t,e⟩ := st.first _ f d
    exact ⟨t,F,f,d,e⟩
  obtain ⟨F,f,d,e⟩ := Nat.find_spec avail
  exact ⟨F,f,d,Nat.find avail,e,fun G g dx _ a => Nat.find_min' avail ⟨G,g,dx,a⟩⟩

theorem step (st : Ledger H L X A B n u r N c h b)
    (existsRow : ∃ F ∈ H, Disjoint F X) :
    ∃ X' A' B' u', Ledger H L X' A' B' (n+1) u' r N c h b := by
  obtain ⟨F,f,dx,t,err,least⟩ := cheapest st existsRow
  have last := st.sorted _ f dx t err
  obtain ⟨P,pl,now,s,fees,fail⟩ := err
  obtain ⟨U,cu,block⟩ := stopLast fail
  obtain ⟨V,cv,past⟩ := st.future _ f dx
  let X' := X ∪ U ∪ V
  have splitD {G : Finset α} (d : Disjoint G X') :
      (Disjoint G X ∧ Disjoint G U) ∧ Disjoint G V := by
    simpa only [X',disjoint_union_right] using d
  refine ⟨X',A ∪ (F ∩ P),B ∪ (F ∩ A),u+t,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have use := st.use
    have := tresCard X U V
    rw [Nat.mul_add N u t,Nat.succ_mul n c,Nat.succ_mul n (u+t),Nat.mul_add n u t]
    unfold X'
    omega
  · exact fun G g d => st.first G g (splitD d).1.1
  · intro G g d v err'
    have pastBound := st.sorted G g (splitD d).1.1 v err'
    have nextBound := least G g (splitD d).1.1 v err'
    rw [Nat.succ_mul]
    omega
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
  refine ⟨E ∪ Q,by have := card_union_le E Q; omega,?_⟩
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

theorem enough (st : Ledger H L X A B n u r N c h b)
    (lim : n ≤ N) (room : 2*r+N*c ≤ 2*j+1) : X.card ≤ j := by
  have up := Nat.mul_le_mul_right u lim
  have cp := Nat.mul_le_mul_right c lim
  have := st.use
  omega

theorem initial (hr : Resiste H (j+1))
    (no : ¬Resiste (Good H L h b N c) (r+1)) (room : 2*r+N*c ≤ 2*j+1)
    (lim : n ≤ N) : ∃ X A B u, Ledger H L X A B n u r N c h b := by
  induction n with
  | zero => exact start no
  | succ n ih =>
    obtain ⟨X,A,B,u,st⟩ := ih (by omega)
    have use := enough st (by omega) room
    exact step st (hr X (by omega))

theorem allPrices (hr : Resiste H (j+1)) (room : 2*r+N*c ≤ 2*j+1)
    (mass : 2*L.card + loss b (N+1) < (N+1)*h) :
    Resiste (Good H L h b N c) (r+1) := by
  by_contra no
  obtain ⟨X,A,B,u,st⟩ := initial hr no room (le_refl N)
  have use := enough st (le_refl N) room
  obtain ⟨_,_,_,_,last⟩ := step st (hr X (by omega))
  have a := card_le_card last.once
  have b' := card_le_card last.twice
  have v := last.val
  omega

#print axioms cheapest
#print axioms step
#print axioms enough
#print axioms allPrices
end Lock.Ordered
