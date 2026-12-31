import Contact

/-!
Two classes of replies to the same veto.
The resistance and pair bounds hold for one whole class.
-/
namespace Contact.Cluster
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {R : Lista α} {A B C X : Finset α}
variable {k T t b x r s h a : ℕ} {H F G : Set (Finset α)}

private theorem either_class (hr : Resiste H (2*t+1))
    (sub : ∀ B ∈ H, B ∈ F ∨ B ∈ G) :
    Resiste F (t+1) ∨ Resiste G (t+1) := by
  by_cases f : Resiste F (t+1)
  · exact Or.inl f
  right
  intro Y small
  unfold Resiste at f
  push Not at f
  obtain ⟨W,hw,nw⟩ := f
  have := card_union_le W Y
  obtain ⟨B,hB,d⟩ := hr (W ∪ Y) (by omega)
  obtain ⟨p,q⟩ := disjoint_union_right.mp d
  rcases sub B hB with u | v
  · exact (nw B u p).elim
  · exact ⟨B,v,q⟩

private theorem numeric
    (width : 9*a ≤ 5*T) (u : r+s ≤ a+h) (l : h ≤ r) (rr : h ≤ s)
    (side : (2*r ≤ a ∧ 2*s ≤ a) ∨ (a ≤ 2*r ∧ a ≤ 2*s))
    (alt : 125*T + 75*h < 225*max x (max s r) ∨
      125*T + 150*h + 75*min x (min s r) < 150*(x+s+r)) :
    5*T < 9*x ∨ 10*T < 12*x+9*a := by
  rcases alt with first|second
  · left
    omega
  · right
    rcases side with ⟨l₁,l₂⟩|⟨l₁,l₂⟩ <;> omega

private theorem pair (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A) (width : 9*(k-X.card) ≤ 5*T)
    (hb : B ∈ avoiding H X) (hc : C ∈ avoiding H X)
    (side : (2*(A ∩ B).card ≤ k-X.card ∧ 2*(A ∩ C).card ≤ k-X.card) ∨
      (k-X.card ≤ 2*(A ∩ B).card ∧ k-X.card ≤ 2*(A ∩ C).card)) :
    5*T < 9*(B ∩ C).card ∨ 10*T < 12*(B ∩ C).card+9*(k-X.card) := by
  have d : Disjoint (B ∪ C) X := disjoint_union_left.mpr ⟨hb.2,hc.2⟩
  have p := recorte xa d
  have := un A ra
  have eq := card_union_add_card_inter (A ∩ B) (A ∩ C)
  have f : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by ext; simp; grind
  have g : (A ∩ B) ∪ (A ∩ C) = A ∩ (B ∪ C) := by ext; simp; grind
  rw [f,g] at eq
  have l : A ∩ B ∩ C ⊆ A ∩ B := inter_subset_left
  have r : A ∩ B ∩ C ⊆ A ∩ C := by
    intro x h
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
  exact numeric width (by omega) (card_le_card l) (card_le_card r) side
    (triangle hp hr un rank (le_refl (125*T)) ra hb.1 hc.1)

theorem partition (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A)
    (cost : X.card ≤ T) (width : 9*(k-X.card) ≤ 5*T) :
    ∃ K ⊆ avoiding H X, Resiste K ((T-X.card)/2+1) ∧
      ∀ B ∈ K, ∀ C ∈ K,
        5*T < 9*(B ∩ C).card ∨ 10*T < 12*(B ∩ C).card+9*(k-X.card) := by
  let F : Set (Finset α) := {B | B ∈ avoiding H X ∧ 2*(A ∩ B).card ≤ k-X.card}
  let G : Set (Finset α) := {B | B ∈ avoiding H X ∧ k-X.card ≤ 2*(A ∩ B).card}
  have sub (B : Finset α) (hB : B ∈ avoiding H X) : B ∈ F ∨ B ∈ G := by
    rcases le_total (2*(A ∩ B).card) (k-X.card) with h|h
    · exact Or.inl ⟨hB,h⟩
    · exact Or.inr ⟨hB,h⟩
  have res : Resiste (avoiding H X) (2*((T-X.card)/2)+1) := by
    intro Y small
    exact inherits hr X Y (by omega)
  rcases either_class res sub with hf|hg
  · refine ⟨F,fun _ h => h.1,hf,?_⟩
    intro B hB C hC
    exact pair hp hr un rank ra xa width hB.1 hC.1 (Or.inl ⟨hB.2,hC.2⟩)
  · refine ⟨G,fun _ h => h.1,hg,?_⟩
    intro B hB C hC
    exact pair hp hr un rank ra xa width hB.1 hC.1 (Or.inr ⟨hB.2,hC.2⟩)

#print axioms partition

private theorem row_lower (un : ∀ i, (R i).card = k) (i : Idx)
    (edges : ∀ j, i ≠ j → t < b * ct R i j) :
    5*t < b*(2*k+excess R i) := by
  have v := local_row un i
  rw [← add_sum_erase _ (ct R i) (mem_univ i)] at v
  have self : ct R i i = k := by simp [ct,un]
  have hi : ∑ j ∈ univ.erase i, ct R i j ≤ 2*k + excess R i := by omega
  have sz : ((univ : Finset Idx).erase i).card = 5 := by
    rw [card_erase_of_mem (mem_univ i)]
    decide
  have nz : ((univ : Finset Idx).erase i).Nonempty := card_pos.mp (by omega)
  have pay := sum_lt_sum_of_nonempty (f:=fun _ => t) (g:=fun j => b*ct R i j)
    nz (fun j hj => edges j (mem_erase.mp hj).1.symm)
  rw [sum_const,Nat.nsmul_eq_mul,sz,← mul_sum] at pay
  exact pay.trans_le (Nat.mul_le_mul_left _ hi)

theorem cheap (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) :
    ∃ X ⊆ A, X.card = (7*k+9)/10 ∧
      ∃ K ⊆ avoiding H X, Resiste K (k/40+1) ∧
        (∀ B ∈ K, ∀ C ∈ K, 2*k < 5*(B ∩ C).card) ∧
        ∀ R : Lista α, (∀ i, R i ∈ K) → ∀ i, 0 < excess R i := by
  have := un A ra
  obtain ⟨X,xa,cx⟩ := exists_subset_card_eq (s:=A) (n:=(7*k+9)/10) (by omega)
  obtain ⟨K,sub,res,pairwise⟩ := partition hp hr un rank ra xa (by omega) (by omega)
  have good (B) (hb : B ∈ K) (C) (hc : C ∈ K) : 2*k < 5*(B ∩ C).card := by
    have := pairwise B hb C hc
    omega
  refine ⟨X,xa,cx,K,sub,fun Y h => res Y (by omega),good,?_⟩
  intro R rows i
  have p := row_lower (R:=R) (t:=2*k) (b:=5) (fun l => un _ (sub (rows l)).1) i
    (fun j _ => good _ (rows i) _ (rows j))
  omega

theorem strong (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) :
    ∃ X ⊆ A, X.card = (13*k+17)/18 ∧
      ∃ K ⊆ avoiding H X, Resiste K (k/72+1) ∧
        (∀ B ∈ K, ∀ C ∈ K, 5*k < 12*(B ∩ C).card) ∧
        ∀ R : Lista α, (∀ i, R i ∈ K) → ∀ i, k < 12*excess R i := by
  have := un A ra
  obtain ⟨X,xa,cx⟩ := exists_subset_card_eq (s:=A) (n:=(13*k+17)/18) (by omega)
  obtain ⟨K,sub,res,pairwise⟩ := partition hp hr un rank ra xa (by omega) (by omega)
  have good (B) (hb : B ∈ K) (C) (hc : C ∈ K) : 5*k < 12*(B ∩ C).card := by
    have := pairwise B hb C hc
    omega
  refine ⟨X,xa,cx,K,sub,fun Y h => res Y (by omega),good,?_⟩
  intro R rows i
  have p := row_lower (R:=R) (t:=5*k) (b:=12) (fun l => un _ (sub (rows l)).1) i
    (fun j _ => good _ (rows i) _ (rows j))
  omega

#print axioms cheap
#print axioms strong
end Contact.Cluster
