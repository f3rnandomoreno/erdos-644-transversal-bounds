import DualReplies

namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D E : Finset α}
variable {H : Set (Finset α)} {m x y S K a c U V r t : ℕ}

def productCost (A B D E : Finset α) :=
  (A ∩ B).card + (A ∩ D).card + (A ∩ E).card

/-- A direct consequence of the two product inequalities proved in
Moreno Ruiz, §2. Take r equal to b minus the largest exclusive class. -/
def ProductInput (H : Set (Finset α)) (m : ℕ) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, ∀ D ∈ H, ∀ E ∈ H,
  Disjoint A ((B ∩ D) ∩ E) → ((B ∩ D) ∩ E).card ≤ m →
  ∃ r : ℕ, 2*m+r < ((B ∩ D) ∩ E).card+2*productCost A B D E ∧
    (r < (A ∩ E).card → productCost A B D E + (B ∩ D).card ≤ 3*m+((B ∩ D) ∩ E).card →
      2*m < ((B ∩ D) ∩ E).card + productCost A B D E + r)

def outer (A C B E : Finset α) := (B ∩ E) \ (A ∪ C)

private theorem summed (sx : 5*m ≤ 3*x) (xy : x ≤ y) (risk : 248*x+124*y+93*S ≤ 750*m)
    (bound : K+3*m ≤ x+y) (cuts : a+c+8*m < K+4*x+S) (total : U+V = S+a+c)
    (left : 2*m+r < K+2*U) (right : 2*m+t < K+2*V)
    (fixA : r < a → U+y ≤ 3*m+K → 2*m < K+U+r)
    (fixC : t < c → V+y ≤ 3*m+K → 2*m < K+V+t) : False := by
  have large : 13*m < 50*(a+c) := by
    linarith only [left,right,Nat.zero_le r,Nat.zero_le t,total,bound,risk,sx,xy]
  have small : 50*(r+t) < 13*m := by
    linarith only [left,right,total,cuts,bound,risk,xy,Nat.zero_le m]
  by_cases h : r < a
  · have u : U+y ≤ 3*m+K := by
      linarith only [right,Nat.zero_le t,total,cuts,bound,risk,sx,xy,Nat.zero_le S]
    linarith only [fixA h u,right,Nat.zero_le t,total,cuts,bound,risk,xy,Nat.zero_le S,small]
  have h' : t < c := by omega
  have v : V+y ≤ 3*m+K := by
    linarith only [left,Nat.zero_le r,total,cuts,bound,risk,sx,xy,Nat.zero_le S]
  linarith only [fixC h' v,left,Nat.zero_le r,total,cuts,bound,risk,xy,Nat.zero_le S,small]

private theorem innerCost (A C B D : Finset α) :
    2*((B ∩ D) ∩ (A ∪ C)).card ≤ charge A C B D := by
  have h : (B ∩ D) ∩ (A ∪ C) ⊆ ((B ∩ D) ∩ A) ∪ ((B ∩ D) ∩ C) := by
    intro i hi
    simp only [mem_inter,mem_union] at hi ⊢
    grind
  have b := (card_le_card h).trans (card_union_le ..)
  have f : ∀ Z : Finset α, ((B ∩ D) ∩ Z).card ≤ (Z ∩ B).card ∧
      ((B ∩ D) ∩ Z).card ≤ (Z ∩ D).card := by
    intro Z
    constructor <;> apply card_le_card <;> intro i hi <;>
      simp only [mem_inter] at hi ⊢ <;> grind
  obtain ⟨a1,a2⟩ := f A
  obtain ⟨c1,c2⟩ := f C
  unfold charge
  omega

private theorem outerCost (size : E.card ≤ 4*m) (ex : Disjoint E (A ∩ C))
    (col : 12*m < (outer A C B E).card+(outer A C D E).card+4*(A ∩ C).card+charge A C B D) :
    (A ∩ E).card+(C ∩ E).card+8*m < ((B ∩ D) ∩ E).card+4*(A ∩ C).card+charge A C B D := by
  have sep : Disjoint (A ∩ E) (C ∩ E) := by
    rw [disjoint_left]
    intro i hi hj
    exact disjoint_left.mp ex (mem_inter.mp hi).2
      (mem_inter.mpr ⟨(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩)
  have cut : Disjoint ((A ∩ E) ∪ (C ∩ E)) (outer A C B E ∪ outer A C D E) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [outer,mem_inter,mem_union,mem_sdiff] at hi hj
    grind
  have sub : ((A ∩ E) ∪ (C ∩ E)) ∪ (outer A C B E ∪ outer A C D E) ⊆ E := by
    intro i hi
    simp only [outer,mem_inter,mem_union,mem_sdiff] at hi
    grind
  have bound := card_le_card sub
  rw [card_union_of_disjoint cut,card_union_of_disjoint sep] at bound
  have both : outer A C B E ∩ outer A C D E ⊆ (B ∩ D) ∩ E := by
    intro i hi
    simp only [outer,mem_inter,mem_union,mem_sdiff] at hi ⊢
    grind
  have eq := card_union_add_card_inter (outer A C B E) (outer A C D E)
  have common := card_le_card both
  omega

set_option maxHeartbeats 1300000 in
theorem low (hr : Resiste H (3*m+1)) (size : ∀ F ∈ H, F.card ≤ 4*m)
    (products : ProductInput H m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sx : 5*m ≤ 3*(A ∩ C).card) (xy : (A ∩ C).card ≤ (B ∩ D).card)
    (risk : 248*(A ∩ C).card+124*(B ∩ D).card+93*charge A C B D ≤ 750*m)
    (lo : (A ∩ C).card+(B ∩ D).card ≤ 4*m)
    (cols : ∀ E ∈ H, Disjoint E (A ∩ C) →
      12*m < (outer A C B E).card+(outer A C D E).card+4*(A ∩ C).card+charge A C B D) :
    False := by
  let W := (B ∩ D) ∩ (A ∪ C)
  let Z := (A ∩ C) ∪ W
  have c := innerCost A C B D
  have z : Z.card ≤ (A ∩ C).card + W.card := card_union_le ..
  have fit : Z.card ≤ 3*m := by unfold W at z; omega
  obtain ⟨E,he,sep,bnd⟩ := reply hr Z ((B ∩ D) \ W) fit
  obtain ⟨ex,ew⟩ := disjoint_union_right.mp sep
  have diff : ((B ∩ D) \ W) ∩ E = (B ∩ D) ∩ E := by
    ext i
    have d : i ∈ E → i ∉ W := fun h => disjoint_left.mp ew h
    simp only [mem_inter,mem_sdiff]
    grind
  rw [diff] at bnd
  have w : W ⊆ B ∩ D := inter_subset_left
  rw [card_sdiff_of_subset w] at bnd
  have b := card_le_card w
  have uk : ((B ∩ D) ∩ E).card+3*m ≤ (A ∩ C).card+(B ∩ D).card := by omega
  have km : ((B ∩ D) ∩ E).card ≤ m := by omega
  have miss : Disjoint (A ∪ C) ((B ∩ D) ∩ E) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨bd,e⟩ := mem_inter.mp hj
    exact disjoint_left.mp ew e (mem_inter.mpr ⟨bd,hi⟩)
  obtain ⟨da,pa,qa⟩ := products A ha B hb D hd E he (miss.mono_left subset_union_left) km
  obtain ⟨dc,pc,qc⟩ := products C hc B hb D hd E he (miss.mono_left subset_union_right) km
  refine summed sx xy risk uk (outerCost (size E he) ex (cols E he ex)) ?_ pa pc qa qc
  unfold productCost charge
  omega

#print axioms low
end FractionalDual.Query
