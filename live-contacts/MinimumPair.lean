import PairCluster
import CommonBridge

/-!
A minimum pair overlap allows both sides to be protected. Both choices
refer to the same pair of replies. The contact subclass is taken last.
Research directed by Fernando Moreno Ruiz.
-/
namespace MinimumPair
open Finset Cobertura Seis CrossTraces PairPayment PairBranch SplitVetos
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D Z F G : Finset α} {k T r : ℕ}

def Least (H : Set (Finset α)) (A B : Finset α) :=
  ∀ C ∈ H, ∀ D ∈ H, (A ∩ B).card ≤ (C ∩ D).card

theorem exists_pair (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) :
    ∃ A ∈ H, ∃ B ∈ H, Least H A B ∧ (A ∩ B).card + T ≤ k := by
  classical
  obtain ⟨U,u,_⟩ := hr ∅ (by simp)
  obtain ⟨V,v,small⟩ := Spreading.distant hr un tk u
  let P (p : ℕ) := ∃ A ∈ H, ∃ B ∈ H, (A ∩ B).card = p
  have ex : ∃ p, P p := ⟨_,U,u,V,v,rfl⟩
  obtain ⟨A,a,B,b,eq⟩ := Nat.find_spec ex
  have least : Least H A B := by
    intro C c D d
    rw [eq]
    exact Nat.find_min' ex (show P (C ∩ D).card from ⟨C,c,D,d,rfl⟩)
  have := least U u V v
  exact ⟨A,a,B,b,least,by omega⟩

private theorem protect {L W : Finset α} (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abd : A ∩ B ∩ D = ∅)
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z)
    (hit : Hits H (Z ∪ paid A B Z F G))
    (lz : L ⊆ Z) (fit : L.card + (paid A B Z F G).card ≤ T)
    (left : D ∩ A ⊆ L ∨ paid A B Z F G ∩ B ⊆ W)
    (right : D ∩ B ⊆ L ∨ paid A B Z F G ∩ A ⊆ W) :
    2*T < D.card + (paid A B Z F G).card + ((A ∩ B) ∪ W).card := by
  have large := (lower_of_hits hr hit).trans (card_union_le _ _)
  obtain ⟨S,ls,sz,cs⟩ := exists_subsuperset_card_eq
    (n := T-(paid A B Z F G).card) lz (by omega) (by omega)
  have h := PairPayment.switch hp hr a b d f g abd block fz gz sz (by omega)
    (left.imp_left (fun h => h.trans ls)) (right.imp_left (fun h => h.trans ls))
  have low := (lower_of_hits hr h).trans (card_union_le _ _)
  have rem := card_sdiff_add_card_eq_card (sz.trans zd)
  omega

/-- Eliminate a small shared trace by protecting each of the two contacts
in turn. Only endpoints with genuine partners in Z are counted. -/
theorem both (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (f : F∈H) (g : G∈H)
    (abd : A ∩ B ∩ D = ∅)
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z) (fz : Disjoint F Z) (gz : Disjoint G Z)
    (hit : Hits H (Z ∪ paid A B Z F G))
    (low : (paid A B Z F G).card + (D ∩ A).card ≤ T)
    (low' : (paid A B Z F G).card + (D ∩ B).card ≤ T) :
    4*T + ((A ∩ B) ∩ paid A B Z F G).card <
      2*D.card + 2*(A ∩ B).card + 3*(paid A B Z F G).card := by
  let E := paid A B Z F G
  let P := A ∩ B
  have az : D ∩ A ⊆ Z := (inter_subset_inter (Subset.refl _) subset_union_left).trans block
  have bz : D ∩ B ⊆ Z := (inter_subset_inter (Subset.refl _) subset_union_right).trans block
  have l := protect (W:=E ∩ A) hp hr a b d f g abd zd block fz gz hit az (by omega)
    (.inl (Subset.refl _)) (.inr (Subset.refl _))
  have rgt := protect (W:=E ∩ B) hp hr a b d f g abd zd block fz gz hit bz (by omega)
    (.inr (Subset.refl _)) (.inl (Subset.refl _))
  have h₁ : (P ∪ (E ∩ A)) ∩ (P ∪ (E ∩ B)) = P := by
    ext x
    simp only [P,mem_inter,mem_union]
    grind
  have h₂ : (P ∪ (E ∩ A)) ∪ (P ∪ (E ∩ B)) ⊆ P ∪ E := by
    intro x h
    simp only [mem_inter,mem_union] at *
    grind
  have sz := card_union_add_card_inter (P ∪ (E ∩ A)) (P ∪ (E ∩ B))
  rw [h₁] at sz
  have le := card_le_card h₂
  have p := card_union_add_card_inter P E
  unfold P E at *
  omega

/-- Retain the two inequalities separately, so the strict comparison
works for every parity of k and T. -/
theorem paid_minimum (hp : P7 H) (hr : Resiste H (T+1))
    (a : A∈H) (b : B∈H) (d : D∈H) (least : Least H A B)
    (far : (A ∩ B).card + T ≤ k) (kd : D.card = k) (abd : A ∩ B ∩ D = ∅)
    (zd : Z ⊆ D) (block : D ∩ (A ∪ B) ⊆ Z) (size : Z.card+r=T)
    (f : F ∈ Replies H Z) (g : G ∈ Replies H Z)
    (cost : PartnerCost H A B Z k T) :
    6*T < 4*k + 3*(paid A B Z F G).card ∨
    2*T+r < k + 3*(paid A B Z F G).card := by
  obtain ⟨hit,coarse⟩ := cost F f G g
  have da := least D d A a
  have db := least D d B b
  have u : (D ∩ A) ∪ (D ∩ B) ⊆ Z := by
    intro x h
    apply block
    simp only [mem_inter,mem_union] at h ⊢
    grind
  have v : (D ∩ A) ∩ (D ∩ B) = ∅ := by
    ext x
    have := Finset.ext_iff.mp abd x
    simp only [mem_inter,notMem_empty] at *
    grind
  have split := card_union_add_card_inter (D ∩ A) (D ∩ B)
  rw [v,card_empty] at split
  have cap := card_le_card u
  by_cases small : k + 3*(paid A B Z F G).card ≤ 2*T+r
  · have final := both hp hr a b d f.1 g.1 abd zd block f.2 g.2 hit (by omega) (by omega)
    left
    omega
  exact Or.inr (by omega)

/-- The two alternatives give one lower bound for all the replies to
a common veto. The conditional transversal also holds in the dense branch. -/
def Result (H : Set (Finset α)) (A B Z : Finset α) (k T r : ℕ) :=
  Resiste (Replies H Z) (r+1) ∧
  CommonBridge.Contacts H Z k T r ∧
  ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z,
    k < 6*(share A B F G).card ∧
    (6*T < 4*k + 3*(share A B F G).card ∨ 2*T+r < k + 3*(share A B F G).card) ∧
    (4*k+5*r ≤ 5*T+2*(A ∩ B).card+2 → Hits H (Z ∪ share A B F G))

theorem fixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (a : A∈H) (b : B∈H)
    (least : Least H A B) (budget : 2*k+9*r ≤ 3*T) :
    ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Result H A B Z k T r := by
  obtain ⟨V,v,val⟩ := Spreading.distant hr un tk a
  have far := (Nat.add_le_add_right (least A a V v) T).trans val
  rcases alternatives hp hr un tk a b (r := r) (by omega) with first|second
  · obtain ⟨D,d,abd,sz,cost⟩ := first
    obtain ⟨Z,block,zd,cz⟩ := exists_subsuperset_card_eq
      (n := T-r) (show D ∩ (A ∪ B) ⊆ D from inter_subset_left) (by omega)
      (by rw [un D d]; omega)
    have eq : Z.card+r=T := by omega
    have old := cost Z block zd eq
    have contact := CommonBridge.contacts hp hr un rank d zd eq (by omega)
    refine ⟨D,d,Z,zd,eq,inherit_resistance hr eq.le,contact,?_⟩
    intro F f G g
    have pi := paid_minimum hp hr a b d least far (un D d) abd zd block eq f g old
    have sz := card_le_card (PairPayment.sub A B Z F G)
    refine ⟨by omega,by omega,?_⟩
    intro _ J j
    obtain ⟨x,hx⟩ := (old F f G g).1 J j
    exact ⟨x,inter_subset_inter (Subset.refl _) (union_subset_union
      (Subset.refl _) (PairPayment.sub A B Z F G)) hx⟩
  obtain ⟨Z,pz,za,cz⟩ := exists_subsuperset_card_eq
    (n := T-r) (show A ∩ B ⊆ A from inter_subset_left) (by omega)
    (by rw [un A a]; omega)
  have eq : Z.card+r=T := by omega
  have contact := CommonBridge.contacts hp hr un rank a za eq (by omega)
  refine ⟨A,a,Z,za,eq,inherit_resistance hr eq.le,contact,?_⟩
  intro F f G g
  obtain ⟨val',_,hit⟩ := second.2 Z pz (za.trans subset_union_left) eq F f G g
  exact ⟨by omega,.inl (by omega),hit⟩

/-- No disjointness, positive q or divisibility hypothesis. -/
theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) :
    let r := (3*T-2*k)/9
    k/36 ≤ r ∧
    ∃ A ∈ H, ∃ B ∈ H, Least H A B ∧ (A ∩ B).card+T ≤ k ∧
      ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Result H A B Z k T r := by
  obtain ⟨A,a,B,b,least,far⟩ := exists_pair hr un tk
  dsimp only
  exact ⟨by omega,A,a,B,b,least,far,fixed hp hr un rank tk a b least (by omega)⟩

#print axioms exists_pair
#print axioms both
#print axioms paid_minimum
#print axioms fixed
#print axioms main
end MinimumPair
