import BarrierModel

/-!
A parity condition at equality for the six fixed vetoes.
No matching theorem is required. One omitted pair suffices.
Research directed by Fernando Moreno Ruiz.
-/
namespace MaskParity
open Finset Seis
variable {α : Type*} [DecidableEq α] {X S A B : Finset α}
variable {V : Lista α} {i j a b : Idx}

/-- Restrict two balanced sets to a side S. The number in both of them
equals the number in neither as soon as the two classes cannot be
separated by the cut. -/
theorem equal_sides (ax : A ⊆ X) (bx : B ⊆ X) (sx : S ⊆ X)
    (ca : 2*A.card=X.card) (cb : 2*B.card=X.card)
    (link : ∀ x∈A ∩ B, ∀ y∈X \ (A ∪ B), x ∈ S ↔ y ∈ S) :
    (A ∩ S).card + (B ∩ S).card = S.card := by
  let D := A ∩ B
  let E := X \ (A ∪ B)
  have size : D.card = E.card := by
    have := card_union_add_card_inter A B
    have := card_sdiff_add_card_eq_card (union_subset ax bx)
    unfold D E
    omega
  have side : (D ∩ S).card = (E ∩ S).card := by
    by_cases non : D.Nonempty
    · obtain ⟨x,xd⟩ := non
      obtain ⟨y,ye⟩ := card_pos.mp (show 0<E.card by rw [← size]; exact card_pos.mpr ⟨x,xd⟩)
      have fd (z : α) (h : z∈D) : z∈S ↔ x∈S :=
        (link z h y ye).trans (link x xd y ye).symm
      have fe (z : α) (h : z∈E) : z∈S ↔ x∈S := (link x xd z h).symm
      by_cases good : x∈S
      · have d : D ⊆ S := fun z h => (fd z h).mpr good
        have e : E ⊆ S := fun z h => (fe z h).mpr good
        rwa [inter_eq_left.mpr d,inter_eq_left.mpr e]
      have d : Disjoint D S := disjoint_left.mpr fun _ h z => good ((fd _ h).mp z)
      have e : Disjoint E S := disjoint_left.mpr fun _ h z => good ((fe _ h).mp z)
      rw [disjoint_iff_inter_eq_empty.mp d,disjoint_iff_inter_eq_empty.mp e]
    have zero := not_nonempty_iff_eq_empty.mp non
    have e : E = ∅ := card_eq_zero.mp (by rw [← size,zero,card_empty])
    rw [zero,e]
  have h := card_union_add_card_inter (A ∩ S) (B ∩ S)
  have f : (A ∩ S) ∩ (B ∩ S) = D ∩ S := by ext; simp [D]
  have g : S \ ((A ∩ S) ∪ (B ∩ S)) = E ∩ S := by
    ext x
    have := @sx x
    simp only [E,mem_sdiff,mem_inter,mem_union]
    tauto
  have u := card_sdiff_add_card_eq_card
    (show (A ∩ S) ∪ (B ∩ S) ⊆ S from union_subset inter_subset_right inter_subset_right)
  rw [g] at u
  rw [f] at h
  omega

def fiber (X : Finset α) (V : Lista α) (i : Idx) := X ∩ V i

theorem pair_sum (balanced : ∀ u, 2*(fiber X V u).card = X.card)
    (three : ∀ x∈X, (occ V x).card=3)
    (hit : ∀ x∈X, ∀ y∈X, ∃ t, x∈V t ∧ y∈V t)
    (cover : ∀ x∈X, x∈V i ↔ x∉V j)
    (ai : a≠i) (aj : a≠j) (bi : b≠i) (bj : b≠j) (ab : a≠b) :
    (fiber X V a ∩ fiber X V i).card + (fiber X V b ∩ fiber X V i).card =
      (fiber X V i).card := by
  apply equal_sides inter_subset_left inter_subset_left inter_subset_left (balanced a) (balanced b)
  intro x xd y ye
  have xa := (mem_inter.mp (mem_inter.mp xd).1).2
  have xb := (mem_inter.mp (mem_inter.mp xd).2).2
  have xx := (mem_inter.mp (mem_inter.mp xd).1).1
  obtain ⟨yx,ny⟩ := mem_sdiff.mp ye
  have ya : y∉V a := fun p => ny (mem_union_left _ (mem_inter.mpr ⟨yx,p⟩))
  have yb : y∉V b := fun p => ny (mem_union_right _ (mem_inter.mpr ⟨yx,p⟩))
  obtain ⟨t,xt,yt⟩ := hit x xx y yx
  have ta : t≠a := by rintro rfl; exact ya yt
  have tb : t≠b := by rintro rfl; exact yb yt
  have use : t=i ∨ t=j := by
    have sub : ({a,b,t} : Finset Idx) ⊆ occ V x := by
      intro r h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl <;> exact mem_occ.mpr (by assumption)
    have size : ({a,b,t} : Finset Idx).card = 3 := by
      simp [ab,ta.symm,tb.symm]
    have eq := eq_of_subset_of_card_le sub (by rw [size,three _ xx])
    by_cases e : x∈V i
    · have h : i ∈ occ V x := mem_occ.mpr e
      rw [← eq] at h
      simp [ai.symm,bi.symm] at h
      exact .inl h.symm
    have h : j ∈ occ V x := mem_occ.mpr (not_not.mp (mt (cover _ xx).mpr e))
    rw [← eq] at h
    simp [aj.symm,bj.symm] at h
    exact .inr h.symm
  simp only [mem_inter,xx,yx,true_and]
  rcases use with rfl|rfl
  · exact iff_of_true xt yt
  exact iff_of_false (fun h => (cover _ xx).mp h xt) (fun h => (cover _ yx).mp h yt)

theorem divisible (balanced : ∀ u, 2*(fiber X V u).card = X.card)
    (three : ∀ x∈X, (occ V x).card=3)
    (hit : ∀ x∈X, ∀ y∈X, ∃ t, x∈V t ∧ y∈V t)
    (ij : i≠j) (cover : ∀ x∈X, x∈V i ↔ x∉V j) : 4 ∣ X.card := by
  let L : Finset Idx := univ \ {i,j}
  have cl : L.card=4 := by
    unfold L
    rw [card_sdiff_of_subset (subset_univ _),seis]
    simp [ij]
  obtain ⟨D,s,sz⟩ := exists_subset_card_eq (s:=L) (n:=3) (by omega)
  obtain ⟨a,b,c,ab,ac,bc,e⟩ := card_eq_three.mp sz
  rw [e] at s
  have ha := s (show a∈({a,b,c} : Finset Idx) by simp)
  have hb := s (show b∈({a,b,c} : Finset Idx) by simp)
  have hc := s (show c∈({a,b,c} : Finset Idx) by simp)
  simp [L] at ha hb hc
  have h1 := pair_sum balanced three hit cover ha.1 ha.2 hb.1 hb.2 ab
  have h2 := pair_sum balanced three hit cover ha.1 ha.2 hc.1 hc.2 ac
  have h3 := pair_sum balanced three hit cover hb.1 hb.2 hc.1 hc.2 bc
  have := balanced i
  exact ⟨(fiber X V a ∩ fiber X V i).card,by omega⟩

#print axioms equal_sides
#print axioms pair_sum
#print axioms divisible
end MaskParity
