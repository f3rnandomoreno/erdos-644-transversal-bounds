import Triangle

/-!
Double counting on a six-position list of arbitrary point degrees.
No assumption is made about distinctness of the six rows or the ambient type.
-/

namespace Contact
open Finset Seis Amplitud
variable {α : Type*} [DecidableEq α] {R : Lista α} {A : Finset α}
variable {i j : Idx} {k : ℕ}

def other (i j : Idx) : Finset Idx := (univ.erase i).erase j

theorem mem_other {l : Idx} : l ∈ other i j ↔ l ≠ i ∧ l ≠ j := by
  simp [other,and_comm]

theorem other_card (ne : i ≠ j) : (other i j).card = 4 := by
  have ji : j ∈ (univ : Finset Idx).erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  rw [other,card_erase_of_mem ji,card_erase_of_mem (mem_univ i)]
  decide

theorem apart (f : Idx → ℕ) (ne : i ≠ j) :
    (∑ l : Idx, f l) = f i + f j + ∑ l ∈ other i j, f l := by
  have ji : j ∈ (univ : Finset Idx).erase i := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ f ji,other,add_assoc]

def ct (R : Lista α) (i j : Idx) := (R i ∩ R j).card
def tr (R : Lista α) (A : Finset α) (i : Idx) := (A ∩ R i).card
def lost (R : Lista α) (A : Finset α) (i j : Idx) := (((A ∩ base R) \ R i) \ R j).card

theorem ct_symm (R : Lista α) (i j : Idx) : ct R i j = ct R j i := by
  unfold ct
  rw [inter_comm]

theorem in_union (R : Lista α) (i : Idx) : R i ⊆ base R :=
  fun _ h => mem_biUnion.mpr ⟨i,mem_univ i,h⟩

theorem tr_le (R : Lista α) (A : Finset α) (i : Idx) :
    tr R A i ≤ (A ∩ base R).card := by
  exact card_le_card (inter_subset_inter (Subset.refl A) (in_union R i))

theorem tr_eq (R : Lista α) (A : Finset α) (i : Idx) :
    (A ∩ base R) ∩ R i = A ∩ R i := by
  ext x
  have := @in_union _ _ R i x
  simp only [mem_inter]
  grind

theorem contact_id (R : Lista α) (A : Finset α) (i j : Idx) :
    tr R A i + tr R A j + lost R A i j =
      (A ∩ base R).card + (A ∩ R i ∩ R j).card := by
  have first := card_sdiff_add_card_inter (A ∩ base R) (R i)
  rw [tr_eq] at first
  have second := card_sdiff_add_card_inter ((A ∩ base R) \ R i) (R j)
  have last := card_sdiff_add_card_inter (A ∩ R j) (R i)
  have e : ((A ∩ base R) \ R i) ∩ R j = (A ∩ R j) \ R i := by
    ext x
    have := @in_union _ _ R j x
    simp only [mem_inter,mem_sdiff]
    grind
  rw [e] at second
  rw [inter_right_comm A (R j) (R i)] at last
  unfold tr lost
  omega

private def countAt (R : Lista α) (I : Finset Idx) (x : α) : ℕ :=
  ∑ l ∈ I, ind (R l) x

private theorem all_deg (R : Lista α) (x : α) :
    countAt R univ x = (occ R x).card := by
  simp only [countAt,occ,card_filter,ind]

private theorem visits (R : Lista α) (V : Finset α) (I : Finset Idx) :
    (∑ l ∈ I, (V ∩ R l).card) = ∑ x ∈ V, countAt R I x := by
  unfold countAt
  rw [sum_comm (s:=V)]
  apply sum_congr rfl
  intro l _
  have f : V ∩ R l = V.filter (fun x => x ∈ R l) := by
    ext; simp
  rw [f,card_filter]
  rfl

theorem visits_all (R : Lista α) (V : Finset α) :
    (∑ l : Idx, (V ∩ R l).card) = ∑ x ∈ V, (occ R x).card := by
  simp only [visits, all_deg]

theorem separate (un : ∀ l, (R l).card = k) (ne : i ≠ j) :
    (∑ l : Idx, ∑ m : Idx, ct R l m) =
      2*k + 2*ct R i j +
      2*(∑ l ∈ other i j, (ct R i l + ct R j l)) +
      ∑ l ∈ other i j, ∑ m ∈ other i j, ct R l m := by
  have e (l : Idx) : ct R l l = k := by simp [ct,un]
  have many : (∑ l ∈ other i j, ∑ m : Idx, ct R l m) =
      ∑ l ∈ other i j, ((ct R i l + ct R j l) + ∑ m ∈ other i j, ct R l m) := by
    apply sum_congr rfl
    intro l _
    rw [apart _ ne,ct_symm R l i,ct_symm R l j]
  rw [apart _ ne,many,sum_add_distrib,apart (ct R i) ne,apart (ct R j) ne,
    e i,e j,ct_symm R j i,sum_add_distrib]
  omega

end Contact

/-!
Scalar consequences of the three-row inequality.
Here g = min (125 T) (108 k), so g / 150 is the unnormalized threshold
on the sum of two contacts. All inequalities are exact in the naturals.
-/

namespace Contact
open Finset Seis Cobertura
variable {k g a x y r s m h : ℕ}

structure Scale (k g a : ℕ) : Prop where
  lower : 375*k ≤ 4*g
  upper : g ≤ 108*k
  narrow : 120*a + 60*k ≤ g

/-- r and s are contacts with the row A. x is the mutual contact
of the two labelled rows and m counts the points of A inside the
six-row union but in neither of those two rows. -/
structure Bound (g a r s x m : ℕ) : Prop where
  union : a ≤ r+s+m
  left : r+m ≤ a
  right : s+m ≤ a
  cases :
    g + 75*(r+s+m) < 225*x + 75*a ∨
    g + 75*min r s + 150*m < 150*x + 150*a

private theorem numeric (scale : Scale k g a) (eq : r+s+m = a+h)
    (hi : h ≤ r) (hj : h ≤ s)
    (alt : g + 75*h < 225*max x (max s r) ∨
      g + 150*h + 75*min x (min s r) < 150*(x+s+r)) :
    Bound g a r s x m := by
  rcases scale with ⟨lower,upper,narrow⟩
  refine ⟨by omega,by omega,by omega,?_⟩
  rcases alt with big|small
  · left
    by_cases bx : max s r ≤ x
    · rw [max_eq_left bx] at big
      omega
    · rw [max_eq_right (by omega : x ≤ max s r)] at big
      omega
  · right
    rw [min_comm s r] at small
    by_cases bx : min r s ≤ x
    · rw [min_eq_right bx] at small
      omega
    · rw [min_eq_left (by omega : x ≤ min r s)] at small
      omega

theorem Bound.both (b : Bound g a r s x m) (le : r ≤ s) :
    g + 150*r < 225*x + 75*a ∨ g + 75*r < 150*x + 150*a := by
  rcases b.cases with first|second
  · left
    omega
  · right
    rw [min_eq_left le] at second
    omega

variable {α : Type*} [DecidableEq α] {T : ℕ} {H : Set (Finset α)}
variable {A : Finset α} {R : Lista α}

def Test (g : ℕ) (R : Lista α) (A : Finset α) : Prop :=
  ∀ i j, Bound g (A ∩ base R).card (tr R A i) (tr R A j) (ct R i j) (lost R A i j)

theorem from_triangle (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (limit : g ≤ 125*T)
    (sc : Scale k g (A ∩ base R).card) (ra : A ∈ H) (rows : ∀ i, R i ∈ H) :
    Test g R A := by
  intro i j
  have hi : A ∩ R i ∩ R j ⊆ A ∩ R i := inter_subset_left
  have hj : A ∩ R i ∩ R j ⊆ A ∩ R j := by
    intro x h
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
  exact numeric sc (contact_id R A i j) (card_le_card hi) (card_le_card hj)
    (triangle hp hr un rank limit ra (rows i) (rows j))

#print axioms from_triangle
end Contact

namespace Contact
open Finset Seis Cobertura Amplitud

variable {α : Type*} [DecidableEq α] {R : Lista α} {A X : Finset α}
variable {i j l : Idx} {k T g a r s x m d e : ℕ}

def excess (R : Lista α) (i : Idx) : ℕ :=
  ∑ z ∈ R i, ((occ R z).card - 3)

theorem local_row (un : ∀ l, (R l).card = k) (i : Idx) :
    (∑ j : Idx, ct R i j) ≤ 3*k + excess R i := by
  have h := sum_le_sum (s:=R i) (f:=fun z => (occ R z).card)
    (g:=fun z => 3 + ((occ R z).card - 3)) (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,un i,← visits_all] at h
  unfold ct excess
  rw [Nat.mul_comm k 3] at h
  exact h

namespace Cost
theorem neighbor (un : ∀ l, (R l).card = k)
    (budget : ∀ l, excess R l ≤ e) (i : Idx) :
    ∃ j, i ≠ j ∧ 5*ct R i j ≤ 2*k+e := by
  by_contra! h
  have b := local_row un i
  rw [← add_sum_erase _ (ct R i) (mem_univ i)] at b
  have self : ct R i i = k := by simp [ct,un]
  have z : ((univ : Finset Idx).erase i).card = 5 := by
    rw [card_erase_of_mem (mem_univ i)]
    decide
  have p := sum_le_sum (s:=univ.erase i) (f:=fun _ => 2*k+e+1)
    (g:=fun j => 5*ct R i j) (fun j hj => h j (mem_erase.mp hj).1.symm)
  rw [sum_const,Nat.nsmul_eq_mul,z,← mul_sum] at p
  have := budget i
  omega

end Cost
end Contact

namespace Contact
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {R : Lista α} {A X : Finset α}
variable {k T : ℕ} {H : Set (Finset α)}

def avoiding (H : Set (Finset α)) (X : Finset α) : Set (Finset α) :=
  {F | F ∈ H ∧ Disjoint F X}

theorem inherits (hr : Resiste H (T+1)) (X : Finset α) :
    Resiste (avoiding H X) (T+1-X.card) := by
  intro Y small
  have := card_union_le X Y
  obtain ⟨B,h,d⟩ := hr (X ∪ Y) (by omega)
  exact ⟨B,⟨h,(disjoint_union_right.mp d).1⟩,(disjoint_union_right.mp d).2⟩

def mass (R : Lista α) (L : Finset α) : ℕ :=
  ∑ z ∈ L, ((occ R z).card - 3)

end Contact


/-! Interpolation for all six-row lists using total excess, with no degree cap. -/
namespace Contact.AllRows
open Finset Seis Amplitud Cobertura
variable {α : Type*} [DecidableEq α] {R : Lista α} {A : Finset α}
variable {i j : Idx} {k : ℕ}

def load (R : Lista α) : ℕ := ∑ i : Idx, excess R i

def wt (R : Lista α) (x : α) : ℕ := (occ R x).card * ((occ R x).card - 3)

theorem load_eq (R : Lista α) : load R = ∑ x ∈ base R, wt R x := by
  calc
    _ = ∑ i : Idx, ∑ x ∈ base R, if x ∈ R i then (occ R x).card-3 else 0 := by
      apply sum_congr rfl
      intro i _
      unfold excess
      rw [← sum_filter]
      have h : (base R).filter (fun x => x ∈ R i) = R i := by
        ext x
        rw [mem_filter]
        exact ⟨And.right,fun a => ⟨in_union R i a,a⟩⟩
      rw [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      exact sum_const_nat (m:=(occ R x).card-3) (fun _ _ => rfl)

theorem mass_bound (R : Lista α) (V : Finset α) :
    4*mass R V ≤ load R := by
  have p := sum_le_sum (s:=V) (f:=fun x => 4*((occ R x).card-3)) (g:=wt R) (by
    intro x _
    unfold wt
    by_cases h : 4 ≤ (occ R x).card
    · exact Nat.mul_le_mul_right _ h
    · rw [show (occ R x).card-3 = 0 by omega]
      simp)
  have sub : ∑ x ∈ V, wt R x ≤ ∑ x ∈ base R, wt R x := by
    have e : (∑ x ∈ V, wt R x) = ∑ x ∈ V ∩ base R, wt R x := by
      refine (sum_subset inter_subset_left ?_).symm
      intro x hx hn
      have neg : x ∉ base R := fun h => hn (mem_inter.mpr ⟨hx,h⟩)
      have deg : (occ R x).card = 0 := by
        by_contra! h
        exact neg (en_base (by omega))
      simp [wt,deg]
    rw [e]
    exact sum_le_sum_of_subset inter_subset_right
  rw [← mul_sum] at p
  rw [load_eq]
  exact p.trans sub

theorem cap (R : Lista α) (i : Idx) : excess R i ≤ load R / 4 := by
  have p := mass_bound R (R i)
  change 4*excess R i ≤ load R at p
  omega

theorem degree_bound (R : Lista α) (V : Finset α) :
    (∑ l : Idx, (V ∩ R l).card) ≤ 3*V.card + load R / 4 := by
  rw [visits_all]
  have pay := sum_le_sum (s:=V) (f:=fun x => (occ R x).card)
    (g:=fun x => 3 + ((occ R x).card-3)) (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at pay
  have h := mass_bound R V
  unfold mass at h
  omega

theorem degree_local (R : Lista α) (V : Finset α) :
    (∑ l : Idx, (V ∩ R l).card) ≤ 3*V.card + mass R V := by
  rw [visits_all]
  have pay := sum_le_sum (s:=V) (f:=fun x => (occ R x).card)
    (g:=fun x => 3 + ((occ R x).card-3)) (fun _ _ => by omega)
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at pay
  unfold mass
  omega

/-- Missing the first distinguished position forces at least one of the
other four omissions, and at least two when the second position is hit,
up to the excess mass of points in A. -/
theorem lost_sum (A : Finset α) (ne : i ≠ j) :
    (A ∩ base R).card ≤ tr R A i + (∑ l ∈ other i j, lost R A i l) + mass R (A ∩ base R) ∧
    2*(A ∩ base R).card ≤ 2*tr R A i + lost R A i j + (∑ l ∈ other i j, lost R A i l) + mass R (A ∩ base R) := by
  let V := (A ∩ base R) \ R i
  have v := card_sdiff_add_card_inter (A ∩ base R) (R i)
  rw [tr_eq] at v
  change V.card + tr R A i = _ at v
  have inc := degree_local R V
  have sub : mass R V ≤ mass R (A ∩ base R) := sum_le_sum_of_subset sdiff_subset
  rw [apart _ ne] at inc
  have vi : V ∩ R i = ∅ := disjoint_iff_inter_eq_empty.mp sdiff_disjoint
  rw [vi,card_empty] at inc
  have eq (l : Idx) : lost R A i l + (V ∩ R l).card = V.card :=
    card_sdiff_add_card_inter V (R l)
  have e := eq j
  have many := sum_const_nat (s:=other i j)
    (f:=fun l => lost R A i l + (V ∩ R l).card) (m:=V.card) (fun l _ => eq l)
  rw [sum_add_distrib,other_card ne] at many
  omega

private theorem twice (R : Lista α) :
    (∑ i : Idx, ∑ j : Idx, ct R i j) =
    ∑ x ∈ base R, (occ R x).card * (occ R x).card := by
  calc
    _ = ∑ i : Idx, ∑ x ∈ base R, if x ∈ R i then (occ R x).card else 0 := by
      apply sum_congr rfl
      intro i _
      unfold ct
      rw [visits_all,← sum_filter]
      have h : (base R).filter (fun x => x ∈ R i) = R i := by
        ext x
        rw [mem_filter]
        exact ⟨And.right,fun a => ⟨in_union R i a,a⟩⟩
      rw [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter]
      exact sum_const_nat (m:=(occ R x).card) (fun _ _ => rfl)

private theorem local_charge (ne : i ≠ j)
    (x : α) (hx : x ∈ base R) (A : Finset α) :
    (occ R x).card * (occ R x).card + 2 * ind A x + 2*(if x ∈ A then (occ R x).card-3 else 0) ≤
      3*(occ R x).card + wt R x + 2*(if x ∈ A then countAt R (other i j) x else 0) := by
  obtain ⟨l,_,hl⟩ := mem_biUnion.mp hx
  have pos := card_pos.mpr (show (occ R x).Nonempty from ⟨l,mem_occ.mpr hl⟩)
  have bound : (occ R x).card ≤ 2 + countAt R (other i j) x := by
    rw [← all_deg]
    unfold countAt
    rw [apart _ ne]
    have s (p : Idx) : ind (R p) x ≤ 1 := by unfold ind; split <;> omega
    have := s i
    have := s j
    omega
  have dx : (occ R x).card ≤ 6 := (card_le_univ _).trans (show Fintype.card Idx ≤ 6 by decide)
  have key : (occ R x).card = 1 ∨ (occ R x).card = 2 ∨ (occ R x).card = 3 ∨ (occ R x).card = 4 ∨
      (occ R x).card = 5 ∨ (occ R x).card = 6 := by omega
  unfold ind wt
  by_cases a : x ∈ A
  · simp only [a,ite_true]
    rcases key with h|h|h|h|h|h <;> rw [h] at bound ⊢ <;> simp <;> omega
  · simp only [a,ite_false]
    rcases key with h|h|h|h|h|h <;> rw [h] <;> simp

theorem total_charge (un : ∀ l, (R l).card = k)
    (A : Finset α) (ne : i ≠ j) :
    (∑ i : Idx, ∑ j : Idx, ct R i j) + 2*(A ∩ base R).card + 2*mass R (A ∩ base R) ≤
      18*k + load R + 2*(∑ l ∈ other i j, tr R A l) := by
  have all := sum_le_sum (s:=base R) (fun x hx => local_charge ne x hx A)
  have left : (base R).filter (fun x => x ∈ A) = A ∩ base R := by
    ext; simp [and_comm]
  have w : (∑ x ∈ base R, ind A x) = (A ∩ base R).card := by
    unfold ind
    rw [← card_filter,left]
  have z : (∑ x ∈ A ∩ base R, countAt R (other i j) x) = ∑ l ∈ other i j, tr R A l := by
    rw [← visits]
    simp only [tr_eq,tr]
  have p : (∑ x ∈ base R, (occ R x).card) = 6*k := by
    rw [← visits_all]
    have six : (univ : Finset Idx).card = 6 := by decide
    have c := sum_const_nat (s:=(univ : Finset Idx)) (m:=k) (f:=fun l => (base R ∩ R l).card)
      (fun l _ => by rw [inter_eq_right.mpr (in_union R l),un])
    rw [six] at c
    exact c
  simp only [sum_add_distrib,← mul_sum,w,p,← twice,← load_eq] at all
  rw [← sum_filter,left,← sum_filter,left,z] at all
  unfold mass
  omega


variable {l : Idx} {g T a r s x m q : ℕ}
structure Scale (k g a q : ℕ) : Prop where
  lower : 375*k ≤ 4*g
  upper : g ≤ 108*k
  narrow : 120*a + 60*k + 30*q ≤ g
  few : 20*q ≤ k

def Low (k g a q r : ℕ) : Prop := 150*r + 2*g < 300*a + 120*k + 60*q
def High (k g a q r : ℕ) : Prop := 2*g < 150*r + 150*a + 120*k + 60*q

theorem edge_weak (b : Bound g a r s x m) (sc : Scale k g a q)
    (lr : Low k g a q r) : g < 150*x + 150*a := by
  unfold Low at lr
  rcases b with ⟨u,l,rr,alt⟩
  rcases sc with ⟨lower,upper,narrow,few⟩
  rcases alt with first|second
  · omega
  · omega

theorem edge_classify (b : Bound g a r s x m) (sc : Scale k g a q)
    (light : 5*x ≤ 2*k+q) :
    (Low k g a q r ∧ High k g a q s) ∨ (High k g a q r ∧ Low k g a q s) := by
  rcases b with ⟨u,l,rr,alt⟩
  rcases sc with ⟨lower,upper,narrow,few⟩
  unfold Low High
  rcases alt with first|second
  · omega
  · by_cases order : r ≤ s
    · rw [min_eq_left order] at second
      left
      omega
    · rw [min_eq_right (by omega : s ≤ r)] at second
      right
      omega

theorem Scale.exclusive (sc : Scale k g a q) (l : Low k g a q r) (h : High k g a q r) : False := by
  rcases sc with ⟨lower,upper,narrow,few⟩
  unfold Low at l
  unfold High at h
  omega

theorem edge_low (b : Bound g a r s x m) (sc : Scale k g a q)
    (lr : Low k g a q r) (ls : Low k g a q s) : g < 225*x := by
  rcases b with ⟨u,l,rr,alt⟩
  rcases sc with ⟨lower,upper,narrow,few⟩
  unfold Low at lr ls
  rcases alt with first|second
  · omega
  · by_cases order : r ≤ s
    · rw [min_eq_left order] at second
      omega
    · rw [min_eq_right (by omega : s ≤ r)] at second
      omega

theorem edge_cross (b : Bound g a r s x m) (sc : Scale k g a q)
    (hr : High k g a q r) (ls : Low k g a q s) :
    g + 75*s + 50*m < 150*x + 150*a := by
  rcases b with ⟨u,l,rr,alt⟩
  rcases sc with ⟨lower,upper,narrow,few⟩
  unfold High at hr
  unfold Low at ls
  rcases alt with first|second
  · omega
  · rw [min_eq_right (by omega : s ≤ r)] at second
    omega

theorem edge_high (b : Bound g a r s x m) (sc : Scale k g a q)
    (hr : High k g a q r) : g < 150*x + 75*(a+r) := by
  rcases b with ⟨u,l,rr,alt⟩
  rcases sc with ⟨lower,upper,narrow,few⟩
  unfold High at hr
  rcases alt with first|second
  · omega
  · by_cases order : r ≤ s
    · rw [min_eq_left order] at second
      omega
    · rw [min_eq_right (by omega : s ≤ r)] at second
      omega



private theorem parts (un : ∀ l, (R l).card = k)
    (ne : i ≠ j) :
    ct R i j + (∑ l ∈ other i j, ct R i l) ≤ 2*k + (load R / 4) := by
  have z := degree_bound R (R i)
  rw [un i] at z
  change (∑ l, ct R i l) ≤ 3*k + (load R / 4) at z
  rw [apart _ ne] at z
  have e : ct R i i = k := by simp [ct,un]
  omega

private theorem low_group (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (hi : Low k g (A ∩ base R).card (load R / 4) (tr R A i)) (I : Finset Idx)
    (lows : ∀ l ∈ I, Low k g (A ∩ base R).card (load R / 4) (tr R A l)) :
    I.card * g ≤ 225*(∑ l ∈ I, ct R i l) := by
  have z := sum_le_sum (s:=I) (f:=fun _ => g) (g:=fun l => 225*ct R i l)
    (fun l hl => (edge_low (test i l) sc hi (lows l hl)).le)
  rwa [sum_const,Nat.nsmul_eq_mul,← mul_sum] at z

private theorem high_cost (sc : Scale k g a q) (b : Bound g a r s x m) (le : r ≤ s) :
    600*k + 300*q + 450*(a+r) < 600*x + 6*g := by
  have sm : r ≤ a := by have := b.left; omega
  rcases sc with ⟨lower,upper,narrow,few⟩
  rcases b.both le with h|h <;> omega

private theorem many (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (un : ∀ l, (R l).card = k)
    (ne : i ≠ j) (hl : l ∈ other i j)
    (hi : High k g (A ∩ base R).card (load R / 4) (tr R A i))
    (ij : tr R A i ≤ tr R A j) (il : tr R A i ≤ tr R A l) : False := by
  let V := (other i j).erase l
  have size : V.card = 3 := by
    rw [show V = _ from rfl,card_erase_of_mem hl,other_card ne]
  have z := sum_le_sum (s:=V) (f:=fun _ => g)
    (g:=fun p => 150*ct R i p + 75*((A ∩ base R).card+tr R A i))
    (fun p _ => (edge_high (test i p) sc hi).le)
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul,size] at z
  have bound := parts un ne
  rw [← add_sum_erase _ (ct R i) hl] at bound
  change ct R i j + (ct R i l + ∑ p ∈ V, ct R i p) ≤ 2*k + (load R / 4) at bound
  have big₁ := high_cost sc (test i j) ij
  have big₂ := high_cost sc (test i l) il
  omega

private theorem internal (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (un : ∀ l, (R l).card = k) (ne : i ≠ j)
    (lows : ∀ l ∈ other i j, Low k g (A ∩ base R).card (load R / 4) (tr R A l)) :
    900*k + 12*g ≤ 225*(∑ l ∈ other i j, ∑ m ∈ other i j, ct R l m) := by
  have each (l : Idx) (hl : l ∈ other i j) :
      225*k+3*g ≤ 225*(∑ m ∈ other i j, ct R l m) := by
    have group := low_group sc test (lows l hl) ((other i j).erase l)
      (fun p hp => lows p (mem_of_mem_erase hp))
    rw [card_erase_of_mem hl,other_card ne] at group
    rw [← add_sum_erase _ (ct R l) hl]
    have e : ct R l l = k := by simp [ct,un]
    omega
  have z := sum_le_sum (s:=other i j) each
  rw [sum_const,Nat.nsmul_eq_mul,other_card ne,← mul_sum] at z
  omega

private theorem crossing (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (hi : High k g (A ∩ base R).card (load R / 4) (tr R A i)) (I : Finset Idx)
    (size : I.card = 4) (lows : ∀ l ∈ I, Low k g (A ∩ base R).card (load R / 4) (tr R A l)) :
    4*g + 75*(∑ l ∈ I, tr R A l) + 50*(∑ l ∈ I, lost R A i l) ≤
    150*(∑ l ∈ I, ct R i l) + 600*(A ∩ base R).card := by
  have z := sum_le_sum (s:=I) (fun l hl => (edge_cross (test i l) sc hi (lows l hl)).le)
  simp only [sum_add_distrib,← mul_sum,sum_const,Nat.nsmul_eq_mul,size] at z
  omega

private theorem small_pay (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (un : ∀ l, (R l).card = k)
    (ne : i ≠ j) (low : Low k g (A ∩ base R).card (load R / 4) (tr R A i))
    (hi : High k g (A ∩ base R).card (load R / 4) (tr R A j))
    (lows : ∀ l ∈ other i j, Low k g (A ∩ base R).card (load R / 4) (tr R A l)) :
    11*g + 225*tr R A i ≤ 900*k + 450*(load R / 4) + 450*(A ∩ base R).card := by
  have group := low_group sc test low (other i j) lows
  rw [other_card ne] at group
  have edge := edge_cross (test j i) sc hi low
  rw [ct_symm R j i] at edge
  have bound := parts un ne
  omega

private theorem one (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (fewD : 5*load R ≤ k) (tightD : 240*(A ∩ base R).card + 120*k + 15*load R ≤ 2*g)
    (un : ∀ l, (R l).card = k)
    (ne : i ≠ j) (low : Low k g (A ∩ base R).card (load R / 4) (tr R A i))
    (hi : High k g (A ∩ base R).card (load R / 4) (tr R A j))
    (lows : ∀ l ∈ other i j, Low k g (A ∩ base R).card (load R / 4) (tr R A l)) : False := by
  have per (l : Idx) (hl : l ∈ other i j) :
      11*g + 225*tr R A l ≤ 900*k + 450*(load R / 4) + 450*(A ∩ base R).card := by
    apply small_pay sc test un (mem_other.mp hl).2 (lows l hl) hi
    intro m hm
    by_cases h : m = i
    · rwa [h]
    · exact lows m (mem_other.mpr ⟨h,(mem_other.mp hm).2⟩)
  have pay := sum_le_sum (s:=other i j) per
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,sum_const,Nat.nsmul_eq_mul,
    other_card ne,← mul_sum] at pay
  have bound := total_charge un A ne
  rw [separate un ne,sum_add_distrib] at bound
  have inside := internal sc test un ne lows
  have x := low_group sc test low _ lows
  rw [other_card ne] at x
  have y := crossing sc test hi _ (other_card ne) lows
  have z := edge_weak (test i j) sc low
  have margin : 35*g < 2700*k + 225*load R + 1800*(A ∩ base R).card +
      225*(∑ l ∈ other i j, tr R A l) := by
    clear pay per fewD tightD
    omega
  have cmp : 79*g < 6300*k + 675*load R + 3600*(A ∩ base R).card := by
    clear bound inside x y z per fewD tightD
    omega
  have lower := sc.lower
  clear margin bound inside x y z per pay
  omega

private theorem two_arithmetic {r s x n ni nj S B C D v : ℕ} (sc : Scale k g a q)
    (fewD : 5*D ≤ k) (tightD : 240*a + 120*k + 15*D ≤ 2*g)
    (ij : r ≤ s) (b : Bound g a r s x n)
    (bound : 2*k + 2*x + 2*B + C + 2*a + 2*v ≤ 18*k + D + 2*S)
    (internalC : 900*k + 12*g ≤ 225*C)
    (crossB : 8*g + 150*S + 50*ni + 50*nj ≤ 150*B + 1200*a)
    (miss : a ≤ r+ni+v ∧ 2*a ≤ 2*r+n+ni+v)
    (miss' : a ≤ s+nj+v) : False := by
  rcases sc with ⟨lower,upper,narrow,few⟩
  have margin : 150*x + 50*ni + 50*nj + 12*g + 150*v ≤ 900*k + 1050*a + 75*D := by omega
  rcases b with ⟨u,l,rr,alt⟩
  rcases alt with first|second
  · omega
  · rw [min_eq_left ij] at second
    omega

private theorem two (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (fewD : 5*load R ≤ k) (tightD : 240*(A ∩ base R).card + 120*k + 15*load R ≤ 2*g)
    (un : ∀ l, (R l).card = k)
    (ne : i ≠ j)
    (hi : High k g (A ∩ base R).card (load R / 4) (tr R A i))
    (hj : High k g (A ∩ base R).card (load R / 4) (tr R A j))
    (ij : tr R A i ≤ tr R A j)
    (lows : ∀ l ∈ other i j, Low k g (A ∩ base R).card (load R / 4) (tr R A l)) : False := by
  have bound := total_charge un A ne
  rw [separate un ne] at bound
  have inside := internal sc test un ne lows
  have x := crossing sc test hi _ (other_card ne) lows
  have y := crossing sc test hj _ (other_card ne) lows
  apply two_arithmetic (ni:=∑ l ∈ other i j, lost R A i l)
    (nj:=∑ l ∈ other i j, lost R A j l) sc fewD tightD ij (test i j) bound inside _ (lost_sum (R:=R) A ne) _
  · rw [sum_add_distrib]
    omega
  · have om := (lost_sum (R:=R) A ne.symm).1
    have eq : other j i = other i j := by
      ext z
      simp only [mem_other,and_comm]
    rwa [eq] at om

theorem excluded (sc : Scale k g (A ∩ base R).card (load R / 4)) (test : Test g R A)
    (fewD : 5*load R ≤ k) (tightD : 240*(A ∩ base R).card + 120*k + 15*load R ≤ 2*g)
    (un : ∀ l, (R l).card = k) : False := by
  classical
  let I := univ.filter (fun i => High k g (A ∩ base R).card (load R / 4) (tr R A i))
  have mem (i : Idx) : i ∈ I ↔ High k g (A ∩ base R).card (load R / 4) (tr R A i) := by simp [I]
  have some : I.Nonempty := by
    obtain ⟨j,_,small⟩ := Cost.neighbor un (cap R) 0
    rcases edge_classify (test 0 j) sc small with h|h
    · exact ⟨j,(mem j).mpr h.2⟩
    · exact ⟨0,(mem 0).mpr h.1⟩
  have outside (l : Idx) (hl : l ∉ I) : Low k g (A ∩ base R).card (load R / 4) (tr R A l) := by
    obtain ⟨j,_,small⟩ := Cost.neighbor un (cap R) l
    rcases edge_classify (test l j) sc small with h|h
    · exact h.1
    · exact (hl ((mem l).mpr h.1)).elim
  obtain ⟨i,im,best⟩ := exists_min_image I (tr R A) some
  have hi := (mem i).mp im
  by_cases second : ∃ j ∈ I, i ≠ j
  · obtain ⟨j,jm,ne⟩ := second
    by_cases third : ∃ l ∈ other i j, l ∈ I
    · obtain ⟨l,hl,lm⟩ := third
      exact many sc test un ne hl hi (best j jm) (best l lm)
    · apply two sc test fewD tightD un ne hi ((mem j).mp jm) (best j jm)
      intro l hl
      exact outside l (fun lm => third ⟨l,hl,lm⟩)
  · obtain ⟨j,ne,_⟩ := Cost.neighbor un (cap R) i
    have low := outside j (fun jm => second ⟨j,jm,ne⟩)
    apply one sc test fewD tightD un ne.symm low hi
    intro l hl
    exact outside l (fun lm => second ⟨l,lm,(mem_other.mp hl).2.symm⟩)


theorem interpolation {H : Set (Finset α)}
    (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : ∀ i, R i ∈ H) (few : 5*load R ≤ k)
    (ra : A ∈ H) :
    2*min (125*T) (108*k) < 240*(A ∩ base R).card + 120*k + 15*load R := by
  by_contra! n
  have sc : Scale k (min (125*T) (108*k)) (A ∩ base R).card (load R / 4) :=
    ⟨by omega,by omega,by omega,by omega⟩
  have std : Contact.Scale k (min (125*T) (108*k)) (A ∩ base R).card :=
    ⟨by omega,by omega,by omega⟩
  exact excluded sc (from_triangle hp hr un rank (min_le_left _ _) std ra rows)
    few n (fun l => un _ (rows l))

#print axioms load_eq
#print axioms mass_bound
#print axioms interpolation

variable {H : Set (Finset α)} {X : Finset α}

theorem load_quad (deg : ∀ x, (occ R x).card ≤ 4) : load R = 4*(quad R).card := by
  rw [load_eq,quad,card_filter,mul_sum]
  apply sum_congr rfl
  intro x _
  have := deg x
  unfold wt
  by_cases e : (occ R x).card = 4
  · simp [e]
  · simp [e,show (occ R x).card-3 = 0 by omega]

theorem few_quad (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ok : Corta H R) (few : 20*(quad R).card ≤ k)
    (ra : A ∈ H) :
    min (125*T) (108*k) < 120*(A ∩ base R).card + 60*k + 30*(quad R).card := by
  have eq := load_quad ok.2
  have h := interpolation hp hr un rank ok.1 (by omega) ra
  omega

theorem veto (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A)
    (rows : ∀ i, R i ∈ avoiding H X) : k < 5*load R ∨ 32*X.card < 23*k+2*load R := by
  by_cases h : 5*load R ≤ k
  · right
    have dis : Disjoint (base R) X := by
      apply disjoint_left.mpr
      intro y yu yx
      obtain ⟨i,_,yi⟩ := mem_biUnion.mp yu
      exact disjoint_left.mp (rows i).2 yi yx
    have p := recorte xa dis
    have := un A ra
    have c := interpolation (R:=R) hp hr un rank (fun i => (rows i).1) h ra
    omega
  · exact Or.inl (by omega)

theorem load_le (R : Lista α) : ∃ i, load R ≤ 6*excess R i := by
  obtain ⟨i,_,best⟩ := exists_max_image (univ : Finset Idx) (excess R) (by exact ⟨0,mem_univ _⟩)
  have pay := sum_le_sum (s:=univ) (f:=excess R) (g:=fun _ => excess R i) best
  rw [sum_const,Nat.nsmul_eq_mul,seis] at pay
  exact ⟨i,pay⟩

theorem shortfall {d : ℕ} (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : ∀ i, R i ∈ H) (ra : A ∈ H)
    (cut : 4*(A ∩ base R).card ≤ k+d) :
    ∃ i, k < 30*excess R i ∨ k < 12*excess R i + 8*d := by
  obtain ⟨i,le⟩ := load_le R
  refine ⟨i,?_⟩
  by_cases h : 5*load R ≤ k
  · have := interpolation hp hr un rank rows h ra
    omega
  · omega

theorem balanced (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A) (cost : 8*k ≤ 11*X.card)
    (rows : ∀ i, R i ∈ avoiding H X) :
    3*k < 22*load R ∧ ∃ i, k < 44*excess R i := by
  have h := veto hp hr un rank ra xa rows
  obtain ⟨i,le⟩ := load_le R
  exact ⟨by omega,i,by omega⟩

theorem restriction (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) :
    ∃ X ⊆ A, X.card = (8*k+10)/11 ∧ Resiste (avoiding H X) (T+1-X.card) ∧
      k < 44*(T+1-X.card) ∧
      ∀ R : Lista α, (∀ i, R i ∈ avoiding H X) →
        3*k < 22*load R ∧ ∃ i, k < 44*excess R i := by
  have := un A ra
  obtain ⟨X,hx,cx⟩ := exists_subset_card_eq (s:=A) (n:=(8*k+10)/11) (by omega)
  refine ⟨X,hx,cx,inherits hr X,by omega,?_⟩
  intro R rows
  exact balanced hp hr un rank ra hx (by omega) rows

theorem higher_load (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A) (cost : 117*k ≤ 160*X.card)
    (rows : ∀ i, R i ∈ avoiding H X) :
    k < 5*load R ∧ ∃ i, k < 30*excess R i := by
  have := veto hp hr un rank ra xa rows
  obtain ⟨i,le⟩ := load_le R
  exact ⟨by omega,i,by omega⟩

def exterior (R : Lista α) (L : Finset α) := ∑ x ∈ base R \ L, wt R x
def reached (R : Lista α) (L : Finset α) := L.filter (fun x => 4 ≤ (occ R x).card)

theorem split (R : Lista α) (L : Finset α) :
    load R ≤ 18*(reached R L).card + exterior R L := by
  have sub : ∑ x ∈ base R, wt R x ≤ ∑ x ∈ L ∪ (base R \ L), wt R x := by
    apply sum_le_sum_of_subset
    intro x hx
    by_cases h : x ∈ L
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  rw [sum_union (Disjoint.symm sdiff_disjoint)] at sub
  have bound : ∑ x ∈ L, wt R x ≤ 18*(reached R L).card := by
    have e : (∑ x ∈ L, wt R x) = ∑ x ∈ reached R L, wt R x := by
      refine (sum_subset (filter_subset _ _) ?_).symm
      intro x hx hn
      have small : (occ R x).card < 4 :=
        Nat.lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hx,h⟩))
      simp [wt,show (occ R x).card-3 = 0 by omega]
    rw [e]
    have z := sum_le_card_nsmul (reached R L) (wt R) 18 (by
      intro x _
      have dx : (occ R x).card ≤ 6 := (card_le_univ _).trans (show Fintype.card Idx ≤ 6 by decide)
      exact Nat.mul_le_mul dx (show (occ R x).card-3 ≤ 3 by omega))
    rw [Nat.nsmul_eq_mul,Nat.mul_comm] at z
    exact z
  rw [load_eq]
  exact sub.trans (Nat.add_le_add_right bound _)

theorem batches {ι : Type*} (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A) (cost : 117*k ≤ 160*X.card)
    (L : Finset α) (B : ι → Lista α) (I : Finset ι) (nz : I.Nonempty)
    (rows : ∀ b ∈ I, ∀ i, B b i ∈ avoiding H X) :
    I.card*k < 5*(18*(∑ b ∈ I, (reached (B b) L).card) +
      (∑ b ∈ I, exterior (B b) L)) := by
  have per (b : ι) (hb : b ∈ I) :
      k < 5*(18*(reached (B b) L).card + exterior (B b) L) := by
    have h := (higher_load hp hr un rank ra xa cost (rows b hb)).1
    exact h.trans_le (Nat.mul_le_mul_left 5 (split (B b) L))
  have p := sum_lt_sum_of_nonempty nz per
  rwa [sum_const,Nat.nsmul_eq_mul,← mul_sum,sum_add_distrib,← mul_sum] at p

theorem live (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A) (cost : 117*k ≤ 160*X.card)
    (rows : ∀ i, R i ∈ avoiding H X) (P : Lista α)
    (budget : 10*exterior R (vivos H P) ≤ k) :
    k < 180*(reached R (vivos H P)).card := by
  have := (higher_load hp hr un rank ra xa cost rows).1
  have := split R (vivos H P)
  omega

#print axioms load_quad
#print axioms few_quad
#print axioms veto
#print axioms shortfall
#print axioms balanced
#print axioms higher_load
#print axioms restriction
#print axioms split
#print axioms batches
#print axioms live
end Contact.AllRows
