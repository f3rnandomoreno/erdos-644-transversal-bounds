import ProjectionDensity

/-!
Select the b points containing the r omitted points of many witnesses.
No probability space or common denominator over permutations is needed.
-/
open Finset
namespace ExteriorReview.Density
variable {α : Type*} [DecidableEq α] {l r b p q : ℕ}
variable {S U T : Finset α} {H : Set (Finset α)}

def succeeds (H : Set (Finset α)) (U T : Finset α) :=
  T ⊆ U ∧ ∃ X ∈ H, X ⊆ U ∧ U \ X ⊆ T

theorem many (h : ∀ X ∈ H, X ⊆ S ∧ X.card = l)
    (hu : U ∈ S.powersetCard (l+r)) (hb : r ≤ b)
    (pick : ∃ X ∈ H, X ⊆ U) :
    l.choose (b-r) ≤ (links (S.powersetCard b) (flip (succeeds H)) U).card := by
  obtain ⟨X,hx,xu⟩ := pick
  obtain ⟨us,ku⟩ := mem_powersetCard.mp hu
  have kx := (h X hx).2
  have rem : (U \ X).card = r := by rw [card_sdiff_of_subset xu,ku,kx]; omega
  let f := fun A => (U \ X) ∪ A
  have prop : ∀ A ∈ X.powersetCard (b-r), f A ∈ links (S.powersetCard b) (flip (succeeds H)) U := by
    intro A ha
    obtain ⟨ax,ka⟩ := mem_powersetCard.mp ha
    have sub : f A ⊆ U := union_subset sdiff_subset (ax.trans xu)
    have dis : Disjoint (U \ X) A := disjoint_left.mpr (fun _ hz az => (mem_sdiff.mp hz).2 (ax az))
    have sz : (f A).card = b := by unfold f; rw [card_union_of_disjoint dis,rem,ka]; omega
    exact link.mpr ⟨mem_powersetCard.mpr ⟨sub.trans us,sz⟩,sub,X,hx,xu,subset_union_left⟩
  have recover (A : Finset α) (ha : A ∈ X.powersetCard (b-r)) : (f A) ∩ X = A := by
    have ax := (mem_powersetCard.mp ha).1
    ext x
    have := @ax x
    simp only [f,mem_union,mem_inter,mem_sdiff]
    grind
  have inj : Set.InjOn f (↑(X.powersetCard (b-r)) : Set (Finset α)) := by
    intro A ha B hb eq
    rw [← recover A ha, ← recover B hb, eq]
  have z := card_le_card_of_injOn f prop inj
  rw [card_powersetCard,kx] at z
  exact z

theorem first (h : ∀ X ∈ H, X ⊆ S ∧ X.card = l)
    (pick : ∀ U ∈ S.powersetCard (l+r), ∃ X ∈ H, X ⊆ U)
    (size : l+r ≤ S.card) (hb : r ≤ b) (fit : b ≤ l+r)
    (ratio : (l+r).choose r * p < q * b.choose r) :
    ∃ T ∈ S.powersetCard b,
      p * (links (S.powersetCard (l+r)) (fun U T => T ⊆ U) T).card <
      q * (links (S.powersetCard (l+r)) (succeeds H) T).card := by
  have mass : p * (l+r).choose b < q * l.choose (b-r) := by
    have z := Nat.mul_lt_mul_of_pos_right ratio (Nat.choose_pos fit)
    have eq := Nat.choose_mul (n:=l+r) hb
    rw [Nat.add_sub_cancel] at eq
    apply Nat.lt_of_mul_lt_mul_left
    calc
      (l+r).choose r * (p * (l+r).choose b) = ((l+r).choose r * p)*(l+r).choose b := by ac_rfl
      _ < (q*b.choose r)*(l+r).choose b := z
      _ = q*((l+r).choose b * b.choose r) := by ac_rfl
      _ = (l+r).choose r * (q*l.choose (b-r)) := by rw [eq]; ac_rfl
  apply select
  rw [mul_sum, mul_sum]
  have non : (S.powersetCard (l+r)).Nonempty :=
    card_pos.mp (by rw [card_powersetCard]; exact Nat.choose_pos size)
  refine sum_lt_sum_of_nonempty non ?_
  intro U hu
  have left : links (S.powersetCard b) (flip (fun U T => T ⊆ U)) U = U.powersetCard b :=
    contained U (mem_powersetCard.mp hu).1
  rw [left,card_powersetCard,(mem_powersetCard.mp hu).2]
  exact mass.trans_le (Nat.mul_le_mul_left q (many h hu hb (pick U hu)))

#print axioms many
#print axioms first
end ExteriorReview.Density
