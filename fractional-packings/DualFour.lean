import DualLarge

/-! Both linear four-row bounds are consequences of the product and column
lemmas with P7 and resistance. Neither four-row bound is an input. -/
namespace FractionalDual.Query
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {A B C D : Finset α}
variable {H : Set (Finset α)} {m : ℕ}

/-- The earlier four-row estimate of F. Moreno Ruiz, with a shared proof
of the two small-cross and low-sum cases. -/
theorem original (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m)
    (size : ∀ F ∈ H, F.card ≤ 4*m) (col : ColumnInput H m) (prod : ProductInput H m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sx : 5*m ≤ 3*(A ∩ C).card) (xy : (A ∩ C).card ≤ (B ∩ D).card) :
    481*m < 160*(A ∩ C).card+80*(B ∩ D).card+60*charge A C B D := by
  by_contra! risk
  have budget : 248*(A ∩ C).card+124*(B ∩ D).card+93*charge A C B D ≤ 750*m := by omega
  by_cases hi : 4*m < (A ∩ C).card+(B ∩ D).card
  · rcases le_or_gt (20*charge A C B D) m with small | wide
    · exact narrow hp hr hm size col prod ha hc hb hd sx xy budget
        (fun h => ⟨xy,h,Or.inl ⟨small,risk⟩⟩)
    have cols := columns hm size col ha hc hb hd sx xy budget
    have pay := shift_total A C B D
    rcases le_total (shift A C B D) (shift A C D B) with l | l
    · exact large hp hr size ha hc hb hd cols.1 hi wide risk (by omega)
    have sw : charge A C D B = charge A C B D := by unfold charge; omega
    exact large hp hr size ha hc hd hb cols.2 (by rw [inter_comm D B]; exact hi)
      (by rw [sw]; exact wide) (by rw [inter_comm D B,sw]; exact risk) (by omega)
  exact narrow hp hr hm size col prod ha hc hb hd sx xy budget (fun h => (hi h).elim)

/-- The new slope comes from the smaller charges in each of the three
covering queries. The earlier bound has now been derived internally. -/
theorem improved (hp : P7 H) (hr : Resiste H (3*m+1)) (hm : 0 < m)
    (size : ∀ F ∈ H, F.card ≤ 4*m) (col : ColumnInput H m) (prod : ProductInput H m)
    (ha : A ∈ H) (hc : C ∈ H) (hb : B ∈ H) (hd : D ∈ H)
    (sx : 5*m ≤ 3*(A ∩ C).card) (xy : (A ∩ C).card ≤ (B ∩ D).card) :
    250*m < 72*(A ∩ C).card+52*(B ∩ D).card+31*charge A C B D := by
  have old := original hp hr hm size col prod ha hc hb hd sx xy
  by_contra! risk
  exact narrow hp hr hm size col prod ha hc hb hd sx xy (by omega)
    (fun h => ⟨xy,h,Or.inr ⟨old,risk⟩⟩)

#print axioms original
#print axioms improved
end FractionalDual.Query
