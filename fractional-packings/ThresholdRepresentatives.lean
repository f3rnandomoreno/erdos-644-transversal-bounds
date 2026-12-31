import ThresholdBollobas
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/- The classical binomial bound for representative families. The initial
finite family may come from the elementary search tree in DualRepresentative.
Fernando Moreno Ruiz, R9. OpenAI Codex. -/

open Finset
namespace FractionalDual.Representative.Bollobas
variable {α β : Type*} [DecidableEq α] {U A B : Finset α} {s k : ℕ}

variable {H : Set (Finset α)}

theorem compressed (rank : ∀ A ∈ H, A.card ≤ k) (s : ℕ) :
    ∃ R : Finset (Finset α), keeps H R s ∧ R.card ≤ (k + s).choose s := by
  classical
  obtain ⟨F,full,_⟩ := finite rank s
  let choices := F.powerset.filter (fun R => keeps H R s)
  have f : F ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),full⟩
  obtain ⟨R,r,least⟩ := exists_min_image choices card ⟨F,f⟩
  obtain ⟨sub,rep⟩ := mem_filter.mp r
  have witness (A : Finset α) (a : A ∈ R) :
      ∃ X : Finset α, X.card ≤ s ∧ Disjoint A X ∧
        ∀ B ∈ R, B ≠ A → ¬ Disjoint B X := by
    have no : ¬ keeps H (R.erase A) s := by
      intro h
      have u := least _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),h⟩)
      exact (card_lt_card (erase_ssubset a)).not_ge u
    by_contra fail
    apply no
    refine ⟨fun B b => rep.1 B (mem_erase.mp b).2,?_⟩
    intro X cap ok
    obtain ⟨C,c,d⟩ := rep.2 X cap ok
    by_contra none
    have eq : C = A := by
      by_contra ne
      exact none ⟨C,mem_erase.mpr ⟨ne,c⟩,d⟩
    apply fail
    refine ⟨X,cap,eq ▸ d,?_⟩
    exact fun B b ne dis => none ⟨B,mem_erase.mpr ⟨ne,b⟩,dis⟩
  have pick (A : Finset α) : ∃ X : Finset α, A ∈ R → X.card ≤ s ∧ Disjoint A X ∧
      ∀ B ∈ R, B ≠ A → ¬ Disjoint B X := by
    by_cases h : A ∈ R
    · obtain ⟨X,x⟩ := witness A h
      exact ⟨X,fun _ => x⟩
    · exact ⟨∅,fun a => (h a).elim⟩
  choose X hx using pick
  refine ⟨R,rep,bound R id X (fun A a => rank A (rep.1 A a))
    (fun A a => (hx A a).1) (fun A a => (hx A a).2.1) ?_⟩
  exact fun A a B b ne => (hx B b).2.2 A a ne

#print axioms compressed
end FractionalDual.Representative.Bollobas
