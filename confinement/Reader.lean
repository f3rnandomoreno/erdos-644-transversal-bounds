import Extension
import Slope

/-! Reader-side versions of the two conclusions, with explicit quantifiers. -/
namespace Reader
open Finset
variable {α : Type*} [DecidableEq α]

def Seven (H : Set (Finset α)) : Prop :=
  ∀ S : Finset (Finset α), (∀ E ∈ S, E ∈ H) → S.card ≤ 7 →
    ∃ x y : α, ∀ E ∈ S, x ∈ E ∨ y ∈ E

def Avoids (H : Set (Finset α)) (T : ℕ) : Prop :=
  ∀ W : Finset α, W.card ≤ T → ∃ E ∈ H, ∀ x ∈ E, x ∉ W

def Four (R : Fin 6 → Finset α) : Finset α :=
  (univ.biUnion R).filter fun z => (univ.filter fun i => z ∈ R i).card = 4

def Admissible (H : Set (Finset α)) (R : Fin 6 → Finset α) : Prop :=
  (∀ i, R i ∈ H) ∧ ∀ z, (univ.filter fun i => z ∈ R i).card ≤ 4

theorem every_row (H : Set (Finset α)) (k T : ℕ)
    (uniform : ∀ E ∈ H, E.card = k) (p : Seven H) (r : Avoids H T)
    (margin : 3*k+2 ≤ 4*T) (upper : 59*T+20 ≤ 51*k)
    (A : Finset α) (a : A ∈ H) :
    ∃ B ∈ H, ∃ C ∈ H, ∃ D ∈ H, A ∩ B ∩ C = ∅ ∧
      83*T+8 < 27*(A ∪ B ∪ C ∪ D).card + 15*k := by
  have res : Cobertura.Resiste H (T+1) := by
    intro W size
    obtain ⟨E,e,d⟩ := r W (by omega)
    exact ⟨E,e,disjoint_left.mpr d⟩
  obtain ⟨B,b,C,c,D,d,z,wide⟩ :=
    Extension.four (H := H) p res uniform margin (by omega) a
  exact ⟨B,b,C,c,D,d,z,by omega⟩

theorem six_rows (H : Set (Finset α)) (k T q : ℕ)
    (uniform : ∀ E ∈ H, E.card = k) (p : Seven H) (r : Avoids H T)
    (margin : 3*k+2 ≤ 4*T) (upper : 73*T+16 ≤ 58*k)
    (pos : 0 < q)
    (lower : ∀ R, Admissible H R → q ≤ (Four R).card) :
    67*T+13*q+4 < 60*k := by
  have res : Cobertura.Resiste H (T+1) := by
    intro W size
    obtain ⟨E,e,d⟩ := r W (by omega)
    exact ⟨E,e,disjoint_left.mpr d⟩
  obtain ⟨R,mn⟩ := Seis.existe res uniform (by omega)
  have le : q ≤ (Seis.quad R).card := lower R mn.1
  have final := Slope.improved (H := H) p res uniform margin upper mn (by omega)
  omega

#print axioms every_row
#print axioms six_rows

end Reader
