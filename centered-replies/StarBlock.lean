import Pressure

/-!
The anchored bound for arbitrary families of finite rows, with
no ambient finiteness hypothesis or bound on unused vertices.
The six-query argument follows the earlier manuscript on anchored
almost-cores directed by Fernando Moreno Ruiz.
-/
namespace StarBlock
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A Y : Finset α} {k T c d : ℕ}

set_option maxHeartbeats 1500000 in
theorem blocked {A0 A1 A2 A3 T1 T2 T3 E01 E02 E13 E03 E12 E23 : Finset α}
    (hp : P7 H) (ha : A ∈ H) (h01 : E01∈H) (h02 : E02∈H) (h13 : E13∈H)
    (h03 : E03∈H) (h12 : E12∈H) (h23 : E23∈H)
    (ac : A ⊆ A0 ∪ A1 ∪ A2 ∪ A3) (yc : Y \ A ⊆ T1 ∪ T2 ∪ T3)
    (d01 : Disjoint E01 (A0 ∪ A1 ∪ T1)) (d02 : Disjoint E02 (A0 ∪ A2 ∪ T2))
    (d13 : Disjoint E13 (A1 ∪ A3 ∪ T2)) (d03 : Disjoint E03 (A0 ∪ A3 ∪ T3))
    (d12 : Disjoint E12 (A1 ∪ A2 ∪ T3)) (d23 : Disjoint E23 (A2 ∪ A3 ∪ T1))
    (star0 : Disjoint E03 ((E01 \ Y) ∩ (E02 \ Y)))
    (star1 : Disjoint E12 ((E01 \ Y) ∩ (E13 \ Y)))
    (last : Disjoint E23 (((E02 \ Y) ∩ E12) ∪ ((E13 \ Y) ∩ E03))) : False := by
  let L := [A,E01,E02,E13,E03,E12,E23]
  have sub : (L.toFinset : Set (Finset α)) ⊆ H := by
    intro E hE
    simp only [L,mem_coe,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hE
    rcases hE with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨x,y,hits⟩ := hp L.toFinset sub ((List.toFinset_card_le _).trans (by simp [L]))
  have orient : ∃ x y, x ∈ A ∧ ∀ E ∈ L.toFinset, x ∈ E ∨ y ∈ E := by
    rcases hits A (by simp [L]) with hx|hy
    · exact ⟨x,y,hx,hits⟩
    exact ⟨y,x,hy,fun E e => (hits E e).symm⟩
  obtain ⟨u,v,ua,covers⟩ := orient
  have b01 := covers E01 (by simp [L])
  have b02 := covers E02 (by simp [L])
  have b13 := covers E13 (by simp [L])
  have b03 := covers E03 (by simp [L])
  have b12 := covers E12 (by simp [L])
  have b23 := covers E23 (by simp [L])
  have ux := ac ua
  have vy := @yc v
  have va := @ac v
  clear * - d01 d02 d13 d03 d12 d23 star0 star1 last b01 b02 b13 b03 b12 b23 ux vy va
  simp only [disjoint_left,mem_sdiff,mem_inter,mem_union] at *
  grind


#print axioms blocked
end StarBlock
