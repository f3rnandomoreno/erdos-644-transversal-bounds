import TrimArea
import SevenFinal

/-!
Each base row in an uncovered extension containing one reference has
at least three tenths of its points in each half of the core.
Research directed by Fernando Moreno Ruiz.
-/
namespace FiveMasks.Scheme
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}

theorem partner (s : Scheme α ι m) (large : 4*m<s.U.card) :
    ∃ i∈s.I, ∀ x∈s.U, i∈s.p x := by
  have special : ∃ y∈s.Y, (s.q y).card=1 := by
    by_contra! h
    have low (y : α) (hy : y∈s.Y) : 2 ≤ (s.q y).card := by
      have := s.degree_y hy
      have := h y hy
      omega
    have l := sum_le_sum (s:=s.Y) low
    rw [sum_const,Nat.nsmul_eq_mul,s.ny,← incidence s.qi] at l
    have full := s.total (Subset.refl s.I)
    rw [s.five] at full
    have := s.x_mass
    omega
  obtain ⟨y,hy,sy⟩ := special
  obtain ⟨i,e⟩ := card_eq_one.mp sy
  refine ⟨i,s.qi _ hy (by simp [e]),?_⟩
  intro x h
  obtain ⟨j,hj⟩ := s.xy x (s.ux h) y hy (.inl h)
  obtain ⟨jp,jq⟩ := mem_inter.mp hj
  have eq : j=i := mem_singleton.mp (e ▸ jq)
  exact eq ▸ jp

#print axioms partner
end FiveMasks.Scheme

namespace PairBarrier.Data
open Finset Seis Cobertura FiveMasks
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {L : Finset (Finset α)} {F : Finset α} {R : Lista α}

private theorem side_total7 (f : M.Base F) :
    (M.X ∩ F).card + (M.Y ∩ F).card = 10*m := by
  have dis : Disjoint (M.X ∩ F) (M.Y ∩ F) :=
    (M.xy.mono_left inter_subset_left).mono_right inter_subset_left
  rw [← card_union_of_disjoint dis,← union_inter_distrib_right]
  exact (congrArg card (inter_eq_right.mpr f.1)).trans f.2

private theorem index_cost7 (f : M.Base F) (inL : F∈L) :
    (fiber M.X (index L) F).card + (fiber M.Y (index L) F).card = 8*m := by
  have t (V : Finset α) : fiber V (index L) F = V \ F := by
    ext x
    simp [fiber,index,inL]
  have dis : Disjoint (M.X \ F) (M.Y \ F) :=
    (M.xy.mono_left sdiff_subset).mono_right sdiff_subset
  rw [t,t,← card_union_of_disjoint dis,← union_sdiff_distrib]
  exact M.omitted f

private theorem both_miss7 (no : ¬ Covered (insert M.A (insert F L)))
    {x y : α} (xx : x ∈ M.X) (pair : x ∈ F ∨ y ∈ F) :
    (index L x ∩ index L y).Nonempty := by
  have bad : ¬ ∀ G ∈ L, x∈G ∨ y∈G := by
    intro h
    apply no
    refine ⟨x,y,?_⟩
    intro G g
    rcases mem_insert.mp g with rfl|g
    · exact .inl (mem_union_left _ xx)
    rcases mem_insert.mp g with rfl|g
    · exact pair
    exact h G g
  push Not at bad
  obtain ⟨G,gl,gx,gy⟩ := bad
  exact ⟨G,mem_inter.mpr ⟨mem_filter.mpr ⟨gl,gx⟩,mem_filter.mpr ⟨gl,gy⟩⟩⟩

/-- Width bounds for any base row retained together with the left reference. -/
private theorem width_aux (f : M.Base F)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5)
    (no : ¬ Covered (insert M.A (insert F L))) :
    3*m ≤ (M.X ∩ F).card ∧
    (4*m < (M.X ∩ F).card → ∃ G ∈ L, M.Base G ∧ Disjoint (M.X ∩ F) (M.X ∩ G)) := by
  let J := insert M.A (insert F L)
  have incl : (J : Set (Finset α)) ⊆ M.family := by
    intro G g
    rcases mem_insert.mp g with rfl|g
    · exact M.memA
    rcases mem_insert.mp g with rfl|g
    · exact .inr (.inr f)
    exact sub g
  have upper : J.card ≤ L.card+2 := by
    have := card_insert_le M.A (insert F L)
    have := card_insert_le F L
    unfold J
    omega
  have many : 6 < J.card :=
    lt_of_not_ge (fun c => no (M.six J incl c))
  have bases (G : Finset α) (g : G ∈ L) : M.Base G := by
    apply M.base_of (sub g)
    · intro eq
      subst G
      have j : J = insert F L := insert_eq_of_mem (mem_insert_of_mem g)
      rw [j] at many
      have := card_insert_le F L
      omega
    · intro eq
      subst G
      exact no (M.anchored (L:=J) incl (by omega) (mem_insert_self _ _)
        (mem_insert_of_mem (mem_insert_of_mem g)))
  let s : Scheme α (Finset α) m :=
    { pos := M.pos
      I := L
      X := M.X
      Y := M.Y
      U := M.X ∩ F
      V := M.Y ∩ F
      p := index L
      q := index L
      five := by omega
      nx := M.cx
      ny := M.cy
      ux := inter_subset_left
      vy := inter_subset_left
      ten := M.side_total7 f
      pi := fun _ _ => filter_subset _ _
      qi := fun _ _ => filter_subset _ _
      cost := fun G g => M.index_cost7 (bases G g) g
      xx := fun _ xx _ u => M.both_miss7 no xx (.inr (mem_inter.mp u).2)
      xy := fun _ xx _ _ alt => M.both_miss7 no xx
        (alt.imp (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2)) }
  have cap : (M.Y ∩ F).card ≤ 7*m := s.v_bound7
  have := M.side_total7 f
  refine ⟨by omega,?_⟩
  intro high
  obtain ⟨G,gl,dis⟩ := s.partner high
  refine ⟨G,gl,bases G gl,disjoint_left.mpr ?_⟩
  intro x xf xg
  exact (mem_filter.mp (show G ∈ index L x from dis x xf)).2 (mem_inter.mp xg).2

/-- Sharp oriented bounds and the disjoint partner forced above 4m. -/
theorem width_range_A (f : M.Base F)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5)
    (no : ¬ Covered (insert M.A (insert F L))) :
    3*m ≤ (M.X ∩ F).card ∧ (M.X ∩ F).card ≤ 6*m ∧
    4*m ≤ (M.Y ∩ F).card ∧ (M.Y ∩ F).card ≤ 7*m ∧
    (4*m < (M.X ∩ F).card → ∃ G ∈ L, M.Base G ∧ Disjoint (M.X ∩ F) (M.X ∩ G)) := by
  obtain ⟨lo,p⟩ := M.width_aux f sub small no
  have hi : (M.X ∩ F).card ≤ 6*m := by
    by_contra! high
    obtain ⟨G,gl,g,dis⟩ := p (by omega)
    let L' := insert F (L.erase G)
    have sub' : (L' : Set (Finset α)) ⊆ M.family := by
      intro H h
      rcases mem_insert.mp h with rfl|e
      · exact .inr (.inr f)
      exact sub (mem_erase.mp e).2
    have small' : L'.card ≤ 5 := by
      have h := card_insert_le F (L.erase G)
      rw [card_erase_of_mem gl] at h
      have h' := card_pos.mpr (show L.Nonempty from ⟨G,gl⟩)
      unfold L'
      omega
    have no' : ¬ Covered (insert M.A (insert G L')) := by
      unfold L'
      rw [insert_comm G F,insert_erase gl]
      exact no
    have lo' := (M.width_aux g sub' small' no').1
    have sum := card_le_card (show M.X ∩ F ∪ (M.X ∩ G) ⊆ M.X from
      union_subset inter_subset_left inter_subset_left)
    rw [card_union_of_disjoint dis,M.cx] at sum
    omega
  have := M.side_total7 f
  exact ⟨lo,hi,by omega,by omega,p⟩

theorem width_A (f : M.Base F)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5)
    (no : ¬ Covered (insert M.A (insert F L))) :
    3*m ≤ (M.X ∩ F).card ∧ 3*m ≤ (M.Y ∩ F).card := by
  obtain ⟨lo,_,hi,_⟩ := M.width_range_A f sub small no
  exact ⟨lo,by omega⟩

theorem width_ref {D : Finset α} (ref : D=M.A ∨ D=M.B) (f : M.Base F)
    (sub : (L : Set (Finset α)) ⊆ M.family) (small : L.card ≤ 5)
    (no : ¬ Covered (insert D (insert F L))) :
    3*m ≤ (M.X ∩ F).card ∧ 3*m ≤ (M.Y ∩ F).card := by
  rcases ref with rfl|rfl
  · exact M.width_A f sub small no
  have h := M.swap.width_A (M.swap_base.mpr f) (L:=L) (by rwa [M.swap_family]) small no
  exact ⟨h.2,h.1⟩

#print axioms width_range_A
#print axioms width_A
#print axioms width_ref
end PairBarrier.Data
