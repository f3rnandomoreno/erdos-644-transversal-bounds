import GeneralCharge
import LiveCuts

/-!
Shared live points on any four rows with empty initial triple.
Only the minimum over six positions is needed for the pair bound.
Fernando Moreno Ruiz, project lead.
-/

namespace LiveMinimum
open Finset Cobertura Seis Amplitud CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G Z Y : Finset α} {K : Frame α} {R : Lista α} {k T : ℕ}

/-- A disjoint pair repeated three times each gives maximum degree three. -/
theorem intersect (mn : Minima H R) (pos : 0 < (quad R).card)
    (a : A ∈ H) (b : B ∈ H) : (A ∩ B).Nonempty := by
  by_contra no
  let L := lista A A A B B B
  have deg (x : α) : (occ L x).card ≤ 3 := by
    have ban : x ∈ A → x ∈ B → False :=
      fun xa xb => no ⟨x,mem_inter.mpr ⟨xa,xb⟩⟩
    unfold L
    rw [seisFilas]
    unfold grado ind
    split_ifs <;> grind
  have good : Corta H L := by
    constructor
    · intro i
      unfold L lista
      split <;> assumption
    intro x
    have := deg x
    omega
  have size := mn.2 _ good
  obtain ⟨x,hx⟩ := card_pos.mp (pos.trans_le size)
  have := deg x
  rw [es_quad] at hx
  omega

/-- A point in any two of the four rows can use a common point of the
other two as its partner. This includes all points of higher degree. -/
theorem degree_live (mn : Minima H R) (pos : 0 < (quad R).card)
    (rows : K.In H) {x : α} (e : 2 ≤ K.deg x) : x ∈ live K := by
  obtain ⟨a,b,c,d⟩ := rows
  obtain ⟨ab,pab⟩ := intersect mn pos a b
  obtain ⟨ac,pac⟩ := intersect mn pos a c
  obtain ⟨ad,pad⟩ := intersect mn pos a d
  obtain ⟨bc,pbc⟩ := intersect mn pos b c
  obtain ⟨bd,pbd⟩ := intersect mn pos b d
  obtain ⟨cd,pcd⟩ := intersect mn pos c d
  simp only [mem_inter] at pab pac pad pbc pbd pcd
  have two : (x ∈ K.a ∧ x ∈ K.b) ∨ (x ∈ K.a ∧ x ∈ K.c) ∨ (x ∈ K.a ∧ x ∈ K.d) ∨
      (x ∈ K.b ∧ x ∈ K.c) ∨ (x ∈ K.b ∧ x ∈ K.d) ∨ (x ∈ K.c ∧ x ∈ K.d) := by
    unfold Frame.deg grado ind at e
    split_ifs at e <;> grind
  refine live_mem.mpr ⟨?_,?_⟩
  · simp only [FocusBridge.base,mem_union]
    grind
  rcases two with h|h|h|h|h|h
  · exact ⟨cd,.inl h.1,.inl h.2,.inr pcd.1,.inr pcd.2⟩
  · exact ⟨bd,.inl h.1,.inr pbd.1,.inl h.2,.inr pbd.2⟩
  · exact ⟨bc,.inl h.1,.inr pbc.1,.inr pbc.2,.inl h.2⟩
  · exact ⟨ad,.inr pad.1,.inl h.1,.inl h.2,.inr pad.2⟩
  · exact ⟨ac,.inr pac.1,.inl h.1,.inr pac.2,.inl h.2⟩
  exact ⟨ab,.inr pab.1,.inr pab.2,.inl h.1,.inl h.2⟩

theorem high_cut (mn : Minima H R) (pos : 0 < (quad R).card)
    (rows : K.In H) (et : EmptyTriple K) : K.high ⊆ cut K K.d := by
  intro x hx
  have h := high_mem.mp hx
  refine mem_inter.mpr ⟨degree_live mn pos rows (by omega),?_⟩
  have ban : ¬(x ∈ K.a ∧ x ∈ K.b ∧ x ∈ K.c) := by
    rintro ⟨xa,xb,xc⟩
    have u : x ∈ K.a ∩ K.b ∩ K.c := mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩
    rw [show K.a ∩ K.b ∩ K.c = ∅ from et] at u
    exact notMem_empty _ u
  unfold Frame.deg grado ind at h
  split_ifs at h <;> grind

/-- A positive minimum forces a common set of at least q live doubles
for each two replies avoiding the fourth-row live cut. The case q=0
is included, and does not require the family to be intersecting. -/
theorem shared_doubles (mn : Minima H R) (rows : K.In H) (et : EmptyTriple K)
    (f : F ∈ H) (fz : Disjoint F (cut K K.d))
    (g : G ∈ H) (gz : Disjoint G (cut K K.d)) :
    (quad R).card ≤ (F ∩ G ∩ (K.doubles ∩ side K K.d)).card := by
  by_cases pos : 0 < (quad R).card
  · have hi := high_cut mn pos rows et
    have cost := must_share mn rows f (fz.mono_right hi) g (gz.mono_right hi)
    have core : K.core = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      have e := core_mem.mp hx
      have ban : ¬(x ∈ K.a ∧ x ∈ K.b ∧ x ∈ K.c) := by
        rintro ⟨xa,xb,xc⟩
        have u : x ∈ K.a ∩ K.b ∩ K.c := mem_inter.mpr ⟨mem_inter.mpr ⟨xa,xb⟩,xc⟩
        rw [show K.a ∩ K.b ∩ K.c = ∅ from et] at u
        exact notMem_empty _ u
      unfold Frame.deg grado ind at e
      split_ifs at e <;> grind
    rw [core,card_empty,zero_add] at cost
    have sub : F ∩ K.doubles ∩ G ⊆ F ∩ G ∩ (K.doubles ∩ side K K.d) := by
      intro x hx
      obtain ⟨xfd,xg⟩ := mem_inter.mp hx
      obtain ⟨xf,xd⟩ := mem_inter.mp xfd
      have xl := degree_live mn pos rows (doubles_mem.mp xd).ge
      have nd : x ∉ K.d := fun d => disjoint_left.mp fz xf (mem_inter.mpr ⟨xl,d⟩)
      exact mem_inter.mpr ⟨mem_inter.mpr ⟨xf,xg⟩,mem_inter.mpr ⟨xd,mem_sdiff.mpr ⟨xl,nd⟩⟩⟩
    exact cost.trans (card_le_card sub)
  omega

theorem shared (mn : Minima H R) (rows : K.In H) (et : EmptyTriple K)
    (f : F ∈ H) (fz : Disjoint F (cut K K.d))
    (g : G ∈ H) (gz : Disjoint G (cut K K.d)) :
    (quad R).card ≤ (F ∩ G ∩ side K K.d).card :=
  (shared_doubles mn rows et f fz g gz).trans
    (card_le_card (inter_subset_inter (Subset.refl _) inter_subset_right))

#print axioms intersect
#print axioms degree_live
#print axioms high_cut
#print axioms shared_doubles
#print axioms shared
end LiveMinimum
