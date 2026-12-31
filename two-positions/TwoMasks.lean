import Pressure

/-!
The two smallest omission classes can be treated as edges of a graph.
Its nonempty intersecting edge families are stars or triangles.
Research directed by Fernando Moreno Ruiz.
-/
namespace MaskGraph
open Finset
variable {α ι : Type*} [DecidableEq ι]

theorem star_or_triangle (F : Finset α) (p : α → Finset ι)
    (ne : F.Nonempty) (two : ∀ x∈F, (p x).card=2)
    (meet : ∀ x∈F, ∀ y∈F, (p x ∩ p y).Nonempty) :
    (∃ i, ∀ x∈F, i∈p x) ∨ ∃ i j k, i≠j ∧ i≠k ∧ j≠k ∧
      (∃ x∈F, p x={i,j}) ∧ (∃ x∈F, p x={i,k}) ∧
      (∃ x∈F, p x={j,k}) ∧ ∀ x∈F, p x⊆{i,j,k} := by
  by_cases common : ∃ i, ∀ x∈F, i∈p x
  · exact Or.inl common
  push Not at common
  obtain ⟨a,af⟩ := ne
  obtain ⟨i,j,ij,ha⟩ := card_eq_two.mp (two a af)
  obtain ⟨b,bf,jb⟩ := common j
  obtain ⟨c,cf,ic⟩ := common i
  have pair {x : α} (xf : x∈F) {u v : ι} (uv : u≠v)
      (ux : u∈p x) (vx : v∈p x) : p x={u,v} := by
    symm
    apply eq_of_subset_of_card_le
    · exact insert_subset ux (singleton_subset_iff.mpr vx)
    · simp [two x xf,uv]
  have hits (x : α) (xf : x∈F) (y : α) (yf : y∈F) {u v : ι}
      (e : p y={u,v}) : u∈p x ∨ v∈p x := by
    obtain ⟨t,tm⟩ := meet x xf y yf
    obtain ⟨tx,ty⟩ := mem_inter.mp tm
    simp only [e,mem_insert,mem_singleton] at ty
    rcases ty with rfl|rfl <;> simp [tx]
  obtain ⟨k,km⟩ := meet b bf c cf
  obtain ⟨kb,kc⟩ := mem_inter.mp km
  have ik : i≠k := fun eq => ic (eq.symm ▸ kc)
  have jk : j≠k := fun eq => jb (eq.symm ▸ kb)
  have hb := pair bf ik ((hits b bf a af ha).resolve_right jb) kb
  have hc := pair cf jk ((hits c cf a af ha).resolve_left ic) kc
  refine Or.inr ⟨i,j,k,ij,ik,jk,⟨a,af,ha⟩,⟨b,bf,hb⟩,⟨c,cf,hc⟩,?_⟩
  intro x xf
  have ab := hits x xf a af ha
  have ac := hits x xf b bf hb
  have bc := hits x xf c cf hc
  by_cases xi : i∈p x
  · by_cases xj : j∈p x
    · rw [pair xf ij xi xj]
      simp
    rw [pair xf ik xi (bc.resolve_left xj)]
    simp
  rw [pair xf jk (ab.resolve_left xi) (ac.resolve_left xi)]
  simp

#print axioms star_or_triangle
end MaskGraph
