import EscapeExample

/-!
The six core rows of the twenty-block design, expanded by 10m.
The private exterior version has pairwise disjoint exterior sets.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape.Design
open Finset Cobertura Seis
variable {m : ℕ}

def labels (i : Idx) : Finset (Fin 20) :=
  match i.val with
  | 0 => {0,1,2,3,4,5,6,7,8,9}
  | 1 => {0,1,2,3,10,11,12,13,14,15}
  | 2 => {0,4,5,6,10,11,12,16,17,18}
  | 3 => {1,4,7,8,10,13,14,16,17,19}
  | 4 => {2,5,7,9,11,13,15,16,18,19}
  | _ => {3,6,8,9,12,14,15,17,18,19}

theorem size (i : Idx) : (labels i).card=10 := by
  fin_cases i <;> decide

set_option maxHeartbeats 1000000 in
theorem unions (i j : Idx) (ne : i ≠ j) : (labels i ∪ labels j).card=16 := by
  revert ne
  fin_cases i <;> fin_cases j <;> decide

set_option maxHeartbeats 1000000 in
theorem occur (x : Fin 20) : (occ labels x).card=3 := by
  fin_cases x <;> decide

abbrev Cell (m : ℕ) := Fin 20 × Fin (10*m)
abbrev World (m : ℕ) := Cell m ⊕ (Finset (Cell m) × ℕ)

def cells (m : ℕ) : Finset (Cell m) := univ ×ˢ univ
def liftIn (m : ℕ) : Cell m ↪ World m := Function.Embedding.inl
def core (m : ℕ) : Finset (World m) := (cells m).map (liftIn m)
def ref (m : ℕ) : Lista (World m) := fun i =>
  (labels i ×ˢ (univ : Finset (Fin (10*m)))).map (liftIn m)

theorem coreSize (m : ℕ) : (core m).card=200*m := by
  rw [core,card_map,cells,card_product,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
  omega

theorem half (m : ℕ) (i : Idx) : (ref m i).card=100*m := by
  rw [ref,card_map,card_product,size,card_univ,Fintype.card_fin]
  omega

theorem far (m : ℕ) (i j : Idx) (ne : i ≠ j) :
    (ref m i ∪ ref m j).card=160*m := by
  unfold ref
  rw [← map_union,← union_product,card_map,card_product,unions i j ne,card_univ,Fintype.card_fin]
  omega

theorem inc (m : ℕ) (i : Idx) : ref m i ⊆ core m := by
  intro x hx
  obtain ⟨z,_,rfl⟩ := mem_map.mp hx
  exact mem_map_of_mem _ (mem_product.mpr ⟨mem_univ _,mem_univ _⟩)

theorem low (x : World m) : (occ (ref m) x).card ≤ 3 := by
  cases x with
  | inl x =>
    have eq : occ (ref m) (.inl x) = occ labels x.1 := by
      ext i
      rw [mem_occ,mem_occ]
      constructor
      · intro h
        obtain ⟨z,hz,h⟩ := mem_map.mp h
        have zx : z=x := Sum.inl.inj h
        subst z
        exact (mem_product.mp hz).1
      exact fun h => mem_map_of_mem (liftIn m) (mem_product.mpr ⟨h,mem_univ _⟩)
    rw [eq,occur]
  | inr x =>
    have eq : occ (ref m) (.inr x) = ∅ := by
      ext i
      simp only [mem_occ,notMem_empty,iff_false]
      intro h
      obtain ⟨z,_,h⟩ := mem_map.mp h
      change Sum.inl z = Sum.inr x at h
      contradiction
    rw [eq,card_empty]
    omega

def key (S : Finset (World m)) := (cells m).filter fun x => Sum.inl x ∈ S

theorem injective {S V : Finset (World m)} (su : S ⊆ core m) (vu : V ⊆ core m)
    (eq : key S = key V) : S=V := by
  have recover (T : Finset (World m)) (tu : T ⊆ core m) : (key T).map (liftIn m) = T := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hz).2
    intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp (tu h)
    exact mem_map_of_mem _ (mem_filter.mpr ⟨hz,h⟩)
  exact (recover S su).symm.trans ((congrArg (map (liftIn m)) eq).trans (recover V vu))

def out (S : Finset (World m)) : ℕ ↪ World m :=
  ⟨fun i => Sum.inr (key S,i), by intro i j h; exact (Prod.mk.inj (Sum.inr.inj h)).2⟩

def add (S : Finset (World m)) := (range (120*m-S.card)).map (out S)

theorem outside (S : Finset (World m)) : Disjoint (add S) (core m) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨j,_,rfl⟩ := mem_map.mp hx
  obtain ⟨z,_,hz⟩ := mem_map.mp h
  change Sum.inl z = Sum.inr (key S,j) at hz
  contradiction

theorem pair {S V : Finset (World m)} (su : S ⊆ core m) (vu : V ⊆ core m)
    (ne : S ≠ V) : Disjoint (add S) (add V) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,_,eq⟩ := mem_map.mp h
  exact ne (injective su vu (Prod.mk.inj (Sum.inr.inj eq.symm)).1)

#print axioms unions
#print axioms occur
#print axioms pair
end Escape.Design
