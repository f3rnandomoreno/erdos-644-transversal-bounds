import Pressure

/-!
Three families of finite projections with a common point in each transversal
triple.  The underlying type and the families themselves may be infinite.
Part of the Erdős 644 investigation directed by Fernando Moreno Ruiz.
-/

namespace CrossTraces
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {P Q R : Set (Finset α)}
variable {X Y Z : Finset α} {p q r : ℕ}

/-- A finite transversal. -/
def Hits (P : Set (Finset α)) (X : Finset α) : Prop :=
  ∀ F ∈ P, (F ∩ X).Nonempty

/-- This avoids assigning a default numeral to a family with no finite cover. -/
def Number (P : Set (Finset α)) (p : ℕ) : Prop :=
  Resiste P p ∧ ∃ X : Finset α, X.card = p ∧ Hits P X

/-- Three distinct families on one ground type. Rows may coincide. -/
def Cross (P Q R : Set (Finset α)) : Prop :=
  ∀ X ∈ P, ∀ Y ∈ Q, ∀ Z ∈ R, ∃ a : α, a ∈ X ∧ a ∈ Y ∧ a ∈ Z

theorem lower_of_hits (hp : Resiste P p) (h : Hits P X) : p ≤ X.card := by
  by_contra! e
  obtain ⟨F, f, d⟩ := hp X e
  obtain ⟨x, hx⟩ := h F f
  exact disjoint_left.mp d (mem_inter.mp hx).1 (mem_inter.mp hx).2

theorem number_of_hits (h : Hits P X) : ∃ n, Number P n := by
  classical
  have ex : ∃ n : ℕ, ∃ A : Finset α, A.card = n ∧ Hits P A := ⟨_, X, rfl, h⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  intro V small
  by_contra! bad
  have hv : Hits P V := by
    intro F f
    by_contra none
    exact bad F f (disjoint_left.mpr (fun x a b => none ⟨x, mem_inter.mpr ⟨a,b⟩⟩))
  exact Nat.not_lt_of_ge (Nat.find_min' ex ⟨V,rfl,hv⟩) small

theorem Number.pos (hp : Number P p) (ne : P.Nonempty) : 0 < p := by
  obtain ⟨X, cx, h⟩ := hp.2
  obtain ⟨F,f⟩ := ne
  obtain ⟨x,hx⟩ := h F f
  rw [← cx]
  exact card_pos.mpr ⟨x,(mem_inter.mp hx).2⟩

omit [DecidableEq α] in
theorem Cross.rotate (h : Cross P Q R) : Cross Q R P := by
  intro Y y Z z X x
  obtain ⟨a,ax,ay,az⟩ := h X x Y y Z z
  exact ⟨a,ay,az,ax⟩

theorem Cross.pair (h : Cross P Q R) (y : Y ∈ Q) (z : Z ∈ R) :
    Hits P (Y ∩ Z) := by
  intro X x
  obtain ⟨a,ax,ay,az⟩ := h X x Y y Z z
  exact ⟨a,mem_inter.mpr ⟨ax,mem_inter.mpr ⟨ay,az⟩⟩⟩

theorem Cross.number (h : Cross P Q R) (nq : Q.Nonempty) (nr : R.Nonempty) :
    ∃ n, Number P n := by
  obtain ⟨Y,y⟩ := nq
  obtain ⟨Z,z⟩ := nr
  exact number_of_hits (h.pair y z)

theorem Cross.pair_size (h : Cross P Q R) (hp : Resiste P p)
    (y : Y ∈ Q) (z : Z ∈ R) : p ≤ (Y ∩ Z).card :=
  lower_of_hits hp (h.pair y z)

/-- The lower bound on each trace involves the two *other* families. -/
theorem Cross.one_size (h : Cross P Q R) (hq : Resiste Q q) (hr : Resiste R r)
    (x : X ∈ P) (pq : 0 < q) (pr : 0 < r) : q + r ≤ X.card + 1 := by
  obtain ⟨A,ax,ca⟩ := exists_subset_card_eq (s := X) (n := min (q-1) X.card)
    (min_le_right _ _)
  obtain ⟨Y,y,ya⟩ := hq A (by omega)
  have size := h.rotate.rotate.pair_size hr x y
  have cost := Amplitud.recorte ax ya
  omega

/-- A finite set containing even one entire projected family must be large. -/
theorem Cross.support_size (h : Cross P Q R)
    (hp : Resiste P p) (hq : Resiste Q q) (hr : Resiste R r)
    (pp : 0 < p) (pq : 0 < q) (pr : 0 < r)
    {U : Finset α} (hu : ∀ F ∈ P, F ⊆ U) : p + q + r ≤ U.card + 2 := by
  obtain ⟨A,au,ca⟩ := exists_subset_card_eq (s := U) (n := min (p-1) U.card)
    (min_le_right _ _)
  obtain ⟨X,x,xa⟩ := hp A (by omega)
  have size := h.one_size hq hr x pq pr
  have sub : X ⊆ U \ A := fun _ hX => mem_sdiff.mpr ⟨hu X x hX,disjoint_left.mp xa hX⟩
  have cost := card_le_card sub
  rw [card_sdiff_of_subset au] at cost
  omega

/-- Pair, row and support bounds for one orientation of an arbitrary triple. -/
def Bounds (P Q R : Set (Finset α)) (p q r : ℕ) : Prop :=
  (∀ Y ∈ Q, ∀ Z ∈ R, p ≤ (Y ∩ Z).card) ∧
  (∀ X ∈ P, q+r ≤ X.card+1) ∧
  ∀ U : Finset α, (∀ X ∈ P, X ⊆ U) → p+q+r ≤ U.card+2

theorem Cross.bounds (h : Cross P Q R) (np : P.Nonempty) (nq : Q.Nonempty)
    (nr : R.Nonempty) (hp : Number P p) (hq : Number Q q) (hr : Number R r) :
    Bounds P Q R p q r :=
  ⟨fun _ y _ z => h.pair_size hp.1 y z,
   fun _ x => h.one_size hq.1 hr.1 x (hq.pos nq) (hr.pos nr),
   fun _ hu => h.support_size hp.1 hq.1 hr.1 (hp.pos np) (hq.pos nq) (hr.pos nr) hu⟩

theorem Cross.three_numbers (h : Cross P Q R)
    (np : P.Nonempty) (nq : Q.Nonempty) (nr : R.Nonempty) :
    ∃ p q r, Number P p ∧ Number Q q ∧ Number R r ∧
      Bounds P Q R p q r ∧ Bounds Q R P q r p ∧ Bounds R P Q r p q := by
  obtain ⟨p,hp⟩ := h.number nq nr
  obtain ⟨q,hq⟩ := h.rotate.number nr np
  obtain ⟨r,hr⟩ := h.rotate.rotate.number np nq
  exact ⟨p,q,r,hp,hq,hr,h.bounds np nq nr hp hq hr,
    h.rotate.bounds nq nr np hq hr hp,h.rotate.rotate.bounds nr np nq hr hp hq⟩

#print axioms Cross.pair
#print axioms Cross.one_size
#print axioms Cross.support_size
#print axioms Cross.three_numbers

end CrossTraces
