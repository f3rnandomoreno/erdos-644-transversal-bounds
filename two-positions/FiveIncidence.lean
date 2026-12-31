import FiveModel

/-!
Incidence counts for the five additional sets. The cross-cover
condition with one point of U is used as well as that with a point of V.
-/
namespace FiveMasks
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}

def mass (X : Finset α) (p : α → Finset ι) (I : Finset ι) :=
  ∑ i ∈ I, (fiber X p i).card

def doubles (X : Finset α) (p : α → Finset ι) :=
  X.filter (fun x => (p x).card=2)

omit [DecidableEq α] in
theorem mass_eq (X : Finset α) (p : α → Finset ι) (I : Finset ι) :
    mass X p I = ∑ x ∈ X, (I ∩ p x).card := by
  unfold mass fiber
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter]
  congr 1

omit [DecidableEq α] in
theorem incidence {X : Finset α} {p : α → Finset ι} {I : Finset ι}
    (sub : ∀ x∈X, p x ⊆ I) : mass X p I = ∑ x ∈ X, (p x).card := by
  rw [mass_eq]
  exact sum_congr rfl fun x h => congrArg card (inter_eq_right.mpr (sub x h))

omit [DecidableEq α] in
theorem mass_lower {X S : Finset α} {p : α → Finset ι} {I : Finset ι} {d : ℕ}
    (sx : S ⊆ X) (low : ∀ x∈S, d ≤ (I ∩ p x).card) : d*S.card ≤ mass X p I := by
  rw [mass_eq]
  have h := (sum_le_sum (s:=S) low).trans (sum_le_sum_of_subset sx)
  rwa [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at h

omit [DecidableEq α] in
theorem meets_lower {X S : Finset α} {p : α → Finset ι} {I : Finset ι}
    (sx : S ⊆ X) (hit : ∀ x∈S, (I ∩ p x).Nonempty) : S.card ≤ mass X p I := by
  have p := mass_lower (p:=p) (I:=I) (d:=1) sx
    (fun x h => card_pos.mpr (hit x h))
  simpa only [one_mul] using p

omit [DecidableEq α] in
theorem triple_count {X S : Finset α} {p : α → Finset ι} {I : Finset ι}
    (sx : S ⊆ X) (sub : ∀ x∈X, p x ⊆ I)
    (low : ∀ x∈S, 2≤(p x).card) :
    3*S.card ≤ mass X p I + (doubles S p).card := by
  have bound (x : α) (xs : x∈S) :
      3 ≤ (p x).card + if (p x).card=2 then 1 else 0 := by
    have := low x xs
    split <;> omega
  have h := sum_le_sum (s:=S) bound
  rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← card_filter] at h
  have u := sum_le_sum_of_subset (f:=fun x => (p x).card) sx
  rw [incidence sub]
  unfold doubles
  omega

namespace Scheme
variable (s : Scheme α ι m)

def A (i : ι) := fiber s.X s.p i
def B (i : ι) := fiber s.Y s.q i
def a (i : ι) := (s.A i).card
def b (i : ι) := (s.B i).card
def Z := doubles s.X s.p
def W := doubles s.V s.q

theorem cost_at {i : ι} (h : i∈s.I) : s.a i+s.b i=8*m := s.cost i h

theorem total {I : Finset ι} (sub : I ⊆ s.I) :
    mass s.X s.p I + mass s.Y s.q I = I.card*(8*m) := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_const_nat (fun i h => s.cost i (sub h))

theorem cross_xy {x : α} (hx : x∈s.X) :
    s.U.card ≤ mass s.X s.p (s.p x) ∧ s.V.card ≤ mass s.Y s.q (s.p x) :=
  ⟨meets_lower s.ux (fun u hu => s.xx x hx u hu),
   meets_lower s.vy (fun y hy => s.xy x hx y (s.vy hy) (Or.inr hy))⟩

theorem strong_xy {x : α} (hx : x∈s.U) :
    s.X.card ≤ mass s.X s.p (s.p x) ∧ s.Y.card ≤ mass s.Y s.q (s.p x) :=
  ⟨meets_lower (Subset.refl _) (fun y hy => by rw [inter_comm]; exact s.xx y hy x hx),
   meets_lower (Subset.refl _) (fun y hy => s.xy x (s.ux hx) y hy (Or.inl hx))⟩

theorem degree_x {x : α} (hx : x∈s.X) : 2≤(s.p x).card := by
  obtain ⟨l,r⟩ := s.cross_xy hx
  have sum := s.total (s.pi x hx)
  by_contra! h
  have := Nat.mul_le_mul_right (8*m) (show (s.p x).card≤1 by omega)
  have := s.ten
  have := s.pos
  omega

theorem degree_u {x : α} (hx : x∈s.U) : 3≤(s.p x).card := by
  obtain ⟨l,r⟩ := s.strong_xy hx
  have sum := s.total (s.pi x (s.ux hx))
  by_contra! h
  have := Nat.mul_le_mul_right (8*m) (show (s.p x).card≤2 by omega)
  have := s.nx
  have := s.ny
  have := s.pos
  omega

theorem degree_v {y : α} (hy : y∈s.V) : 2≤(s.q y).card := by
  have l : s.X.card ≤ mass s.X s.p (s.q y) :=
    meets_lower (Subset.refl _) (fun x hx => by
      rw [inter_comm]
      exact s.xy x hx y (s.vy hy) (Or.inr hy))
  have sum := s.total (s.qi y (s.vy hy))
  by_contra! h
  have := Nat.mul_le_mul_right (8*m) (show (s.q y).card≤1 by omega)
  have := s.nx
  have := s.pos
  omega

theorem x_mass : 18*m+s.U.card ≤ mass s.X s.p s.I := by
  have low (x : α) (hx : x∈s.X) :
      2 + (if x∈s.U then 1 else 0) ≤ (s.p x).card := by
    by_cases h : x∈s.U
    · rw [ite_eq_left h]
      exact s.degree_u h
    rw [ite_eq_right h]
    exact s.degree_x hx
  have u := sum_le_sum (s:=s.X) low
  have e : s.X.filter (fun x => x∈s.U) = s.U := by
    ext x
    simp only [mem_filter]
    exact ⟨And.right,fun p => ⟨s.ux p,p⟩⟩
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← card_filter,e,s.nx] at u
  rw [incidence s.pi]
  omega

theorem u_bound : s.U.card≤8*m := by
  by_contra! big
  have low (y : α) (h : y∈s.Y) : 2≤(s.q y).card := by
    have l : s.U.card ≤ mass s.X s.p (s.q y) :=
      meets_lower s.ux (fun x hx => by
        rw [inter_comm]
        exact s.xy x (s.ux hx) y h (Or.inl hx))
    have sum := s.total (s.qi y h)
    by_contra! h
    have := Nat.mul_le_mul_right (8*m) (show (s.q y).card≤1 by omega)
    omega
  have l := sum_le_sum (s:=s.Y) low
  rw [sum_const,Nat.nsmul_eq_mul,s.ny,← incidence s.qi] at l
  have sum := s.total (Subset.refl s.I)
  rw [s.five] at sum
  have := s.x_mass
  omega

theorem statistics (large : 8*m<s.V.card) :
    3*m<s.Z.card ∧ 4*m<s.W.card ∧ 11*m<s.Z.card+s.W.card := by
  have sum := s.total (Subset.refl s.I)
  rw [s.five] at sum
  have X := triple_count (Subset.refl s.X) s.pi (fun _ x => s.degree_x x)
  have Y := triple_count s.vy s.qi (fun _ y => s.degree_v y)
  have v := mass_lower (p:=s.q) (I:=s.I) (d:=2) s.vy (fun _ y => by
    rw [inter_eq_right.mpr (s.qi _ (s.vy y))]
    exact s.degree_v y)
  have := s.x_mass
  have := s.ten
  have := s.nx
  unfold Z W
  omega

#print axioms degree_x
#print axioms degree_u
#print axioms degree_v
#print axioms u_bound
#print axioms statistics
end Scheme
end FiveMasks
