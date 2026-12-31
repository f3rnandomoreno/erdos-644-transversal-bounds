import FivePairs

/-!
Every point of the second side, including those outside the retained
row, has a nonempty mask. This gives stricter bounds on both sides.
Research directed by Fernando Moreno Ruiz.
-/
namespace FiveMasks.Scheme
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι] {m : ℕ}
variable (s : Scheme α ι m)

theorem degree_y {y : α} (hy : y ∈ s.Y) : 1 ≤ (s.q y).card := by
  have n := card_le_card s.vy
  have := s.ny
  have := s.ten
  have := s.pos
  obtain ⟨x,u⟩ := card_pos.mp (show 0<s.U.card by omega)
  obtain ⟨i,p⟩ := s.xy x (s.ux u) y hy (.inl u)
  exact card_pos.mpr ⟨i,(mem_inter.mp p).2⟩

theorem y_mass :
    s.Y.card + s.V.card ≤ mass s.Y s.q s.I ∧
    s.Y.card + 2*s.V.card ≤ mass s.Y s.q s.I + s.W.card := by
  have sub : ∀ y∈s.V, s.q y ⊆ s.I := fun y h => s.qi _ (s.vy h)
  have w := triple_count (Subset.refl s.V) sub (fun _ y => s.degree_v y)
  have v := sum_le_sum (s:=s.V) (fun _ y => s.degree_v y)
  have l := sum_le_sum (s:=s.Y \ s.V) (fun _ y => s.degree_y (mem_sdiff.mp y).1)
  rw [sum_const,Nat.nsmul_eq_mul] at v l
  rw [incidence sub] at w
  rw [incidence s.qi,← sum_sdiff s.vy]
  have := card_sdiff_add_card_eq_card s.vy
  unfold W
  omega

theorem stats7 (large : 7*m<s.V.card) :
    3*m<s.Z.card ∧ 4*m<s.W.card ∧ 10*m<s.Z.card+s.W.card := by
  have sum := s.total (Subset.refl s.I)
  rw [s.five] at sum
  have X := triple_count (Subset.refl s.X) s.pi (fun _ x => s.degree_x x)
  obtain ⟨b,w⟩ := s.y_mass
  have := s.x_mass
  have := s.ten
  have := s.nx
  have := s.ny
  unfold Z
  omega

theorem nz7 (large : 7*m<s.V.card) : s.Z.Nonempty ∧ s.W.Nonempty := by
  obtain ⟨z,w,_⟩ := s.stats7 large
  exact ⟨card_pos.mp (by omega),card_pos.mp (by omega)⟩

/-- All singleton masks on the second side pay at an index that
contains the entirety of the retained first side. -/
theorem u_bound7 : s.U.card ≤ 7*m := by
  by_contra! big
  let C := s.Y.filter (fun y => (s.q y).card=1)
  let R := s.I.filter (fun i => s.U ⊆ s.A i)
  have single : 2*s.Y.card ≤ mass s.Y s.q s.I + C.card := by
    have low (y : α) (h : y∈s.Y) :
        2 ≤ (s.q y).card + if (s.q y).card=1 then 1 else 0 := by
      have := s.degree_y h
      split <;> omega
    have p := sum_le_sum (s:=s.Y) low
    rw [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← card_filter] at p
    rw [incidence s.qi,Nat.mul_comm]
    exact p
  have paid : C.card ≤ mass s.Y s.q R := by
    apply meets_lower (filter_subset _ _)
    intro y yc
    obtain ⟨hy,one⟩ := mem_filter.mp yc
    obtain ⟨i,e⟩ := card_eq_one.mp one
    have yi : i ∈ s.q y := by simp [e]
    refine ⟨i,mem_inter.mpr ⟨mem_filter.mpr ⟨s.qi _ hy yi,?_⟩,yi⟩⟩
    intro x h
    obtain ⟨j,hj⟩ := s.xy x (s.ux h) y hy (.inl h)
    obtain ⟨jp,jq⟩ := mem_inter.mp hj
    have eq : j=i := mem_singleton.mp (e ▸ jq)
    exact mem_filter.mpr ⟨s.ux h,eq ▸ jp⟩
  have sub : R ⊆ s.I := filter_subset _ _
  have low (i : ι) (h : i∈R) : 7*m ≤ s.a i :=
    le_trans big.le (card_le_card (mem_filter.mp h).2)
  have high (i : ι) (h : i∈R) : s.b i ≤ m := by
    have := s.cost_at (sub h)
    have := low i h
    omega
  have aMass : R.card*(7*m) ≤ mass s.X s.p s.I := by
    have a := (sum_le_sum (s:=R) low).trans (sum_le_sum_of_subset sub)
    rw [sum_const,Nat.nsmul_eq_mul] at a
    exact a
  have bMass : mass s.Y s.q R ≤ R.card*m := by
    have b := sum_le_card_nsmul R s.b m high
    rw [Nat.nsmul_eq_mul] at b
    exact b
  have total := s.total (Subset.refl s.I)
  rw [s.five] at total
  have := s.ny
  have := s.x_mass
  have r : 4 ≤ R.card := by
    by_contra! h
    have := Nat.mul_le_mul_right m (show R.card≤3 by omega)
    omega
  have := Nat.mul_le_mul_right (7*m) r
  have := Nat.mul_le_mul_right m ((card_le_card sub).trans_eq s.five)
  omega

#print axioms degree_y
#print axioms y_mass
#print axioms stats7
#print axioms u_bound7
end FiveMasks.Scheme
