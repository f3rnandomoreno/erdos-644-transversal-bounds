import FourRows

/-!
Quantitative consequences for actual, possibly unequal classes of replies.
-/

namespace CrossTraces
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {U V W F G J : Finset α} {K : Frame α} {T k : ℕ}

/-- An empty class already certifies a global cover. In the other branch the
numbers below are the *actual* transversal numbers of the projected classes.
The cyclic bounds apply to every row, pair and containing finite support. -/
theorem projection_dichotomy (hp : P7 H) (hr : Resiste H (T+1))
    (hK : K.In H) (pack : Assigned K U V W) :
    let P := Proj H (K.high ∪ U) (trace K U V W)
    let Q := Proj H (K.high ∪ V) (trace K U V W)
    let R := Proj H (K.high ∪ W) (trace K U V W)
    Hits H (K.high ∪ U) ∨ Hits H (K.high ∪ V) ∨ Hits H (K.high ∪ W) ∨
    ∃ p q r, Number P p ∧ Number Q q ∧ Number R r ∧ 0 < p ∧ 0 < q ∧ 0 < r ∧
      T+1 ≤ (K.high ∪ U).card+p ∧ T+1 ≤ (K.high ∪ V).card+q ∧
      T+1 ≤ (K.high ∪ W).card+r ∧
      Bounds P Q R p q r ∧ Bounds Q R P q r p ∧ Bounds R P Q r p q := by
  intro P Q R
  by_cases np : P.Nonempty
  · right
    by_cases nq : Q.Nonempty
    · right
      by_cases nr : R.Nonempty
      · right
        obtain ⟨p,q,r,pr,qr,rr,bp,bq,br⟩ :=
          (three_projections hp hK pack).three_numbers np nq nr
        exact ⟨p,q,r,pr,qr,rr,pr.pos np,qr.pos nq,rr.pos nr,
          projected_lower (fun _ => trace_sub) hr pr,
          projected_lower (fun _ => trace_sub) hr qr,
          projected_lower (fun _ => trace_sub) hr rr,bp,bq,br⟩
      exact .inl (projected_empty nr)
    exact .inl (projected_empty nq)
  exact .inl (projected_empty np)

/-- A bound for *every* first reply. The actual existence of a second
and a third reply suffices, even if the two corresponding sets are large. -/
theorem trace_demand (hp : P7 H) (hr : Resiste H (T+1))
    (hK : K.In H) (pack : Assigned K U V W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    2*T+1 ≤ (K.high ∪ V).card + (K.high ∪ W).card + (trace K U V W F).card := by
  have np : (Proj H (K.high ∪ U) (trace K U V W)).Nonempty :=
    ⟨_,F,f,fu,rfl⟩
  have nq : (Proj H (K.high ∪ V) (trace K U V W)).Nonempty :=
    ⟨_,G,g,gv,rfl⟩
  have nr : (Proj H (K.high ∪ W) (trace K U V W)).Nonempty :=
    ⟨_,J,j,jw,rfl⟩
  have cross := three_projections hp hK pack
  obtain ⟨q,hq⟩ := cross.rotate.number nr np
  obtain ⟨r,hrr⟩ := cross.rotate.rotate.number np nq
  have v := projected_lower (fun _ => trace_sub) hr hq
  have w := projected_lower (fun _ => trace_sub) hr hrr
  have pay := cross.one_size hq.1 hrr.1 (X := trace K U V W F) ⟨F,f,fu,rfl⟩
    (hq.pos nq) (hrr.pos nr)
  omega

theorem trace_demand_of_budget (hp : P7 H) (hr : Resiste H (T+1))
    (hK : K.In H) (pack : Assigned K U V W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (v : (K.high ∪ V).card ≤ T) (w : (K.high ∪ W).card ≤ T) :
    2*T+1 ≤ (K.high ∪ V).card + (K.high ∪ W).card + (trace K U V W F).card := by
  obtain ⟨G,g,gv⟩ := hr _ (show (K.high ∪ V).card < T+1 by omega)
  obtain ⟨J,j,jw⟩ := hr _ (show (K.high ∪ W).card < T+1 by omega)
  exact trace_demand hp hr hK pack f fu g gv j jw

/-- This covers the case of arbitrary sizes and imposes no finiteness
condition on the total ground set. -/
theorem rank_alternative (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ H, F.card ≤ k) (hK : K.In H) (pack : Assigned K U V W) :
    Hits H (K.high ∪ U) ∨ Hits H (K.high ∪ V) ∨ Hits H (K.high ∪ W) ∨
    2*T+1 ≤ (K.high ∪ V).card + (K.high ∪ W).card + k := by
  have alt := projection_dichotomy hp hr hK pack
  rcases alt with a|b|c|⟨p,q,r,pr,_,_,_,_,_,_,qv,rw,bp,_⟩
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl c))
  by_cases ne : (Proj H (K.high ∪ U) (trace K U V W)).Nonempty
  · obtain ⟨X,hx⟩ := ne
    have := bp.2.1 X hx
    obtain ⟨F,f,_,rfl⟩ := hx
    have size := (card_le_card (trace_sub (K:=K) (U:=U) (V:=V) (W:=W)
        (F:=F))).trans (rank F f)
    exact .inr (.inr (.inr (by omega)))
  exact .inl (projected_empty ne)

/-- Write t for the true transversal number. This rank bound remains valid
when the ground set contains points outside the four chosen rows. -/
theorem rank_bound {t : ℕ} (hp : P7 H) (nt : Number H t)
    (rank : ∀ F ∈ H, F.card ≤ k) (hK : K.In H) (pack : Assigned K U V W)
    (weak : t ≤ k+1) :
    t ≤ K.high.card + max U.card ((k+1+V.card+W.card)/2) := by
  by_cases hz : t=0
  · omega
  have hr : Resiste H ((t-1)+1) := by rw [show t-1+1=t by omega];exact nt.1
  have cu := card_union_le K.high U
  have cv := card_union_le K.high V
  have cw := card_union_le K.high W
  rcases rank_alternative hp hr rank hK pack with u|v|w|h
  · have := lower_of_hits nt.1 u
    omega
  · have := lower_of_hits nt.1 v
    omega
  · have := lower_of_hits nt.1 w
    omega
  omega

/-- Assign every double to one block. When the number of triples and
quadruples is small, every row hits a point of multiplicity at least two. -/
theorem two_or_more (hp : P7 H) (hr : Resiste H (T+1))
    (rank : ∀ F ∈ H, F.card ≤ k) (hK : K.In H)
    (cost : 2*K.high.card + k ≤ 2*T) : Hits H (K.high ∪ K.doubles) := by
  have pack : Assigned K K.doubles ∅ ∅ := fun _ _ _ a b => .inl ⟨a,b⟩
  intro F f
  by_contra n
  have fu : Disjoint F (K.high ∪ K.doubles) :=
    disjoint_left.mpr fun x a b => n ⟨x,mem_inter.mpr ⟨a,b⟩⟩
  have cv : (K.high ∪ ∅).card ≤ T := by rw [union_empty]; omega
  have z := trace_demand_of_budget hp hr hK pack f fu cv cv
  rw [union_empty] at z
  have h := (card_le_card (trace_sub (K:=K) (U:=K.doubles) (V:=∅) (W:=∅)
      (F:=F))).trans (rank F f)
  omega

#print axioms projection_dichotomy
#print axioms trace_demand
#print axioms trace_demand_of_budget
#print axioms rank_alternative
#print axioms rank_bound
#print axioms two_or_more

end CrossTraces
