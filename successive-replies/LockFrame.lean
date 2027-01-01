import LockContinue
import Simultaneous

/-!
Prescribe S before choosing the live frame. Every subfamily with
sufficient resistance inherits the conclusions for the same frame.
A change of the frame also protects all pairs from a prescribed deletion.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {T k j q r s t : ℕ} {D F G S W : Finset α} {R : Lista α} {K : Frame α}

structure Fixed (H : Set (Finset α)) (D S : Finset α) (K : Frame α) (k T q : ℕ) : Prop where
  last : K.d = D
  joint : SpreadBridge.Joint H K k T
  full : Simultaneous.Conclusion H K S k T q
  extras : ∀ M ⊆ avoiding H S, ∀ {j r s t : ℕ}, Resiste M (j+1) →
    r+31*s+465*t ≤ j →
      Resiste (Flexible M (side K D) (k/4) (k/15000) s t) (r+1) ∧
        ∀ W : Finset α, 4*W.card ≤ k → Game M (Heavy (side K D \ W) (k/6000)) r s t

theorem fixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (kd : K.d = D) (joint : SpreadBridge.Joint H K k T)
    (full : Simultaneous.Conclusion H K S k T q) : Fixed H D S K k T q := by
  subst D
  have sm := joint.2.2.2.2.2.2.1
  refine ⟨rfl,joint,full,?_⟩
  intro M hm j r s t res budget
  have sub : M ⊆ H := fun _ h => (hm h).1
  have free : ∀ F ∈ M, Disjoint F (cut K K.d) := fun F f => full.layer.live_input F (hm f)
  exact ⟨locked hp hr un rank joint.1 joint.2.1 (by omega) sub free res budget,
    fun W h => liveGame hp hr un rank joint.1 joint.2.1 (by omega) sub free res budget h⟩

theorem Fixed.all (fx : Fixed H D S K k T q)
    (budget : r+31*s+465*t ≤ (4*T-3*k)/4) :
    Resiste (Flexible (avoiding H S) (side K D) (k/4) (k/15000) s t) (r+1) :=
  (fx.extras _ (Set.Subset.refl _) fx.full.layer.res budget).1

theorem Fixed.cluster (fx : Fixed H D S K k T q) :
    ∃ M ⊆ avoiding H S, Resiste M ((4*T-3*k)/8+1) ∧
      (∀ F ∈ M, ∀ G ∈ M, 5*T < 9*(F ∩ G).card) ∧
      ∀ {r s t : ℕ}, r+31*s+465*t ≤ (4*T-3*k)/8 →
        Resiste (Flexible M (side K D) (k/4) (k/15000) s t) (r+1) := by
  obtain ⟨M,sub,res,pair,_⟩ := fx.full.layer.cluster
  have r : Resiste M ((4*T-3*k)/8+1) := by
    intro W w
    exact res W (by omega)
  exact ⟨M,sub,r,pair,fun budget => (fx.extras M sub r budget).1⟩

/-- After dropping W only genuine neighbours of surviving live points
are charged beyond the intersection of A with D. -/
theorem toll (hr : Resiste H (T+1)) (fx : Fixed H D S K k T q) (miss : Disjoint K.a W)
    (f : F ∈ avoiding H S) (g : G ∈ avoiding H S) :
    let U := Simultaneous.common K F G
    let V := (Partners.nbr K D (U \ W)) \ K.a
    T < U.card + (D ∩ K.a).card + V.card := by
  have kd := fx.last
  subst D
  intro U V
  have pay := lower_of_hits hr (fx.full.pair F f G g).2
  have incl : U ∪ Partners.nbr K K.d U ⊆ U ∪ (K.d ∩ K.a) ∪ V := by
    intro x h
    rcases mem_union.mp h with u|c
    · exact mem_union_left _ (mem_union_left _ u)
    obtain ⟨hx,y,yu,cov⟩ := Partners.mem_nbr.mp c
    by_cases xa : x ∈ K.a
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hx).2,xa⟩))
    have ya := cov.1.resolve_right xa
    have yw : y ∈ U \ W := mem_sdiff.mpr ⟨yu,disjoint_left.mp miss ya⟩
    exact mem_union_right _ (mem_sdiff.mpr ⟨Partners.mem_nbr.mpr ⟨hx,y,yw,cov⟩,xa⟩)
  have := pay.trans ((card_le_card incl).trans (tresCard U (K.d ∩ K.a) V))
  omega

/-- S is fixed before W. One frame protects every pair at once.
This conclusion is independent of the value of the six-row minimum. -/
theorem prepare (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (d : D ∈ H)
    (sd : S ⊆ D) (size : S.card=(3*k+3)/4) (small : k+2*W.card ≤ 2*T) :
    ∃ K : Frame α, Fixed H D S K k T (quad R).card ∧
      Disjoint K.a W ∧ (D ∩ K.a).card + T ≤ k+W.card ∧
      ∀ F ∈ avoiding H S, ∀ G ∈ avoiding H S,
        (Simultaneous.common K F G \ W).Nonempty := by
  have dk := un D d
  have len := card_sdiff_add_card_eq_card sd
  obtain ⟨J,dj,jd,cj⟩ := exists_subsuperset_card_eq (s:=D \ S) (t:=D)
    (n:=T-(k+1)/2) sdiff_subset (by omega) (by omega)
  obtain ⟨V,jv,vd,cv⟩ := exists_subsuperset_card_eq (n:=T-W.card) jd (by omega) (by omega)
  obtain ⟨A,a,h⟩ := hr (V ∪ W) (by have := card_union_le V W; omega)
  obtain ⟨av,aw⟩ := disjoint_union_right.mp h
  have inc : D ∩ A ⊆ D \ V := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,disjoint_left.mp av (mem_inter.mp hx).2⟩
  have da := card_le_card inc
  rw [card_sdiff_of_subset vd] at da
  have dist : (D ∩ A).card+T ≤ k+W.card := by omega
  have ja : J ⊆ D \ A := fun _ hx =>
    mem_sdiff.mpr ⟨jd hx,disjoint_left.mp av.symm (jv hx)⟩
  obtain ⟨I,ia,ci⟩ := exists_subset_card_eq (s:=A) (n:=(k+1)/2) (by rw [un _ a]; omega)
  obtain ⟨K,ka,kd,_,_,jx,joint,_,all⟩ := CommonBridge.prescribed hp hr un margin tk mn a d ia ci ja cj
  have low : K.d ∩ FocusBridge.base K ⊆ S := by
    rw [kd]
    intro x hx
    by_contra n
    exact (mem_sdiff.mp (jx (dj (mem_sdiff.mpr ⟨(mem_inter.mp hx).1,n⟩)))).2 (mem_inter.mp hx).2
  have full := Simultaneous.assemble hp hr un (by omega) mn joint (all S low (by rwa [kd]) size)
  have fx := fixed hp hr un (by omega) kd joint full
  subst A
  refine ⟨K,fx,aw,dist,?_⟩
  intro F f G g
  by_contra no
  have empty : Simultaneous.common K F G \ W = ∅ := not_nonempty_iff_eq_empty.mp no
  have tax := toll hr fx aw f g
  dsimp only at tax
  have clear : Partners.nbr K D ∅ = ∅ := by
    ext x
    simp [Partners.mem_nbr]
  rw [empty,clear,empty_sdiff,card_empty] at tax
  have le := card_le_card (sdiff_eq_empty_iff_subset.mp empty)
  omega

#print axioms fixed
#print axioms Fixed.all
#print axioms Fixed.cluster
#print axioms toll
#print axioms prepare
end Lock
