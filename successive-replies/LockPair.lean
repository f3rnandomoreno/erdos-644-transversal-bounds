import Partners
import Contact

/-!
For a pair of prescribed replies, rebuild the first three rows.
The resulting transversal uses only the exterior pair trace and
the intersection of one auxiliary row with D.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {T k : ℕ} {D F G A S : Finset α}

/-- Both endpoints of the original cover are confined. The fourth row
forces one into A and the two prescribed replies force the other
into their exterior intersection. -/
theorem squeeze (hp : P7 H) (hr : Resiste H (T+1))
    (d : D ∈ H) (f : F ∈ H) (g : G ∈ H) (a : A ∈ H)
    (room : (D ∩ (F ∪ G)).card + (A.card+1)/2 ≤ T)
    (aj : Disjoint A (D ∩ (F ∪ G))) (ap : Disjoint A ((F ∩ G) \ D)) :
    Hits H (((F ∩ G) \ D) ∪ (D ∩ A)) := by
  let J := D ∩ (F ∪ G)
  let P := (F ∩ G) \ D
  obtain ⟨I,ia,ci⟩ := exists_subset_card_eq (s:=A) (n:=A.card/2) (by omega)
  have size := card_sdiff_add_card_eq_card ia
  change J.card + (A.card+1)/2 ≤ T at room
  obtain ⟨B,b,db⟩ := hr (J ∪ I) (by have := card_union_le J I; omega)
  obtain ⟨C,c,dc⟩ := hr (J ∪ (A \ I)) (by have := card_union_le J (A \ I); omega)
  obtain ⟨bj,bi⟩ := disjoint_union_right.mp db
  obtain ⟨cj,ci'⟩ := disjoint_union_right.mp dc
  let K : Frame α := ⟨A,B,C,D⟩
  have rows : K.In H := ⟨a,b,c,d⟩
  have et : EmptyTriple K := by
    refine disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr ?_)
    intro x h z
    obtain ⟨xa,xb⟩ := mem_inter.mp h
    exact disjoint_left.mp ci' z (mem_sdiff.mpr ⟨xa,disjoint_left.mp bi xb⟩)
  have free : ∀ L ∈ ({F,G} : Finset (Finset α)), Disjoint L (cut K K.d) := by
    intro L l
    apply disjoint_left.mpr
    intro x xl hx
    obtain ⟨liveD,xd⟩ := mem_inter.mp hx
    have xj : x ∈ J := by
      apply mem_inter.mpr
      refine ⟨xd,?_⟩
      simp only [mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · exact mem_union_left _ xl
      · exact mem_union_right _ xl
    have m : x ∈ A ∪ B ∪ C := (live_mem.mp liveD).1
    rcases mem_union.mp m with ab|xc
    · rcases mem_union.mp ab with xa|xb
      · exact disjoint_left.mp aj xa xj
      · exact disjoint_left.mp bj xb xj
    · exact disjoint_left.mp cj xc xj
  have left := free F (by simp)
  have right := free G (by simp)
  intro R o
  obtain ⟨x,z,hx,hz,cov,hg,y⟩ :=
    Partners.orient et (fourth K) left (FocusBridge.seven hp rows f g o)
  have xp : x ∈ P := by
    obtain ⟨xf,h⟩ := mem_inter.mp hx
    have xg := hg.resolve_right fun zg => disjoint_left.mp right zg hz
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨xf,xg⟩,(mem_sdiff.mp h).2⟩
  have za : z ∈ A := cov.1.resolve_left fun xa => disjoint_left.mp ap xa xp
  rcases y with xr|zr
  · exact ⟨x,mem_inter.mpr ⟨xr,mem_union_left _ xp⟩⟩
  exact ⟨z,mem_inter.mpr ⟨zr,mem_union_right _ (mem_inter.mpr ⟨(mem_inter.mp hz).2,za⟩)⟩⟩

theorem pairPrice (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (d : D ∈ H) (f : F ∈ H) (g : G ∈ H)
    (room : (D ∩ (F ∪ G)).card + (k+1)/2 ≤ T) :
    2*T < k + 2*((F ∩ G) \ D).card := by
  by_contra! no
  let P := (F ∩ G) \ D
  let J := D ∩ (F ∪ G)
  have dk := un D d
  change k + 2*P.card ≤ 2*T at no
  change J.card + (k+1)/2 ≤ T at room
  obtain ⟨V,jv,vd,cv⟩ := exists_subsuperset_card_eq (s:=J) (t:=D)
    (n:=T-P.card) inter_subset_left (by omega) (by omega)
  obtain ⟨A,a,h⟩ := hr (V ∪ P) (by have := card_union_le V P; omega)
  obtain ⟨av,ap⟩ := disjoint_union_right.mp h
  have hit := squeeze hp hr d f g a (by rwa [un _ a]) (av.mono_right jv) ap
  have pay : T+1 ≤ P.card+(D ∩ A).card :=
    (lower_of_hits hr hit).trans (card_union_le _ _)
  have sub : D ∩ A ⊆ D \ V := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,disjoint_left.mp av (mem_inter.mp hx).2⟩
  have le := card_le_card sub
  rw [card_sdiff_of_subset vd] at le
  omega

theorem sharedPair (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (d : D ∈ H)
    (sub : S ⊆ D) (size : (3*k+3)/4 ≤ S.card)
    (f : F ∈ Contact.avoiding H S) (g : G ∈ Contact.avoiding H S) :
    2*T < k + 2*((F ∩ G) \ D).card := by
  apply pairPrice hp hr un tk d f.1 g.1
  have inc : D ∩ (F ∪ G) ⊆ D \ S := by
    intro x h
    obtain ⟨xd,l⟩ := mem_inter.mp h
    refine mem_sdiff.mpr ⟨xd,?_⟩
    rcases mem_union.mp l with xf|xg
    · exact disjoint_left.mp f.2 xf
    exact disjoint_left.mp g.2 xg
  have le := card_le_card inc
  rw [card_sdiff_of_subset sub,un D d] at le
  omega

#print axioms squeeze
#print axioms pairPrice
#print axioms sharedPair
end Lock
