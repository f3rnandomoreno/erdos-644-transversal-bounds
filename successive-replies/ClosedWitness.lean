import ClosedRegion
import ReviewLinked

/-!
Expose the witness on eight positions. The anchored continuation
can also be kept disjoint from the additional veto, by paying for it
on each of the two remaining moves. Its rows can differ.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r h b N c w k T q j e s t v : ℕ} {Y L E D S F G R X W : Finset α}
variable {K : Frame α} {P : Relation α}

theorem eight (fx : Fixed H D S K k T q) {x : α}
    (h : x ∈ F ∩ G ∩ R ∩ ((E ∩ side K D) \ W)) :
    x ∉ D ∪ W ∧ ∃ z ∈ cut K D, K.covers x z ∧ x ∈ E ∧ x ∈ F ∧ x ∈ G ∧ x ∈ R := by
  obtain ⟨fgr,more⟩ := mem_inter.mp h
  obtain ⟨ex,nw⟩ := mem_sdiff.mp more
  obtain ⟨xe,liveX⟩ := mem_inter.mp ex
  obtain ⟨l,nd⟩ := mem_sdiff.mp liveX
  obtain ⟨z,cov⟩ := (live_mem.mp l).2
  have zd : z ∈ D := by
    have d : x ∈ D ∨ z ∈ D := by rw [← fx.last]; exact cov.2.2.2
    exact d.resolve_left nd
  obtain ⟨fg,xr⟩ := mem_inter.mp fgr
  exact ⟨by simp [nd,nw],z,mem_inter.mpr ⟨endpoint fx.joint.2.1 cov.flip,zd⟩,cov,xe,
    (mem_inter.mp fg).1,(mem_inter.mp fg).2,xr⟩

theorem restrictNext (old : Next H P (s+X.card) (t+X.card) F) :
    Next (Replies H X) P s t F := by
  intro U u
  obtain ⟨G,⟨g,last⟩,d⟩ := old (U ∪ X) (by have := card_union_le U X; omega)
  obtain ⟨gu,gx⟩ := disjoint_union_right.mp d
  refine ⟨G,⟨⟨g,gx⟩,?_⟩,gu⟩
  intro V a
  obtain ⟨R,⟨o,good⟩,dr⟩ := last (V ∪ X) (by have := card_union_le V X; omega)
  obtain ⟨rv,rx⟩ := disjoint_union_right.mp dr
  exact ⟨R,⟨⟨o,rx⟩,good⟩,rv⟩

theorem board (all : Review.Multi H D Y L S T b v) (sub : M ⊆ avoiding H S)
    (X : Finset α) (small : W.card ≤ v) (cap : s+t+2*X.card ≤ b) :
    ∃ B : Board α, B.Covers D (Y ∪ W) ∧ B.x01=L ∧ B.x23=D \ L ∧
      ∀ F ∈ Replies M X, Next (Replies H X) (Live H D (Y ∪ W) B) s t F := by
  obtain ⟨B,_,_,_,cv,x,y,_,_,_,_,_,_,safe⟩ :=
    all W small (s+X.card) (b-(s+X.card)) (by omega)
  refine ⟨B,cv,x,y,?_⟩
  intro F f
  apply restrictNext
  intro I i
  obtain ⟨G,⟨g,last⟩,gi⟩ := safe F (sub f.1) I i
  exact ⟨G,⟨g,fun V a => last V (by omega)⟩,gi⟩

theorem internal (sub : M ⊆ avoiding H S) (f : F ∈ Replies M X) :
    F ∈ H ∧ Disjoint F (S ∪ X) :=
  ⟨(sub f.1).1,disjoint_union_right.mpr ⟨(sub f.1).2,f.2⟩⟩

#print axioms eight
#print axioms restrictNext
#print axioms board
#print axioms internal
end Lock.Closed
