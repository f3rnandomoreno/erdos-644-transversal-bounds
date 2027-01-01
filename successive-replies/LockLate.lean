import LockFrame

/-!
For a prescribed first reply, each charged common point has an actual
compatible projection. The frame may depend on the point. In contrast
the subfamily, its veto and the fourth row remain fixed.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {T k j q s t : ℕ} {D F G B S W : Finset α} {R : Lista α}

noncomputable def available (H : Set (Finset α)) (D S F : Finset α) (k T q : ℕ) := by
  classical
  exact F.filter fun x => ∃ K : Frame α, Fixed H D S K k T q ∧ x ∈ side K D

theorem mem_available {x : α} : x ∈ available H D S F k T q ↔
    x ∈ F ∧ ∃ K : Frame α, Fixed H D S K k T q ∧ x ∈ side K D := by
  classical
  exact mem_filter

theorem available_sub : available H D S F k T q ⊆ F \ D := by
  intro x h
  obtain ⟨f,K,_,a⟩ := mem_available.mp h
  exact mem_sdiff.mpr ⟨f,(mem_sdiff.mp a).2⟩

theorem witness {x : α} (h : x ∈ F ∩ G ∩ B ∩ (available H D S F k T q \ W)) :
    x ∉ D ∪ W ∧ ∃ K : Frame α, Fixed H D S K k T q ∧
      ∃ z ∈ cut K D, K.covers x z ∧ x ∈ F ∧ x ∈ G ∧ x ∈ B := by
  obtain ⟨fgb,avail⟩ := mem_inter.mp h
  obtain ⟨a,nw⟩ := mem_sdiff.mp avail
  obtain ⟨f,K,fx,hx⟩ := mem_available.mp a
  obtain ⟨l,nd⟩ := mem_sdiff.mp hx
  obtain ⟨z,c⟩ := (live_mem.mp l).2
  have zd : z ∈ D := by
    have d : x ∈ D ∨ z ∈ D := by rw [← fx.last]; exact c.2.2.2
    exact d.resolve_left nd
  exact ⟨by simp [nd,nw],K,fx,z,mem_inter.mpr ⟨endpoint fx.joint.2.1 c.flip,zd⟩,c,f,
    (mem_inter.mp (mem_inter.mp fgb).1).2,(mem_inter.mp fgb).2⟩

theorem availablePair (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (d : D ∈ H)
    (sd : S ⊆ D) (size : S.card=(3*k+3)/4)
    (f : F ∈ avoiding H S) (g : G ∈ avoiding H S) :
    2*T < k + 2*(G ∩ available H D S F k T (quad R).card).card := by
  by_contra! no
  obtain ⟨K,fx,_,_,all⟩ := prepare hp hr un margin tk mn d sd size no
  obtain ⟨x,hx⟩ := all F f G g
  obtain ⟨u,n⟩ := mem_sdiff.mp hx
  obtain ⟨fg,l⟩ := mem_inter.mp u
  obtain ⟨xf,xg⟩ := mem_inter.mp fg
  rw [fx.last] at l
  exact n (mem_inter.mpr ⟨xg,mem_available.mpr ⟨xf,K,fx,l⟩⟩)

/-- The first member need not belong to M. The two later rows must.
One may remove any W after the first row is known. -/
theorem late (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R) (d : D ∈ H)
    (sd : S ⊆ D) (size : S.card=(3*k+3)/4)
    (f : F ∈ avoiding H S) (subM : M ⊆ avoiding H S) (res : Resiste M (j+1))
    (budget : s+12*t ≤ j) (small : 8*(available H D S F k T (quad R).card ∩ W).card ≤ k) :
    Next M (Heavy (available H D S F k T (quad R).card \ W) (k/104)) s t F := by
  let L := available H D S F k T (quad R).card
  change 8*(L ∩ W).card ≤ k at small
  have lf : L ⊆ F := available_sub.trans sdiff_subset
  have lf' := card_le_card lf
  rw [un _ f.1] at lf'
  have eq := card_sdiff_add_card_inter L W
  let h := (2*T+2-k)/2 - (L ∩ W).card
  apply fromFirst res (sdiff_subset.trans lf) (n:=12) (h:=h) _ budget
  · rw [charge_eq,show charge 0 1 (12+1)=78 by decide]
    unfold h
    omega
  intro G g
  have wide : 2*T < k+2*(G ∩ L).card := availablePair hp hr un margin tk mn d sd size f (subM g)
  have cut : G ∩ L ⊆ G ∩ (L \ W) ∪ (L ∩ W) := by
    intro x h'
    simp only [mem_inter,mem_union,mem_sdiff] at h' ⊢
    tauto
  have le := (card_le_card cut).trans (card_union_le _ _)
  unfold h
  change _ ≤ (G ∩ (L \ W)).card
  omega

#print axioms witness
#print axioms availablePair
#print axioms late
end Lock
