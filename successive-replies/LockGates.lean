import LockLate
import EscapeSimultaneous
import ProjectionGrowth

/-!
The earlier unrestricted continuations and the new continuations in
the residual family share their first row and veto. A second statement
starts with a quantitatively escaping row, using the published exterior
theorem. The two exterior sets are kept distinct.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {T k j u v q s t c L : ℕ} {D F S Y Z : Finset α} {R : Lista α}

def Later (H : Set (Finset α)) (D S : Finset α) (k T q : ℕ) :=
  ∀ F ∈ avoiding H S, ∀ M ⊆ avoiding H S, ∀ {j s t : ℕ}, Resiste M (j+1) →
    s+12*t ≤ j → ∀ W : Finset α, 8*(available H D S F k T q ∩ W).card ≤ k →
      Next M (Heavy (available H D S F k T q \ W) (k/104)) s t F

theorem together (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (d : D∈H) (dy : D ⊆ Y) (room : Y.card+2*v+4*u+1 ≤ 2*T) :
    ∃ K : Frame α, ∃ S : Finset α, S ⊆ D ∧ S.card = (3*k+3)/4 ∧
      Fixed H D S K k T (quad R).card ∧ Continuations H D Y S T u v ∧
      Later H D S k T (quad R).card := by
  obtain ⟨K,kd,joint,S,sd,size,full,cont⟩ := Escape.every hp hr un margin tk mn d dy room
  refine ⟨K,S,sd,size,fixed hp hr un (by omega) kd joint full,cont,?_⟩
  intro F f M sub j s t res budget W w
  exact late hp hr un margin tk mn d sd size f sub res budget w

theorem zero (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    (rows : ∀ i, R i ∈ H) (low : ∀ x, (occ R x).card ≤ 3)
    (d : D∈H) (dy : D ⊆ Y) (room : Y.card+2*v+4*u+1 ≤ 2*T) :
    ∃ K : Frame α, ∃ S : Finset α, S ⊆ D ∧ S.card = (3*k+3)/4 ∧
      Fixed H D S K k T 0 ∧ Continuations H D Y S T u v ∧ Later H D S k T 0 := by
  have eq : quad R = ∅ := by
    ext x
    have := low x
    simp only [es_quad,notMem_empty,iff_false]
    omega
  have mn : Minima H R := by
    refine ⟨⟨rows,fun x => (low x).trans (by omega)⟩,?_⟩
    intro P _
    rw [eq,card_empty]
    omega
  simpa only [eq,card_empty] using together hp hr un margin tk mn d dy room

theorem chosen (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) (mn : Minima H R)
    (f : F ∈ H) (budget : Z.card+s+12*t ≤ (4*T-3*k)/4) :
    ∃ D ∈ H, (F ∩ D).card+T ≤ k ∧
      ∃ S ⊆ D, S.card=(3*k+3)/4 ∧ Disjoint F S ∧
      (∃ K : Frame α, Fixed H D S K k T (quad R).card) ∧
      ∀ W : Finset α, 8*(available H D S F k T (quad R).card ∩ W).card ≤ k →
        Next (avoiding H (S ∪ Z)) (Heavy (available H D S F k T (quad R).card \ W)
          (k/104)) s t F := by
  obtain ⟨D,d,far⟩ := Spreading.distant hr un tk f
  have len := card_sdiff_add_card_inter D F
  rw [inter_comm D F,un _ d] at len
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (s:=D \ F) (n:=(3*k+3)/4) (by omega)
  have sd := sub.trans sdiff_subset
  have free : Disjoint F S := disjoint_left.mpr fun _ xf xs => (mem_sdiff.mp (sub xs)).2 xf
  obtain ⟨K,fx,_⟩ := prepare hp hr un margin tk mn d sd size (W:=∅) (by simp; omega)
  have part : avoiding H (S ∪ Z) ⊆ avoiding H S :=
    fun _ e => ⟨e.1,e.2.mono_right subset_union_left⟩
  have res : Resiste (avoiding H (S ∪ Z)) (s+12*t+1) := by
    intro X x
    have := card_union_le S Z
    exact Contact.inherits hr _ X (by omega)
  exact ⟨D,d,far,S,sd,size,free,⟨K,fx⟩,fun _ w =>
    late hp hr un margin tk mn d sd size ⟨f,free⟩ part res le_rfl w⟩

/-- All three rows avoid the initial Z, including the escaping first
row. The later common points lie outside D and W. Their membership
outside Y is not asserted. -/
theorem exterior (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 4*T = 3*k+L) (surplus : 2 ≤ L) (tk : T ≤ k) (mn : Minima H R)
    (ny : Y.card ≤ k+T+c) (small : c < L) (room : 8*L+12*c ≤ k)
    (z : Z.card ≤ (L-c)/5) (budget : Z.card+s+12*t ≤ L/4) :
    ∃ F ∈ H, Disjoint F Z ∧ (L-c)/5 < (F \ Y).card ∧
    ∃ D ∈ H, (F ∩ D).card+T ≤ k ∧
      ∃ S ⊆ D, S.card=(3*k+3)/4 ∧ Disjoint F S ∧
      (∃ K : Frame α, Fixed H D S K k T (quad R).card) ∧
      ∀ W : Finset α, 8*(available H D S F k T (quad R).card ∩ W).card ≤ k →
        Next (avoiding H (S ∪ Z)) (Heavy (available H D S F k T (quad R).card \ W)
          (k/104)) s t F := by
  obtain ⟨F,⟨f,esc⟩,dis⟩ := ExteriorGrowth.equal_threshold hp hr un ny margin surplus small
    room Z (by omega)
  exact ⟨F,f,dis,esc,chosen hp hr un (by omega) tk mn f (by omega)⟩

#print axioms together
#print axioms zero
#print axioms chosen
#print axioms exterior
end Lock
