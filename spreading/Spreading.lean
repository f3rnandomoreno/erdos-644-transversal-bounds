import Pressure

/-!
A forced union of four rows and a bound on the six-row minimum.
Fernando Moreno Ruiz, project lead. See paper.tex for provenance and scope.
Every family is a Set of finite rows. The ground type need not be finite.
-/

namespace Spreading
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {A U V X Y Z : Finset α}

/-- Each part omits, respectively, A, U, V. -/
def Colours (A U V X Y Z : Finset α) : Prop :=
  (A ∪ U ∪ V) ⊆ X ∪ Y ∪ Z ∧ Disjoint X A ∧ Disjoint Y U ∧ Disjoint Z V

private theorem bisect (X : Finset α) :
    ∃ L R : Finset α, X ⊆ L ∪ R ∧ L.card = (X.card+1)/2 ∧ R.card = X.card/2 := by
  obtain ⟨L,hL,hc⟩ := exists_subset_card_eq (s := X) (n := (X.card+1)/2) (by omega)
  refine ⟨L, X \ L, ?_, hc, ?_⟩
  · intro x hx
    by_cases h : x ∈ L
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  · rw [card_sdiff_of_subset hL]
    omega

private theorem in_seven (h : P7 H)
    {A U V F G L M : Finset α} (a : A ∈ H) (u : U ∈ H) (v : V ∈ H)
    (f : F ∈ H) (g : G ∈ H) (l : L ∈ H) (m : M ∈ H) :
    ∃ x y : α, (x ∈ A ∨ y ∈ A) ∧ (x ∈ U ∨ y ∈ U) ∧ (x ∈ V ∨ y ∈ V) ∧
       (x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) ∧ (x ∈ L ∨ y ∈ L) ∧ (x ∈ M ∨ y ∈ M) := by
  let W : Finset (Finset α) := {A,U,V,F,G,L,M}
  have sub : (W : Set (Finset α)) ⊆ H := by
    intro E hE
    simp only [W, mem_coe, mem_insert, mem_singleton] at hE
    rcases hE with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have size : W.card ≤ 7 := by
    unfold W
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right (by simp) _)) _)) _)) _)) _)) _)
  obtain ⟨x,y,hxy⟩ := h W sub size
  exact ⟨x,y,hxy A (by simp [W]),hxy U (by simp [W]),hxy V (by simp [W]),
    hxy F (by simp [W]),hxy G (by simp [W]),hxy L (by simp [W]),hxy M (by simp [W])⟩

private theorem same_class {x y : α} (col : Colours A U V X Y Z)
    (a : x ∈ A ∨ y ∈ A) (u : x ∈ U ∨ y ∈ U) (v : x ∈ V ∨ y ∈ V) :
    (x ∈ X ∧ (y ∈ Y ∨ y ∈ Z)) ∨
    (x ∈ Y ∧ (y ∈ X ∨ y ∈ Z)) ∨
    (x ∈ Z ∧ (y ∈ X ∨ y ∈ Y)) := by
  rcases col with ⟨sub,xa,yu,zv⟩
  have hx := @sub x
  have hy := @sub y
  simp only [mem_union] at hx hy
  simp only [disjoint_left] at xa yu zv
  grind

/-- Four extra vetoes. Assign the larger halves labels 12, 13, 23. -/
theorem four_vetoes (hp : P7 H) (hr : Resiste H (T+1))
    (a : A ∈ H) (u : U ∈ H) (v : V ∈ H) (col : Colours A U V X Y Z)
    (size : X.card + Y.card + Z.card < 2*T ∨
      (X.card + Y.card + Z.card = 2*T ∧ X.card%2=0 ∧ Y.card%2=0 ∧ Z.card%2=0)) :
    False := by
  obtain ⟨P,Q,px,pc,qc⟩ := bisect X
  obtain ⟨R,S,ry,rc,sc⟩ := bisect Y
  obtain ⟨J,K,jz,jc,kc⟩ := bisect Z
  obtain ⟨F,f,df⟩ := hr (P ∪ R ∪ K) (by have := tresCard P R K; omega)
  obtain ⟨G,g,dg⟩ := hr (P ∪ S ∪ J) (by have := tresCard P S J; omega)
  obtain ⟨L,l,dl⟩ := hr (Q ∪ R ∪ J) (by have := tresCard Q R J; omega)
  obtain ⟨M,m,dm⟩ := hr (Q ∪ S ∪ K) (by have := tresCard Q S K; omega)
  obtain ⟨x,y,ha,hu,hv,hf,hg,hl,hm⟩ := in_seven hp a u v f g l m
  have hxy := same_class col ha hu hv
  have px1 := @px x
  have px2 := @px y
  have ry1 := @ry x
  have ry2 := @ry y
  have jz1 := @jz x
  have jz2 := @jz y
  simp only [disjoint_left,mem_union] at df dg dl dm px1 px2 ry1 ry2 jz1 jz2
  clear hp hr a u v col ha hu hv f g l m size pc qc rc sc jc kc px ry jz
  grind

private theorem Colours.swap (h : Colours A U V X Y Z) : Colours U A V Y X Z := by
  rcases h with ⟨sub,xa,yu,zv⟩
  rw [union_comm A U,union_comm X Y] at sub
  exact ⟨sub,yu,xa,zv⟩

private theorem Colours.cycle (h : Colours A U V X Y Z) : Colours U V A Y Z X := by
  rcases h with ⟨sub,xa,yu,zv⟩
  refine ⟨?_,yu,zv,xa⟩
  intro x hx
  have hb := @sub x
  simp only [mem_union] at hb hx ⊢
  grind

private theorem Colours.move (h : Colours A U V X Y Z)
    {x : α} (hu : x ∉ U) : Colours A U V (X.erase x) (insert x Y) Z := by
  rcases h with ⟨sub,xa,yu,zv⟩
  refine ⟨?_,xa.mono_left (erase_subset _ _),?_,zv⟩
  · intro y hy
    have := sub hy
    simp only [mem_union,mem_erase,mem_insert] at this ⊢
    grind
  · simp only [disjoint_left,mem_insert] at yu ⊢
    grind

/-- At the tight size, every point of an odd class hits the row
omitted by any other odd class. Otherwise recolour that point. -/
theorem odd_forces (hp : P7 H) (hr : Resiste H (T+1))
    (a : A ∈ H) (u : U ∈ H) (v : V ∈ H) (col : Colours A U V X Y Z)
    (size : X.card + Y.card + Z.card = 2*T) (ox : X.card%2=1) (oy : Y.card%2=1) :
    X ⊆ U := by
  intro x hx
  by_contra hu
  have er := card_erase_of_mem hx
  have nn := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  apply four_vetoes hp hr a u v (col.move hu)
  by_cases hy : x ∈ Y
  · rw [insert_eq_of_mem hy]
    exact .inl (by omega)
  · rw [card_insert_of_notMem hy]
    right
    omega

private theorem missing_point (xz : Disjoint X Z) (zu : Z ⊆ U)
    (big : U.card < X.card + Z.card) : ∃ x ∈ X, x ∉ U := by
  by_contra! h
  have hh := card_le_card (union_subset (show X ⊆ U from h) zu)
  rw [card_union_of_disjoint xz] at hh
  omega

/-- The extra point in odd rank rules out the last parity obstruction. -/
theorem wide_triple (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (margin : 3*k+2 ≤ 4*T)
    (a : A ∈ H) (u : U ∈ H) (v : V ∈ H)
    (dec : A = Y ∪ Z) (cy : Y.card = (k+1)/2) (cz : Z.card = k/2)
    (yu : Disjoint Y U) (zv : Disjoint Z V)
    (odd : k%2=1 → ∃ x ∈ U, x ∉ A ∧ x ∉ V) :
    2*T < (A ∪ U ∪ V).card := by
  let W := A ∪ U ∪ V
  let B := W \ A
  have aw : A ⊆ W := (subset_union_left.trans subset_union_left)
  have cw := card_sdiff_of_subset aw
  change B.card = W.card - A.card at cw
  have ca := un A a
  have cu := un U u
  have cv := un V v
  have caw := card_le_card aw
  have ba : Disjoint B A := sdiff_disjoint
  have ya : Y ⊆ A := dec ▸ subset_union_left
  have za : Z ⊆ A := dec ▸ subset_union_right
  have by' := ba.mono_right ya
  have bz := ba.mono_right za
  have col : Colours A U V B Y Z := by
    refine ⟨?_,ba,yu,zv⟩
    intro x hx
    by_cases ha : x ∈ A
    · rw [dec, mem_union] at ha
      exact ha.elim (fun h => mem_union_left _ (mem_union_right _ h)) (mem_union_right _)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,ha⟩))
  by_contra! small
  change W.card ≤ 2*T at small
  have size : B.card + Y.card + Z.card = 2*T := by
    by_contra ne
    exact four_vetoes hp hr a u v col (.inl (by omega))
  have bu : U.card < B.card + Z.card := by omega
  have bv : V.card < B.card + Y.card := by omega
  by_cases kk : k%2=1
  · obtain ⟨x,xu,xa,xv⟩ := odd kk
    have xb : x ∈ B := mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ xu),xa⟩
    have xz : x ∉ Z := fun z => xa (za z)
    by_cases oz : Z.card%2=1
    · exact xv (odd_forces hp hr a v u col.cycle.cycle.swap
        (by omega) (by omega) oz xb)
    have sub := odd_forces hp hr a u v col size (by omega) (by omega)
    have moved := col.cycle.cycle.swap.move xv
    have er := card_erase_of_mem xb
    have ins := card_insert_of_notMem xz
    have ub := odd_forces hp hr v u a moved.cycle (by omega) (by omega) (by omega)
    have count := card_le_card (union_subset sub (show Z ⊆ U from
      fun t ht => ub (mem_insert_of_mem ht)))
    rw [card_union_of_disjoint bz] at count
    omega
  · by_cases oy : Y.card%2=1
    · have yv := odd_forces hp hr u v a col.cycle (by omega) oy (by omega)
      have zu := odd_forces hp hr v u a col.cycle.swap (by omega) (by omega) oy
      obtain ⟨x,xb,xu⟩ := missing_point bz zu bu
      have xv : x ∈ V := by
        obtain ⟨xw,xa⟩ := mem_sdiff.mp xb
        simp only [W,mem_union] at xw
        grind
      have xy : x ∉ Y := fun hy => disjoint_left.mp by' xb hy
      have er := card_erase_of_mem xb
      have ins := card_insert_of_notMem xy
      have rem := odd_forces hp hr a v u (col.move xu).cycle.cycle.swap
        (by omega) (by omega) (by omega)
      obtain ⟨y,yb,yv'⟩ := missing_point by' yv bv
      exact yv' (rem (mem_erase.mpr ⟨by rintro rfl; contradiction,yb⟩))
    · exact four_vetoes hp hr a u v col (.inr (by omega))

/-- Choose the second reply after the first. In odd rank we forbid
one point of U outside the initial row. -/
private theorem second_reply (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (a : A ∈ H) (u : U ∈ H) (dec : A = Y ∪ Z) (cy : Y.card = (k+1)/2)
    (yu : Disjoint Y U) (cap : Z.card + X.card + k%2 ≤ T) :
    ∃ V ∈ H, Disjoint Z V ∧ Disjoint V X ∧ (k%2=1 → ∃ x ∈ U, x ∉ A ∧ x ∉ V) := by
  have bound := card_union_le Z X
  by_cases odd : k%2=1
  · have ex : ∃ x ∈ U, x ∉ A := by
      by_contra! h
      have ya : Y ⊆ A := dec ▸ subset_union_left
      have hc := card_le_card (union_subset ya (show U ⊆ A from h))
      rw [card_union_of_disjoint yu,un U u,un A a] at hc
      omega
    obtain ⟨x,xu,xa⟩ := ex
    obtain ⟨V,v,dv⟩ := hr (insert x (Z ∪ X)) (by have := card_insert_le x (Z ∪ X); omega)
    rw [disjoint_insert_right,disjoint_union_right] at dv
    exact ⟨V,v,dv.2.1.symm,dv.2.2,fun _ => ⟨x,xu,xa,dv.1⟩⟩
  · obtain ⟨V,v,dv⟩ := hr (Z ∪ X) (by omega)
    rw [disjoint_union_right] at dv
    exact ⟨V,v,dv.1.symm,dv.2,fun h => False.elim (odd h)⟩

/-- Uniform in the prescribed half Y and the common forbidden set X.
This statement uses no six-row minimum. -/
theorem spread (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (a : A ∈ H) (ya : Y ⊆ A)
    (cy : Y.card = (k+1)/2) (cx : X.card + (k+1)/2 ≤ T) :
    ∃ U ∈ H, ∃ V ∈ H, Disjoint U Y ∧ Disjoint V (A \ Y) ∧
      Disjoint U X ∧ Disjoint V X ∧ 2*T < (A ∪ U ∪ V).card := by
  let Z := A \ Y
  have dec : A = Y ∪ Z := (union_sdiff_of_subset ya).symm
  have cz : Z.card = k/2 := by
    unfold Z
    rw [card_sdiff_of_subset ya,un A a]
    omega
  obtain ⟨U,u,du⟩ := hr (Y ∪ X) (by have := card_union_le Y X; omega)
  obtain ⟨uy,ux⟩ := disjoint_union_right.mp du
  obtain ⟨V,v,zv,vx,odd⟩ := second_reply hr un a u dec cy uy.symm (X := X) (by omega)
  exact ⟨U,u,V,v,uy,zv.symm,ux,vx,wide_triple hp hr un margin a u v dec cy cz uy.symm zv odd⟩

/-- The extension applies to every initial pair meeting in at most half
a row, even when the six-row minimum is zero. -/
theorem wide_four (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) {B : Finset α}
    (a : A ∈ H) (b : B ∈ H) (ab : (A ∩ B).card ≤ (k+1)/2) :
    ∃ U ∈ H, ∃ V ∈ H, A ∩ B ∩ U = ∅ ∧
      3*T < (A ∪ B ∪ U ∪ V).card + (k+1)/2 := by
  have ka := un A a
  have kb := un B b
  obtain ⟨Y,iy,ya,cy⟩ := exists_subsuperset_card_eq inter_subset_left ab (by omega)
  have diff := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at diff
  obtain ⟨X,xb,cx⟩ := exists_subset_card_eq (s := B \ A) (n := T-(k+1)/2) (by omega)
  obtain ⟨U,u,V,v,uy,_,ux,vx,w⟩ := spread hp hr un margin a ya cy (X := X) (by omega)
  have small : A ∩ B ∩ U = ∅ := disjoint_iff_inter_eq_empty.mp (uy.symm.mono_left iy)
  have dx : Disjoint X (A ∪ U ∪ V) :=
    disjoint_union_right.mpr ⟨disjoint_union_right.mpr
      ⟨sdiff_disjoint.mono_left xb,ux.symm⟩,vx.symm⟩
  have sub : X ∪ (A ∪ U ∪ V) ⊆ A ∪ B ∪ U ∪ V := by
    intro x hx
    have := @xb x
    simp only [mem_union,mem_sdiff] at this hx ⊢
    grind
  have size := card_le_card sub
  rw [card_union_of_disjoint dx] at size
  exact ⟨U,u,V,v,small,by omega⟩

/-- A row has a distant partner by resistance. -/
theorem distant (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (a : A ∈ H) : ∃ B ∈ H, (A ∩ B).card + T ≤ k := by
  obtain ⟨X,xa,cx⟩ := exists_subset_card_eq (s := A) (n := T) (by rw [un A a]; exact tk)
  obtain ⟨B,b,bx⟩ := hr X (by omega)
  have sub : A ∩ B ⊆ A \ X := fun x hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1,disjoint_left.mp bx (mem_inter.mp hx).2⟩
  have c := card_le_card sub
  rw [card_sdiff_of_subset xa,un A a] at c
  exact ⟨B,b,by omega⟩

/-- The strict inequality 4T - 3k < 2 (3(k-T) - q), without truncated
subtractions. No assumption on active slots, pair count or finiteness of H. -/
theorem strict_pressure (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k)
    {R : Lista α} (mn : Minima H R) (pos : 0 < (quad R).card) :
    10*T + 2*(quad R).card < 9*k := by
  have qsub : quad R ⊆ pago R := fun _ h => paga.mpr (.inl (es_quad.mp h))
  have count := card_le_card qsub
  have charge := cota hr un tk mn
  obtain ⟨A,a,_⟩ := hr ∅ (by simp)
  obtain ⟨B,b,cb⟩ := distant hr un tk a
  obtain ⟨U,u,V,v,small,big⟩ := wide_four hp hr un margin tk a b (by omega)
  have bound := NucleoMenor.amplitud hr un a b u v mn (by omega)
    (by rw [small,empty_inter,card_empty]; exact pos)
  omega

/-- The selection exists and either there are no quadruples or the
strict pressure bound holds. -/
theorem alternative (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (margin : 3*k+2 ≤ 4*T) (tk : T ≤ k) :
    ∃ R : Lista α, Minima H R ∧
      ((quad R).card = 0 ∨ 10*T + 2*(quad R).card < 9*k) := by
  obtain ⟨R,mn⟩ := existe hr un (by omega)
  refine ⟨R,mn,?_⟩
  by_cases zero : (quad R).card=0
  · exact .inl zero
  · exact .inr (strict_pressure hp hr un margin tk mn (by omega))

#print axioms four_vetoes
#print axioms odd_forces
#print axioms wide_triple
#print axioms spread
#print axioms wide_four
#print axioms distant
#print axioms strict_pressure
#print axioms alternative

end Spreading
