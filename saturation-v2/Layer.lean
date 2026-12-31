import Pressure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Ordered pairs are counted in both directions. A diagonal pair cannot
cover an admissible six-list. Both orders give the same second minimum. -/
namespace Layer
open Finset Seis Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {G A B C Y Z : Finset α} {R : Lista α} {d l k T : ℕ}

noncomputable def pairs (G : Finset α) (R : Lista α) : Finset (α × α) := by
  classical
  exact (G ×ˢ G).filter fun z => Par R z.1 z.2

omit [DecidableEq α] in
@[simp] theorem pair_iff {x y : α} :
    (x,y) ∈ pairs G R ↔ x ∈ G ∧ y ∈ G ∧ Par R x y := by
  classical
  simp only [pairs,mem_filter,mem_product,and_assoc]

def Best (H : Set (Finset α)) (G : Finset α) (R : Lista α) : Prop :=
  Minima H R ∧ ∀ S, Corta H S → (quad S).card = (quad R).card →
    (pairs G R).card ≤ (pairs G S).card

theorem lower (bound : ∀ F ∈ H, F ⊆ G ∧ F.card = 4*d+l)
    (n : G.card = 7*d+2*l) (ok : Corta H R) :
    3*d ≤ (quad R).card := by
  have b : base R ⊆ G := by
    intro x h
    obtain ⟨i,_,u⟩ := mem_biUnion.mp h
    exact (bound _ (ok.1 i)).1 u
  have total := incidencias (R := R) (fun i => (bound _ (ok.1 i)).2) univ
  simp only [seis,univ_inter] at total
  have t := sum_le_sum (s := base R) (fun x _ =>
    show (occ R x).card ≤ 3 + if x ∈ quad R then 1 else 0 by
      have := ok.2 x
      simp only [es_quad]
      split <;> omega)
  have f : (base R).filter (fun x => x ∈ quad R) = quad R := by
    ext x
    rw [mem_filter]
    exact ⟨And.right,fun e => ⟨(mem_filter.mp e).1,e⟩⟩
  rw [sum_add_distrib,← card_filter,f,sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have := card_le_card b
  omega

theorem isFull (bound : ∀ F ∈ H, F ⊆ G ∧ F.card = k)
    (n : G.card = k+T) (res : Resiste H (T+1)) :
    ∀ F, F ⊆ G → F.card = k → F ∈ H := by
  intro F sub size
  have := card_sdiff_add_card_eq_card sub
  obtain ⟨U,u,miss⟩ := res (G \ F) (by omega)
  have hu := bound _ u
  have inc : U ⊆ F := by
    intro x hx
    by_contra hn
    exact disjoint_left.mp miss hx (mem_sdiff.mpr ⟨hu.1 hx,hn⟩)
  rwa [← eq_of_subset_of_card_le inc (by omega)]

theorem pairLower (bound : ∀ F ∈ H, F ⊆ G ∧ F.card = 4*d+l)
    (n : G.card = 7*d+2*l) (ok : Corta H R) (active : (act R).card = 4) :
    2*(3*d)*(4*d) ≤ (pairs G R).card := by
  have q := lower bound n ok
  have ins : quad R ⊆ G := by
    intro x hx
    obtain ⟨i,_,u⟩ := mem_biUnion.mp (show x ∈ base R from (mem_filter.mp hx).1)
    exact (bound _ (ok.1 i)).1 u
  have sr (i : Idx) (hi : i ∈ inact R) : Disjoint (quad R) (R i) := by
    refine disjoint_left.mpr ?_
    intro x a b
    exact (mem_sdiff.mp hi).2 (incluye a (mem_occ.mpr b))
  have card : (inact R).card = 2 := by have := seis_act R; omega
  obtain ⟨i,j,ne,ij⟩ := card_eq_two.mp card
  have ii : i ∈ inact R := by rw [ij];simp
  have jj : j ∈ inact R := by rw [ij];simp
  have I := bound _ (ok.1 i)
  have J := bound _ (ok.1 j)
  let L := R i ∩ R j
  have sub : quad R ∪ (R i ∪ R j) ⊆ G := union_subset ins (union_subset I.1 J.1)
  have c := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨sr i ii,sr j jj⟩)] at c
  have lc : 4*d ≤ L.card := by
    have := card_union_add_card_inter (R i) (R j)
    dsimp [L]
    omega
  have cross {x y : α} (xq : x ∈ quad R) (yl : y ∈ L) : Par R x y := by
    have occup := eq_of_subset_of_card_le (incluye xq) (by rw [active,es_quad.mp xq])
    intro a
    by_cases ha : a ∈ act R
    · exact Or.inl (mem_occ.mp (by rwa [occup]))
    have ai : a ∈ inact R := mem_sdiff.mpr ⟨mem_univ _,ha⟩
    rw [ij,mem_insert,mem_singleton] at ai
    obtain ⟨yi,yj⟩ := mem_inter.mp yl
    rcases ai with rfl|rfl <;> exact Or.inr (by assumption)
  have ls : L ⊆ G := inter_subset_left.trans I.1
  have inc : (quad R ×ˢ L) ∪ (L ×ˢ quad R) ⊆ pairs G R := by
    rintro ⟨x,y⟩ h
    simp only [mem_union,mem_product] at h
    rcases h with ⟨a,b⟩ | ⟨a,b⟩
    · exact pair_iff.mpr ⟨ins a,ls b,cross a b⟩
    · exact pair_iff.mpr ⟨ls a,ins b,fun t => (cross b a t).symm⟩
  have di : Disjoint (quad R ×ˢ L) (L ×ˢ quad R) := by
    refine disjoint_left.mpr ?_
    intro z h g
    exact disjoint_left.mp (sr i ii) (mem_product.mp h).1 (mem_inter.mp (mem_product.mp g).1).1
  have p := card_le_card inc
  rw [card_union_of_disjoint di,card_product,card_product,Nat.mul_comm L.card] at p
  nlinarith only [p,Nat.mul_le_mul q lc]

/- Successive cuts ensure disjointness. -/
theorem cut (S : Finset α) (m n : ℕ) (size : S.card = m+n) :
    ∃ U V : Finset α, U.card = m ∧ V.card = n ∧ Disjoint U V ∧ U ∪ V = S := by
  obtain ⟨U,sub,c⟩ := exists_subset_card_eq (s:=S) (n:=m) (by omega)
  refine ⟨U,S \ U,c,?_,disjoint_sdiff_self_right,union_sdiff_of_subset sub⟩
  have := card_sdiff_add_card_eq_card sub
  omega

def twinned (A B C Y Z : Finset α) (i : Idx) : Finset α :=
  if i = 0 then B ∪ C ∪ Y else
  if i = 1 then B ∪ C ∪ Z else
  if i = 2 then A ∪ C ∪ Y else
  if i = 3 then A ∪ C ∪ Z else
  if i = 4 then A ∪ B ∪ Y else A ∪ B ∪ Z

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1500000 in
theorem competitor (n : G.card = 7*d+2*l)
    (full : ∀ F, F ⊆ G → F.card = 4*d+l → F ∈ H) :
    ∃ S, Corta H S ∧ (quad S).card = 3*d ∧
      (pairs G S).card ≤ 6*d*d + 2*(2*d+l)*(2*d+l) := by
  obtain ⟨Q,W,cq,hw,qw,tot⟩ := cut G (3*d) (2*(2*d+l)) (by omega)
  obtain ⟨A,M,ca,cm,am,aq⟩ := cut Q d (2*d) (by omega)
  obtain ⟨B,C,cb,cc,bc,bm⟩ := cut M d d (by omega)
  obtain ⟨Y,Z,cy,cz,yz,yw⟩ := cut W (2*d+l) (2*d+l) (by omega)
  subst G M Q W
  obtain ⟨ab,ac⟩ := disjoint_union_right.mp am
  obtain ⟨aw,bw,cw⟩ := (show Disjoint A (Y ∪ Z) ∧ Disjoint B (Y ∪ Z) ∧ Disjoint C (Y ∪ Z) by
    simpa only [disjoint_union_left] using qw)
  obtain ⟨ay,az⟩ := disjoint_union_right.mp aw
  obtain ⟨byy,bz⟩ := disjoint_union_right.mp bw
  obtain ⟨cyy,czz⟩ := disjoint_union_right.mp cw
  let S := twinned A B C Y Z
  let Q := A ∪ (B ∪ C)
  let G := Q ∪ (Y ∪ Z)
  have rows : ∀ i, S i ∈ H := by
    intro i
    apply full
    · change S i ⊆ G
      intro x
      fin_cases i <;> simp [S,twinned,G,Q] <;> grind
    · have h {P R D : Finset α} (e1 : P.card = d) (e2 : R.card = d)
          (e3 : D.card = 2*d+l) (dp : Disjoint P R) (pd : Disjoint P D) (rd : Disjoint R D) :
          (P ∪ R ∪ D).card = 4*d+l := by
        rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨pd,rd⟩),card_union_of_disjoint dp]
        omega
      fin_cases i <;> simp [S,twinned,← union_assoc] <;> apply h <;> assumption
  have ma (x : α) (hx : x ∈ A) : occ S x = {2,3,4,5} := by
    have nb := disjoint_left.mp ab hx
    have nc := disjoint_left.mp ac hx
    have ny := disjoint_left.mp ay hx
    have nz := disjoint_left.mp az hx
    ext i
    fin_cases i <;> simp [S,twinned,hx,nb,nc,ny,nz]
  have mb (x : α) (hx : x ∈ B) : occ S x = {0,1,4,5} := by
    have na := disjoint_left.mp ab.symm hx
    have nc := disjoint_left.mp bc hx
    have ny := disjoint_left.mp byy hx
    have nz := disjoint_left.mp bz hx
    ext i
    fin_cases i <;> simp [S,twinned,hx,na,nc,ny,nz]
  have mc (x : α) (hx : x ∈ C) : occ S x = {0,1,2,3} := by
    have na := disjoint_left.mp ac.symm hx
    have nb := disjoint_left.mp bc.symm hx
    have ny := disjoint_left.mp cyy hx
    have nz := disjoint_left.mp czz hx
    ext i
    fin_cases i <;> simp [S,twinned,hx,na,nb,ny,nz]
  have my (x : α) (hx : x ∈ Y) : occ S x = {0,2,4} := by
    have na := disjoint_left.mp ay.symm hx
    have nb := disjoint_left.mp byy.symm hx
    have nc := disjoint_left.mp cyy.symm hx
    have nz := disjoint_left.mp yz hx
    ext i
    fin_cases i <;> simp [S,twinned,hx,na,nb,nc,nz]
  have mz (x : α) (hx : x ∈ Z) : occ S x = {1,3,5} := by
    have na := disjoint_left.mp az.symm hx
    have nb := disjoint_left.mp bz.symm hx
    have nc := disjoint_left.mp czz.symm hx
    have ny := disjoint_left.mp yz.symm hx
    ext i
    fin_cases i <;> simp [S,twinned,hx,na,nb,nc,ny]
  have de (x : α) : (occ S x).card ≤ 4 ∧ ((occ S x).card = 4 ↔ x ∈ Q) := by
    by_cases q : x ∈ Q
    · have dq : (occ S x).card = 4 := by
        rcases mem_union.mp q with a|m
        · rw [ma _ a];decide
        rcases mem_union.mp m with b|c
        · rw [mb _ b];decide
        · rw [mc _ c];decide
      exact ⟨dq.le,iff_of_true dq q⟩
    have da : (occ S x).card < 4 := by
      by_cases y : x ∈ Y
      · rw [my _ y];decide
      by_cases z : x ∈ Z
      · rw [mz _ z];decide
      simp only [Q,mem_union,not_or] at q
      have empty : occ S x = ∅ := by
        ext i
        fin_cases i <;> simp [S,twinned,q.1,q.2.1,q.2.2,y,z]
      rw [empty];decide
    exact ⟨da.le,iff_of_false (ne_of_lt da) q⟩
  have eq : quad S = Q := by ext x;rw [es_quad,(de x).2]
  refine ⟨S,⟨rows, fun x => (de x).1⟩,?_,?_⟩
  · rw [eq]; exact cq
  have cover {x y : α} (e : Par S x y) : (univ : Finset Idx) ⊆ occ S x ∪ occ S y := by
    intro i _
    simpa using e i
  have inc : pairs G S ⊆
      (A ×ˢ (B ∪ C)) ∪ (B ×ˢ (A ∪ C)) ∪ (C ×ˢ (A ∪ B)) ∪ (Y ×ˢ Z) ∪ (Z ×ˢ Y) := by
    rintro ⟨x,y⟩ h
    obtain ⟨xg,yg,p⟩ := pair_iff.mp h
    have e := cover p
    simp only [G,Q,mem_union] at xg yg
    simp only [mem_union,mem_product]
    rcases xg with (xa|xb|xc)|xy|xz
    · rw [ma _ xa] at e
      rcases yg with (ya|yb|yc)|yy|yz'
      · rw [ma _ ya] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · exact .inl (.inl (.inl (.inl ⟨xa,.inl yb⟩)))
      · exact .inl (.inl (.inl (.inl ⟨xa,.inr yc⟩)))
      · rw [my _ yy] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mz _ yz'] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
    · rw [mb _ xb] at e
      rcases yg with (ya|yb|yc)|yy|yz'
      · exact .inl (.inl (.inl (.inr ⟨xb,.inl ya⟩)))
      · rw [mb _ yb] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · exact .inl (.inl (.inl (.inr ⟨xb,.inr yc⟩)))
      · rw [my _ yy] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mz _ yz'] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
    · rw [mc _ xc] at e
      rcases yg with (ya|yb|yc)|yy|yz'
      · exact .inl (.inl (.inr ⟨xc,.inl ya⟩))
      · exact .inl (.inl (.inr ⟨xc,.inr yb⟩))
      · rw [mc _ yc] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [my _ yy] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mz _ yz'] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
    · rw [my _ xy] at e
      rcases yg with (ya|yb|yc)|yy|yz'
      · rw [ma _ ya] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mb _ yb] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mc _ yc] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [my _ yy] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · exact .inl (.inr ⟨xy,yz'⟩)
    · rw [mz _ xz] at e
      rcases yg with (ya|yb|yc)|yy|yz'
      · rw [ma _ ya] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mb _ yb] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · rw [mc _ yc] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
      · exact .inr ⟨xz,yy⟩
      · rw [mz _ yz'] at e; exfalso; exact (of_decide_eq_false (by rfl)) e
  have five (L M N P D : Finset (α × α)) :
      (L ∪ M ∪ N ∪ P ∪ D).card ≤ L.card + M.card + N.card + P.card + D.card := by
    exact (card_union_le _ _).trans (Nat.add_le_add_right
      ((card_union_le _ _).trans (Nat.add_le_add_right
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _)) _)
  have h := (card_le_card inc).trans (five _ _ _ _ _)
  rw [card_product,card_product,card_product,card_product,card_product,
      card_union_of_disjoint bc,card_union_of_disjoint ac,card_union_of_disjoint ab,
      ca,cb,cc,cy,cz] at h
  exact h.trans (by apply le_of_eq; ring)

/-- Any ground set of size k+T, with the original resistance and rank.
The second minimum must range over all first minimizers. -/
theorem noFour (bound : ∀ F ∈ H, F ⊆ G ∧ F.card = 4*d+l)
    (n : G.card = 7*d+2*l) (res : Resiste H (3*d+l+1)) (small : l < d)
    (best : Best H G R) : (quad R).card = 3*d ∧ (act R).card ≠ 4 := by
  have full := isFull bound (T:=3*d+l) (by omega) res
  obtain ⟨S,ok,cost,num⟩ := competitor n full
  have h1 := lower bound n best.1.1
  have h2 := best.1.2 S ok
  have q : (quad R).card = 3*d := by omega
  refine ⟨q,fun four => ?_⟩
  have lo := pairLower bound n best.1.1 four
  have hi := best.2 S ok (by omega)
  have strict := Nat.mul_self_lt_mul_self (show 2*d+l < 3*d by omega)
  nlinarith only [lo,hi,num,strict]

theorem reviewedLayer (m : ℕ) (large : 2 ≤ m)
    (n : G.card = 7*m+2)
    (best : Best {F | F ⊆ G ∧ F.card = 4*m+1} G R) :
    (quad R).card = 3*m ∧ (act R).card ≠ 4 := by
  apply noFour (d:=m) (l:=1) (fun _ h => h) (by omega) _ (by omega) best
  intro V small
  have c := card_sdiff_add_card_inter G V
  have v := card_le_card (inter_subset_right (s₁:=G) (s₂:=V))
  obtain ⟨U,u,cnt⟩ := exists_subset_card_eq (s:=G \ V) (n:=4*m+1) (by omega)
  exact ⟨U,⟨u.trans sdiff_subset,cnt⟩,disjoint_left.mpr fun _ x => (mem_sdiff.mp (u x)).2⟩

#print axioms lower
#print axioms isFull
#print axioms pairLower
#print axioms competitor
#print axioms noFour
#print axioms reviewedLayer
end Layer
