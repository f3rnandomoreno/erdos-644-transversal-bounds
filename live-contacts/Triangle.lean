import Pressure

/-!
Three vetoes for three products with a common core.
All capacities count actual points. The spare points are assigned only
after the product constraints have been met.
-/

namespace Contact
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {T : ℕ}
variable {J P Q R X Y Z D L M N : Finset α}

def Blocked (L M N : Finset α) (x y : α) : Prop :=
  (x ∈ L ∧ y ∈ L) ∨ (x ∈ M ∧ y ∈ M) ∨ (x ∈ N ∧ y ∈ N)

def Product (L M N P X : Finset α) : Prop :=
  ∀ x ∈ P, ∀ y ∈ X, Blocked L M N x y

def Packed (T : ℕ) (J D P X Q Y R Z : Finset α) : Prop :=
  ∃ L M N : Finset α, L.card ≤ T ∧ M.card ≤ T ∧ N.card ≤ T ∧
    Product L M N J D ∧ Product L M N P X ∧
    Product L M N Q Y ∧ Product L M N R Z

omit [DecidableEq α] in
theorem Packed.swap (p : Packed T J D P X Q Y R Z) : Packed T J D Q Y P X R Z := by
  obtain ⟨l,m,n,a,b,c,d,e,f,g⟩ := p
  exact ⟨l,m,n,a,b,c,d,f,e,g⟩

omit [DecidableEq α] in
theorem Packed.rev (p : Packed T J D P X Q Y R Z) : Packed T J D P X R Z Q Y := by
  obtain ⟨l,m,n,a,b,c,d,e,f,g⟩ := p
  exact ⟨l,m,n,a,b,c,d,e,g,f⟩

private theorem extend (s : L.card + M.card + N.card + D.card ≤ 3*T)
    (l : L.card ≤ T) (m : M.card ≤ T) (n : N.card ≤ T) :
    ∃ U V W : Finset α, U.card ≤ T ∧ V.card ≤ T ∧ W.card ≤ T ∧
      L ⊆ U ∧ M ⊆ V ∧ N ⊆ W ∧ D ⊆ U ∪ V ∪ W := by
  obtain ⟨A,ad,ac⟩ := exists_subset_card_eq (s := D)
    (n := min D.card (T-L.card)) (min_le_left _ _)
  obtain ⟨B,bd,bc⟩ := exists_subset_card_eq (s := D \ A)
    (n := min (D \ A).card (T-M.card)) (min_le_left _ _)
  have := card_sdiff_of_subset ad
  have := card_sdiff_of_subset bd
  refine ⟨L ∪ A, M ∪ B, N ∪ ((D \ A) \ B), ?_, ?_, ?_,
    subset_union_left, subset_union_left, subset_union_left, ?_⟩
  · have := card_union_le L A
    omega
  · have := card_union_le M B
    omega
  · have := card_union_le N ((D \ A) \ B)
    omega
  · intro x hx
    simp only [mem_union,mem_sdiff]
    grind

theorem finish {F : Finset α}
    (l : L.card ≤ T) (m : M.card ≤ T) (n : N.card ≤ T)
    (s : L.card + M.card + N.card + F.card ≤ 3*T)
    (jl : J ⊆ L) (jm : J ⊆ M) (jn : J ⊆ N)
    (d : D ⊆ L ∪ M ∪ N ∪ F)
    (p : Product L M N P X) (q : Product L M N Q Y) (r : Product L M N R Z) :
    Packed T J D P X Q Y R Z := by
  obtain ⟨U,V,W,a,b,c,lu,mv,nw,ff⟩ := extend s l m n
  have mono {E G : Finset α} (z : Product L M N E G) : Product U V W E G := by
    intro x hx y hy
    rcases z x hx y hy with h|h|h
    · exact .inl ⟨lu h.1,lu h.2⟩
    · exact .inr (.inl ⟨mv h.1,mv h.2⟩)
    · exact .inr (.inr ⟨nw h.1,nw h.2⟩)
  refine ⟨U,V,W,a,b,c,?_,mono p,mono q,mono r⟩
  intro x hx y hy
  have dy := d hy
  have lu' := @lu y
  have mv' := @mv y
  have nw' := @nw y
  have fy := @ff y
  have ux := lu (jl hx)
  have vx := mv (jm hx)
  have wx := nw (jn hx)
  simp only [mem_union] at dy fy
  unfold Blocked
  grind

/-- Inclusion-exclusion upper bound when the common part is prescribed. -/
theorem merge_card (jp : J ⊆ P) (jq : J ⊆ Q) :
    (P ∪ Q).card + J.card ≤ P.card + Q.card := by
  have : J ⊆ P ∩ Q := by intro x h; exact mem_inter.mpr ⟨jp h,jq h⟩
  have := card_le_card this
  have := card_union_add_card_inter P Q
  omega

theorem split_two {a b : ℕ} (size : X.card ≤ a+b) :
    ∃ E F : Finset α, X ⊆ E ∪ F ∧ E.card ≤ a ∧ F.card ≤ b ∧ E.card + F.card = X.card := by
  obtain ⟨E,ex,ec⟩ := exists_subset_card_eq (s := X) (n := min a X.card) (min_le_right _ _)
  have := card_sdiff_of_subset ex
  have := card_le_card ex
  exact ⟨E,X \ E,(union_sdiff_of_subset ex).symm.subset,by omega,by omega,by omega⟩

/-- The arithmetic and incidence assumptions needed for the allocation.
D is the fourth row. F consists of its unassigned points. -/
structure Data (T : ℕ) (J D F P X Q Y R Z : Finset α) : Prop where
  jp : J ⊆ P
  jq : J ⊆ Q
  jr : J ⊆ R
  all : D ⊆ X ∪ Y ∪ Z ∪ F
  px : 2*P.card + X.card ≤ 2*T
  qy : 2*Q.card + Y.card ≤ 2*T
  rz : 2*R.card + Z.card ≤ 2*T
  tot : X.card + Y.card + Z.card + F.card + P.card + Q.card + R.card ≤ 3*T
  zcap : P.card + Q.card + R.card ≤ T + 2*J.card
  pq : X.card + Y.card + Z.card + F.card + 2*P.card + 2*Q.card + R.card ≤ 3*T + 2*J.card
  pr : X.card + Y.card + Z.card + F.card + 2*P.card + Q.card + 2*R.card ≤ 3*T + 2*J.card
  qr : X.card + Y.card + Z.card + F.card + P.card + 2*Q.card + 2*R.card ≤ 3*T + 2*J.card

variable {F : Finset α}

theorem Data.swap (s : Data T J D F P X Q Y R Z) : Data T J D F Q Y P X R Z := by
  rcases s with ⟨jp,jq,jr,d,px,qy,rz,tot,zcap,pq,pr,qr⟩
  refine ⟨jq,jp,jr,?_,qy,px,rz,by omega,by omega,by omega,by omega,by omega⟩
  rwa [union_comm Y X]

theorem Data.rev (s : Data T J D F P X Q Y R Z) : Data T J D F P X R Z Q Y := by
  rcases s with ⟨jp,jq,jr,d,px,qy,rz,tot,zcap,pq,pr,qr⟩
  refine ⟨jp,jr,jq,?_,px,rz,qy,by omega,by omega,by omega,by omega,by omega⟩
  rwa [union_right_comm X Z Y]

private theorem ordinary (s : Data T J D F P X Q Y R Z)
    (a : P.card + X.card ≤ T) (b : Q.card + Y.card ≤ T) (c : R.card + Z.card ≤ T) :
    Packed T J D P X Q Y R Z := by
  have h := s.tot
  have l := card_union_le P X
  have m := card_union_le Q Y
  have n := card_union_le R Z
  refine finish (L:=P ∪ X) (M:=Q ∪ Y) (N:=R ∪ Z) (F:=F)
    (by omega) (by omega) (by omega) (by omega)
    (s.jp.trans subset_union_left) (s.jq.trans subset_union_left)
    (s.jr.trans subset_union_left) ?_ ?_ ?_ ?_
  · intro x hx
    have := s.all hx
    simp only [mem_union] at this ⊢
    grind
  all_goals intro x hx y hy; simp only [Blocked,mem_union]; grind

private theorem two_large (s : Data T J D F P X Q Y R Z)
    (a : T < P.card + X.card) (b : T < Q.card + Y.card) :
    Packed T J D P X Q Y R Z := by
  have px := s.px
  have qy := s.qy
  obtain ⟨U,ux,uc⟩ := exists_subset_card_eq (s:=X) (n:=T-P.card) (by omega)
  obtain ⟨V,vy,vc⟩ := exists_subset_card_eq (s:=Y) (n:=T-Q.card) (by omega)
  let N := P ∪ Q ∪ R ∪ (X \ U) ∪ (Y \ V) ∪ Z
  have n : N.card + F.card ≤ T := by
    have := merge_card s.jp s.jq
    have := merge_card (s.jp.trans (subset_union_left (s₂:=Q))) s.jr
    have := card_union_le (P ∪ Q ∪ R) (X \ U)
    have := card_union_le (P ∪ Q ∪ R ∪ (X \ U)) (Y \ V)
    have := card_union_le (P ∪ Q ∪ R ∪ (X \ U) ∪ (Y \ V)) Z
    have := card_sdiff_of_subset ux
    have := card_sdiff_of_subset vy
    have := s.pq
    unfold N
    omega
  have l := card_union_le P U
  have m := card_union_le Q V
  refine finish (L:=P ∪ U) (M:=Q ∪ V) (N:=N) (F:=F)
    (by omega) (by omega) (by omega) (by omega)
    (s.jp.trans subset_union_left) (s.jq.trans subset_union_left) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have := s.jp hx
    simp only [N,mem_union]
    grind
  · intro x hx
    have := s.all hx
    simp only [N,mem_union,mem_sdiff] at this ⊢
    grind
  all_goals intro x hx y hy; simp only [N,Blocked,mem_union,mem_sdiff]; grind

/-- One overloaded product P × X. Q and R are oriented so Q fits next
to both left sides. Copy R only if a positive part of Z must move. -/
private theorem oriented (s : Data T J D F P X Q Y R Z)
    (a : T < P.card + X.card) (ok : Q.card + R.card + Y.card ≤ T + J.card) :
    Packed T J D P X Q Y R Z := by
  let L := Q ∪ R ∪ Y
  let e := Q.card + R.card + Y.card + Z.card - (T + J.card)
  have ep : e ≤ Z.card := by unfold e; omega
  obtain ⟨V,vz,vc⟩ := exists_subset_card_eq (s:=Z) (n:=e) ep
  let W := if e = 0 then ∅ else R
  have zero : e = 0 → V = ∅ := by intro h; exact card_eq_zero.mp (vc.trans h)
  let B := P ∪ W ∪ V
  have fits : (L ∪ (Z \ V)).card ≤ T ∧ B.card ≤ T ∧ P.card ≤ T ∧
      (L ∪ (Z \ V)).card + B.card + P.card + X.card + F.card ≤ 3*T ∧
      B.card + P.card + X.card ≤ 2*T := by
    have lc := merge_card s.jq s.jr
    have lc1 := card_union_le (Q ∪ R) Y
    have lc2 := card_union_le L (Z \ V)
    have sub := card_sdiff_of_subset vz
    have vb := card_union_le (P ∪ W) V
    have px := s.px
    have pr := s.pr
    have jr := card_le_card s.jr
    by_cases h : e=0
    · have h' := zero h
      simp only [W,B,L,h,h',ite_true,union_empty,sdiff_empty] at lc2 vb ⊢
      unfold e at h
      omega
    · have m := merge_card s.jp s.jr
      simp only [W,B,L,h,ite_false] at lc2 vb ⊢
      unfold e at h vc
      omega
  obtain ⟨U,U',uu,uc,uc',eq⟩ := split_two (X:=X) (a:=T-B.card) (b:=T-P.card) (by omega)
  have mb := card_union_le B U
  have np := card_union_le P U'
  refine finish (L:=L ∪ (Z \ V)) (M:=B ∪ U) (N:=P ∪ U') (F:=F)
    fits.1 (by omega) (by omega) (by omega) ?_ ?_ (s.jp.trans subset_union_left) ?_ ?_ ?_ ?_
  · intro x hx
    have := s.jq hx
    simp only [L,mem_union]
    grind
  · intro x hx
    have := s.jp hx
    simp only [B,mem_union]
    grind
  · intro x hx
    have := s.all hx
    have ux := @uu x
    simp only [L,B,mem_union,mem_sdiff] at this ux ⊢
    grind
  · intro x hx y hy
    have := uu hy
    simp only [L,B,Blocked,mem_union,mem_sdiff] at this ⊢
    grind
  · intro x hx y hy
    simp only [L,B,Blocked,mem_union,mem_sdiff]
    grind
  · intro x hx y hy
    by_cases h : e=0
    · have := zero h
      simp only [L,B,Blocked,mem_union,mem_sdiff,this,notMem_empty]
      grind
    · simp only [L,B,W,h,ite_false,Blocked,mem_union,mem_sdiff]
      grind

private theorem first_large (s : Data T J D F P X Q Y R Z)
    (a : T < P.card + X.card) : Packed T J D P X Q Y R Z := by
  by_cases b : T < Q.card + Y.card
  · exact two_large s a b
  by_cases c : T < R.card + Z.card
  · exact (two_large s.rev a c).rev
  have := s.qr
  by_cases h : Q.card + R.card + Y.card ≤ T + J.card
  · exact oriented s a h
  · exact (oriented s.rev a (by omega)).rev

theorem pack (s : Data T J D F P X Q Y R Z) : Packed T J D P X Q Y R Z := by
  by_cases a : T < P.card + X.card
  · exact first_large s a
  by_cases b : T < Q.card + Y.card
  · exact (first_large s.swap b).swap
  by_cases c : T < R.card + Z.card
  · exact (first_large s.rev.swap c).swap.rev
  exact ordinary s (by omega) (by omega) (by omega)

#print axioms pack
end Contact



/-!
The three-row argument of Energy for an arbitrary integral veto budget.
g is scaled so that the right side before adding the core is g / 75.
The proof never rounds a fractional set size.
-/

namespace Contact
open Finset Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {T k g : ℕ} {H : Set (Finset α)}
variable {A B C D E F G P Q R J U : Finset α}

private theorem seven (h : P7 H)
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H)
    (e : E ∈ H) (f : F ∈ H) (g' : G ∈ H) :
    ∃ x y : α, (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B) ∧ (x ∈ C ∨ y ∈ C) ∧
       (x ∈ D ∨ y ∈ D) ∧ (x ∈ E ∨ y ∈ E) ∧ (x ∈ F ∨ y ∈ F) ∧ (x ∈ G ∨ y ∈ G) := by
  let W : Finset (Finset α) := {A,B,C,D,E,F,G}
  have sub : (W : Set (Finset α)) ⊆ H := by
    intro V hV
    simp only [W, mem_coe, mem_insert, mem_singleton] at hV
    rcases hV with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have size : W.card ≤ 7 := by
    unfold W
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right (by simp) _)) _)) _)) _)) _)) _)
  obtain ⟨x,y,hxy⟩ := h W sub size
  exact ⟨x,y,hxy A (by simp [W]),hxy B (by simp [W]),hxy C (by simp [W]),
    hxy D (by simp [W]),hxy E (by simp [W]),hxy F (by simp [W]),hxy G (by simp [W])⟩

private theorem covers {L M N : Finset α}
    (dj : Disjoint D ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B)))
    (j : Product L M N (A ∩ B ∩ C) D)
    (p : Product L M N (B ∩ C) (A ∩ D))
    (q : Product L M N (A ∩ C) (B ∩ D))
    (r : Product L M N (A ∩ B) (C ∩ D)) {x y : α}
    (a : x ∈ A ∨ y ∈ A) (b : x ∈ B ∨ y ∈ B) (c : x ∈ C ∨ y ∈ C)
    (yd : y ∈ D) : Blocked L M N x y := by
  have no := disjoint_left.mp dj yd
  simp only [mem_union,mem_inter] at no
  by_cases ya : y ∈ A
  · exact p x (mem_inter.mpr ⟨by grind,by grind⟩) y (mem_inter.mpr ⟨ya,yd⟩)
  by_cases yb : y ∈ B
  · exact q x (mem_inter.mpr ⟨by grind,by grind⟩) y (mem_inter.mpr ⟨yb,yd⟩)
  by_cases yc : y ∈ C
  · exact r x (mem_inter.mpr ⟨by grind,by grind⟩) y (mem_inter.mpr ⟨yc,yd⟩)
  exact j x (mem_inter.mpr ⟨mem_inter.mpr ⟨by grind,by grind⟩,by grind⟩) y yd

private theorem impossible (hp : P7 H) (hr : Resiste H (T+1))
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H)
    (dj : Disjoint D ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B)))
    (blocks : Packed T (A ∩ B ∩ C) D (B ∩ C) (A ∩ D) (A ∩ C) (B ∩ D) (A ∩ B) (C ∩ D)) :
    False := by
  obtain ⟨L,M,N,l,m,n,j,p,q,r⟩ := blocks
  obtain ⟨E,e,de⟩ := hr L (by omega)
  obtain ⟨F,f,df⟩ := hr M (by omega)
  obtain ⟨G,gg,dg⟩ := hr N (by omega)
  obtain ⟨x,y,ha,hb,hc,hd,he,hf,hg⟩ := seven hp a b c d e f gg
  have block : Blocked L M N x y := by
    rcases hd with xd|yd
    · have h := covers dj j p q r ha.symm hb.symm hc.symm xd
      unfold Blocked at *
      grind
    exact covers dj j p q r ha hb hc yd
  rcases block with u|u|u
  · exact he.elim (fun h => disjoint_left.mp de h u.1) (fun h => disjoint_left.mp de h u.2)
  · exact hf.elim (fun h => disjoint_left.mp df h u.1) (fun h => disjoint_left.mp df h u.2)
  · exact hg.elim (fun h => disjoint_left.mp dg h u.1) (fun h => disjoint_left.mp dg h u.2)

/-- A possible supplement is integral even when k is odd. -/
private def supplement (k T : ℕ) (P A U : Finset α) : ℕ :=
  2*P.card + k - (2*T + (A ∩ U).card)

private theorem add_part (ak : A.card=k) (pt : P.card ≤ T) :
    ∃ L ⊆ A \ U, L.card = supplement k T P A U := by
  apply exists_subset_card_eq
  have := card_sdiff_add_card_inter A U
  unfold supplement
  omega

private theorem reduce (ak : A.card=k) {L : Finset α} (sl : L ⊆ A \ U)
    (lc : L.card = supplement k T P A U) (du : Disjoint D U) (dl : Disjoint D L) :
    2*P.card + (A ∩ D).card ≤ 2*T := by
  have su : (A ∩ U) ∪ L ⊆ A :=
    union_subset inter_subset_left (sl.trans sdiff_subset)
  have cut := recorte su (disjoint_union_right.mpr ⟨du.mono_right inter_subset_right,dl⟩)
  have sep : Disjoint (A ∩ U) L := by
    apply disjoint_left.mpr
    intro x h l
    exact (mem_sdiff.mp (sl l)).2 (mem_inter.mp h).2
  rw [card_union_of_disjoint sep] at cut
  unfold supplement at lc
  omega

private theorem arithmetic {p q r h u a b c : ℕ} (rank : 3*k ≤ 4*T)
    (limit : g ≤ 125*T)
    (hp : h ≤ p) (hq : h ≤ q) (hr : h ≤ r)
    (ep : 225*p ≤ g + 75*h) (eq : 225*q ≤ g + 75*h) (er : 225*r ≤ g + 75*h)
    (all : 150*(p+q+r) ≤ g + 150*h + 75*min p (min q r))
    (uc : u+2*h = p+q+r) (ac : a+h = q+r) (bc : b+h = p+r) (cc : c+h = p+q) :
    p ≤ T ∧ q ≤ T ∧ r ≤ T ∧
    u + (2*p+k-(2*T+a)) + (2*q+k-(2*T+b)) + (2*r+k-(2*T+c)) ≤ T ∧
    k+p+q+r ≤ 3*T ∧ p+q+r ≤ T+2*h ∧
    k+2*p+2*q+r ≤ 3*T+2*h ∧ k+2*p+q+2*r ≤ 3*T+2*h ∧ k+p+2*q+2*r ≤ 3*T+2*h := by
  have mr : min p (min q r) ≤ r := (min_le_right _ _).trans (min_le_right _ _)
  have mq : min p (min q r) ≤ q := (min_le_right _ _).trans (min_le_left _ _)
  have mp : min p (min q r) ≤ p := min_le_left _ _
  have small : u ≤ T := by omega
  have cap : u + (2*p+k-(2*T+a)) + (2*q+k-(2*T+b)) + (2*r+k-(2*T+c)) ≤ T := by
    by_cases pa : 2*p+k ≤ 2*T+a
    · by_cases qb : 2*q+k ≤ 2*T+b
      · omega
      · omega
    · omega
  omega

private theorem counts (A B C : Finset α) :
    let P := B ∩ C
    let Q := A ∩ C
    let R := A ∩ B
    let J := A ∩ B ∩ C
    let U := P ∪ Q ∪ R
    U.card + 2*J.card = P.card + Q.card + R.card ∧
    (A ∩ U).card + J.card = Q.card+R.card ∧
    (B ∩ U).card + J.card = P.card+R.card ∧
    (C ∩ U).card + J.card = P.card+Q.card := by
  have pq := card_union_add_card_inter (B ∩ C) (A ∩ C)
  have pr := card_union_add_card_inter (B ∩ C) (A ∩ B)
  have qr := card_union_add_card_inter (A ∩ C) (A ∩ B)
  have all := card_union_add_card_inter ((B ∩ C) ∪ (A ∩ C)) (A ∩ B)
  have p1 : B ∩ C ∩ (A ∩ C) = A ∩ B ∩ C := by ext; simp only [mem_inter]; grind
  have p2 : B ∩ C ∩ (A ∩ B) = A ∩ B ∩ C := by ext; simp only [mem_inter]; grind
  have p3 : A ∩ C ∩ (A ∩ B) = A ∩ B ∩ C := by ext; simp only [mem_inter]; grind
  have p4 : ((B ∩ C) ∪ (A ∩ C)) ∩ (A ∩ B) = A ∩ B ∩ C := by
    ext; simp only [mem_inter,mem_union]; grind
  rw [p1] at pq
  rw [p2] at pr
  rw [p3] at qr
  rw [p4] at all
  have h1 : A ∩ ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B)) = (A ∩ C) ∪ (A ∩ B) := by
    ext; simp only [mem_inter,mem_union]; grind
  have h2 : B ∩ ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B)) = (B ∩ C) ∪ (A ∩ B) := by
    ext; simp only [mem_inter,mem_union]; grind
  have h3 : C ∩ ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B)) = (B ∩ C) ∪ (A ∩ C) := by
    ext; simp only [mem_inter,mem_union]; grind
  dsimp only
  rw [h1,h2,h3]
  omega

private theorem assigned (dj : Disjoint D ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B))) :
    ∃ F : Finset α, D ⊆ (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D) ∪ F ∧
      (A ∩ D).card + (B ∩ D).card + (C ∩ D).card + F.card = D.card := by
  let L := (A ∩ D) ∪ (B ∩ D) ∪ (C ∩ D)
  have dl : L ⊆ D := union_subset (union_subset inter_subset_right inter_subset_right) inter_subset_right
  have ab : Disjoint (A ∩ D) (B ∩ D) := by
    intro V v w x hx
    have h := mem_inter.mp (v hx)
    have h' := mem_inter.mp (w hx)
    exact (disjoint_left.mp dj h.2 (mem_union_right _ (mem_inter.mpr ⟨h.1,h'.1⟩))).elim
  have ac : Disjoint ((A ∩ D) ∪ (B ∩ D)) (C ∩ D) := by
    apply disjoint_left.mpr
    intro x h h'
    have h0 := disjoint_left.mp dj (mem_inter.mp h').2
    simp only [mem_union,mem_inter] at h h' h0
    grind
  have lc : L.card = (A ∩ D).card + (B ∩ D).card + (C ∩ D).card := by
    rw [show L = _ from rfl,card_union_of_disjoint ac,card_union_of_disjoint ab]
  have := card_le_card dl
  have := card_sdiff_of_subset dl
  exact ⟨D \ L,(union_sdiff_of_subset dl).symm.subset,by omega⟩

/-- The Energy triangle, with all thresholds stated using integers.
The order of the three contacts is immaterial. -/
theorem triangle (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (rank : 3*k ≤ 4*T) (limit : g ≤ 125*T)
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) :
    let p := (B ∩ C).card
    let q := (A ∩ C).card
    let r := (A ∩ B).card
    let h := (A ∩ B ∩ C).card
    g + 75*h < 225*max p (max q r) ∨
    g + 150*h + 75*min p (min q r) < 150*(p+q+r) := by
  let P := B ∩ C
  let Q := A ∩ C
  let R := A ∩ B
  let J := A ∩ B ∩ C
  let U := P ∪ Q ∪ R
  dsimp only
  by_contra! h
  have ep : 225*P.card ≤ g+75*J.card :=
    (Nat.mul_le_mul_left 225 (le_max_left _ _)).trans h.1
  have eq : 225*Q.card ≤ g+75*J.card :=
    (Nat.mul_le_mul_left 225 ((le_max_left _ _).trans (le_max_right _ _))).trans h.1
  have er : 225*R.card ≤ g+75*J.card :=
    (Nat.mul_le_mul_left 225 ((le_max_right _ _).trans (le_max_right _ _))).trans h.1
  have all := h.2
  clear h
  have jp : J ⊆ P := by intro x hx; simp only [J,P,mem_inter] at hx ⊢; grind
  have jq : J ⊆ Q := by intro x hx; simp only [J,Q,mem_inter] at hx ⊢; grind
  have jr : J ⊆ R := inter_subset_left
  obtain ⟨uc,ac,bc,cc⟩ := counts A B C
  obtain ⟨pt,qt,rt,cap,tot,zcap,pq,pr,qr⟩ := arithmetic (k:=k) (T:=T) (g:=g)
    rank limit (card_le_card jp) (card_le_card jq) (card_le_card jr)
    ep eq er all uc ac bc cc
  clear all ep eq er uc ac bc cc
  obtain ⟨I,si,ci⟩ := add_part (U:=U) (un A a) pt
  obtain ⟨K,sk,ck⟩ := add_part (U:=U) (un B b) qt
  obtain ⟨M,sm,cm⟩ := add_part (U:=U) (un C c) rt
  obtain ⟨D,d,dj⟩ := hr (U ∪ I ∪ K ∪ M) (by
    have := card_union_le U I
    have := card_union_le (U ∪ I) K
    have := card_union_le (U ∪ I ∪ K) M
    change U.card + supplement k T P A U + supplement k T Q B U + supplement k T R C U ≤ T at cap
    rw [← ci, ← ck, ← cm] at cap
    omega)
  obtain ⟨d2,dm⟩ := disjoint_union_right.mp dj
  obtain ⟨d1,dk⟩ := disjoint_union_right.mp d2
  obtain ⟨du,di⟩ := disjoint_union_right.mp d1
  clear cap
  obtain ⟨F,df,fc⟩ := assigned (A:=A) (B:=B) (C:=C) du
  have kd := un D d
  apply impossible hp hr a b c d du
  apply pack (F:=F)
  exact ⟨jp,jq,jr,df,reduce (un A a) si ci du di,reduce (un B b) sk ck du dk,
    reduce (un C c) sm cm du dm,by rw [fc,kd]; exact tot,zcap,
    by rw [fc,kd]; exact pq,by rw [fc,kd]; exact pr,by rw [fc,kd]; exact qr⟩

#print axioms triangle
end Contact

