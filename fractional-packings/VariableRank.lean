import Triangle

/-!
Extends the proof in live-contacts/Triangle.lean to variable row sizes.
The three private query and incidence lemmas are reused here to make
the underlying four-row obstruction available for columns as well.
Fernando Moreno Ruiz, project lead. See the accompanying paper for credits.
-/

namespace FractionalDual.ColumnCore
open Finset Cobertura Amplitud Contact
variable {α : Type*} [DecidableEq α] {T k g : ℕ} {H : Set (Finset α)}
variable {A B C D E F G P Q R J U : Finset α}

theorem seven (h : P7 H)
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

theorem impossible (hp : P7 H) (hr : Resiste H (T+1))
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

theorem assigned (dj : Disjoint D ((B ∩ C) ∪ (A ∩ C) ∪ (A ∩ B))) :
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
    (un : ∀ F ∈ H, F.card ≤ k) (rank : 3*k ≤ 4*T) (limit : g ≤ 125*T)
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
  obtain ⟨I,si,ci⟩ := add_part (U:=U) (A:=A) rfl pt
  obtain ⟨K,sk,ck⟩ := add_part (U:=U) (A:=B) rfl qt
  obtain ⟨M,sm,cm⟩ := add_part (U:=U) (A:=C) rfl rt
  obtain ⟨D,d,dj⟩ := hr (U ∪ I ∪ K ∪ M) (by
    have := card_union_le U I
    have := card_union_le (U ∪ I) K
    have := card_union_le (U ∪ I ∪ K) M
    change U.card + supplement k T P A U + supplement k T Q B U + supplement k T R C U ≤ T at cap
    unfold supplement at cap ci ck cm
    have sa := Nat.sub_le_sub_right (Nat.add_le_add_left (un A a) (2*P.card)) (2*T+(A ∩ U).card)
    have sb := Nat.sub_le_sub_right (Nat.add_le_add_left (un B b) (2*Q.card)) (2*T+(B ∩ U).card)
    have sc := Nat.sub_le_sub_right (Nat.add_le_add_left (un C c) (2*R.card)) (2*T+(C ∩ U).card)
    omega)
  obtain ⟨d2,dm⟩ := disjoint_union_right.mp dj
  obtain ⟨d1,dk⟩ := disjoint_union_right.mp d2
  obtain ⟨du,di⟩ := disjoint_union_right.mp d1
  clear cap
  obtain ⟨F,df,fc⟩ := assigned (A:=A) (B:=B) (C:=C) du
  have kd := un D d
  dsimp only [P,Q,R,J] at tot pq pr qr
  apply impossible hp hr a b c d du
  apply pack (F:=F)
  exact ⟨jp,jq,jr,df,reduce (A:=A) rfl si ci du di,reduce (A:=B) rfl sk ck du dk,
    reduce (A:=C) rfl sm cm du dm,by rw [fc]; omega,zcap,
    by rw [fc]; omega,by rw [fc]; omega,by rw [fc]; omega⟩

#print axioms seven
#print axioms impossible
#print axioms assigned
#print axioms triangle
end FractionalDual.ColumnCore
