import EscapeProfile

/-!
The anchor can escape the support as well. The three pairs of
opposite queries then need three more tests, those through the anchor.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r u T : ℕ} {A Y X Z U V : Finset α} {M : Board α}

def Full (Q : Play α) (x : α) : Prop :=
  (x ∈ Q.p01 ∧ x ∈ Q.p02 ∧ x ∈ Q.p03) ∨
  (x ∈ Q.p01 ∧ x ∈ Q.p13 ∧ x ∈ Q.p12) ∨
  (x ∈ Q.p23 ∧ x ∈ Q.p02 ∧ x ∈ Q.p12) ∨
  (x ∈ Q.p23 ∧ x ∈ Q.p13 ∧ x ∈ Q.p03)

def Miss (Q : Play α) (x : α) : Prop :=
  (x ∉ Q.p01 ∧ x ∉ Q.p02 ∧ x ∉ Q.p03) ∨
  (x ∉ Q.p01 ∧ x ∉ Q.p13 ∧ x ∉ Q.p12) ∨
  (x ∉ Q.p23 ∧ x ∉ Q.p02 ∧ x ∉ Q.p12) ∨
  (x ∉ Q.p23 ∧ x ∉ Q.p13 ∧ x ∉ Q.p03)

omit [DecidableEq α] in
theorem combinatorial {Q : Play α} {x : α} (no : ¬Full Q x)
    (d1 : ¬ (x ∈ Q.p01 ∧ x ∈ Q.p23)) (d2 : ¬ (x ∈ Q.p02 ∧ x ∈ Q.p13))
    (d3 : ¬ (x ∈ Q.p03 ∧ x ∈ Q.p12)) : Miss Q x := by
  unfold Full at no
  unfold Miss
  grind

theorem unhit (hp : P7 H) (ha : A ∈ H) (Q : Play α)
    (valid : Q.Valid H M) (no : ∀ x, ¬Full Q x) (miss : ∀ x ∈ A, Miss Q x) : False := by
  obtain ⟨⟨h01,_⟩,⟨h23,_⟩,⟨h02,_⟩,⟨h13,_⟩,⟨h03,_⟩,⟨h12,_⟩⟩ := valid
  have sub : ((Q.Rows A).toFinset : Set (Finset α)) ⊆ H := by
    intro E hE
    simp only [Play.Rows,mem_coe,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hE
    rcases hE with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨x,y,hits⟩ := hp (Q.Rows A).toFinset sub
    ((List.toFinset_card_le _).trans (by simp [Play.Rows]))
  have orient : ∃ x y, x ∈ A ∧ ∀ E ∈ (Q.Rows A).toFinset, x ∈ E ∨ y ∈ E := by
    rcases hits A (by simp [Play.Rows]) with hx|hy
    · exact ⟨x,y,hx,hits⟩
    exact ⟨y,x,hy,fun E e => (hits E e).symm⟩
  obtain ⟨a,b,aa,covers⟩ := orient
  have b01 := covers Q.p01 (by simp [Play.Rows])
  have b23 := covers Q.p23 (by simp [Play.Rows])
  have b02 := covers Q.p02 (by simp [Play.Rows])
  have b13 := covers Q.p13 (by simp [Play.Rows])
  have b03 := covers Q.p03 (by simp [Play.Rows])
  have b12 := covers Q.p12 (by simp [Play.Rows])
  have n := no b
  have m := miss a aa
  clear * - n m b01 b23 b02 b13 b03 b12
  unfold Full at n
  unfold Miss at m
  grind

set_option maxHeartbeats 850000 in
theorem seven (hp : P7 H) (ha : A ∈ H) (cover : M.Covers (A ∩ Y) Y)
    (Q : Play α) (valid : Q.Valid H M)
    (o1 : ¬Common Y A Q.p01 Q.p23) (o2 : ¬Common Y A Q.p02 Q.p13)
    (o3 : ¬Common Y A Q.p03 Q.p12)
    (n0 : ¬Common Y Q.p01 Q.p02 Q.p03) (n1 : ¬Common Y Q.p01 Q.p13 Q.p12)
    (n2 : ¬Common Y Q.p23 Q.p02 Q.p12) (n3 : ¬Common Y Q.p23 Q.p13 Q.p03) :
    False := by
  obtain ⟨⟨_,d01⟩,⟨_,d23⟩,⟨_,d02⟩,⟨_,d13⟩,⟨_,d03⟩,⟨_,d12⟩⟩ :=
    (show Q.Valid H M from valid)
  simp only [Board.x01,Board.x02,Board.x03,Board.x12,Board.x13,Board.x23,
    disjoint_left,mem_union] at d01 d23 d02 d13 d03 d12
  have no : ∀ x, ¬Full Q x := by
    intro x h
    by_cases xy : x ∈ Y
    · have a := @cover.1 x
      have b := @cover.2 x
      clear * - h xy a b d01 d23 d02 d13 d03 d12
      simp only [Full,mem_inter,mem_union,mem_sdiff] at h a b
      grind
    rcases h with m|m|m|m
    · exact n0 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩
    · exact n1 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩
    · exact n2 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩
    exact n3 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩
  apply unhit hp ha Q valid no
  intro x xa
  by_cases xy : x ∈ Y
  · have a := cover.1 (mem_inter.mpr ⟨xa,xy⟩)
    clear * - a d01 d23 d02 d13 d03 d12
    simp only [mem_union] at a
    unfold Miss
    grind
  apply combinatorial (no x)
  · exact fun h => o1 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩
  · exact fun h => o2 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩
  exact fun h => o3 ⟨x,by simp only [mem_sdiff,mem_inter]; tauto⟩

theorem both (hr : Resiste H (T+1)) (room : X.card+r+u ≤ T)
    (z : Z.card ≤ r) (v : V.card ≤ u) :
    ∃ B ∈ Replies H X, Disjoint B Z ∧ Disjoint B V := by
  obtain ⟨B,hB,d⟩ := hr (X ∪ Z ∪ V) (by have := tresCard X Z V; omega)
  rw [disjoint_union_right,disjoint_union_right] at d
  exact ⟨B,⟨hB,d.1.1⟩,d.1.2,d.2⟩

theorem allThree (hr : Resiste H (T+1)) (room : X.card + 3*u ≤ T)
    (z : Z.card ≤ u) (v : U.card ≤ u) (w : V.card ≤ u) :
    ∃ B ∈ Replies H X, Disjoint B Z ∧ Disjoint B U ∧ Disjoint B V := by
  have c := card_union_le Z U
  obtain ⟨B,hB,d,g⟩ := both hr (r:=2*u) (X:=X) (by omega)
    (Z:=Z ∪ U) (by omega) w
  exact ⟨B,hB,(disjoint_union_right.mp d).1,(disjoint_union_right.mp d).2,g⟩

theorem adaptive (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (cover : M.Covers (A ∩ Y) Y) (fit : M.Fits (T-u) r u u) (ut : u ≤ T)
    (bad : ¬ Next H (Common Y) u u A) (cheap : ¬ Game H (Common Y) r u u) :
    False := by
  obtain ⟨c01,c23,c02,c13,c03,c12⟩ := fit
  obtain ⟨Z,z,cz⟩ := failed cheap
  have n : ∀ B ∈ H, Disjoint B Z → ¬Next H (Common Y) u u B :=
    fun B b d h => cz B ⟨b,h⟩ d
  obtain ⟨U,uA,p⟩ := stopLast bad
  obtain ⟨B,hB,bz,bU⟩ := both hr (X:=M.x01) (by omega) z uA
  obtain ⟨W1,w1,o1⟩ := stopTriple (p B hB.1 bU)
  obtain ⟨C,hC,cz',cw⟩ := both hr (X:=M.x23) (by omega) z w1
  obtain ⟨S,s,f⟩ := stopLast (n B hB.1 bz)
  obtain ⟨L,l,g⟩ := stopLast (n C hC.1 cz')
  obtain ⟨D,hD,ds,dl,du⟩ := allThree hr (X:=M.x02) (by omega) s l uA
  obtain ⟨W2,w2,o2⟩ := stopTriple (p D hD.1 du)
  obtain ⟨E,hE,es,el,ew⟩ := allThree hr (X:=M.x13) (by omega) s l w2
  obtain ⟨Z0,z0,k0⟩ := stopTriple (f D hD.1 ds)
  obtain ⟨Z1,z1,k1⟩ := stopTriple (f E hE.1 es)
  obtain ⟨Z2,z2,k2⟩ := stopTriple (g D hD.1 dl)
  obtain ⟨Z3,z3,k3⟩ := stopTriple (g E hE.1 el)
  obtain ⟨R,hR,d0,d3,ru⟩ := allThree hr (X:=M.x03) (by omega) z0 z3 uA
  obtain ⟨W3,w3,o3⟩ := stopTriple (p R hR.1 ru)
  obtain ⟨Q,hQ,d1,d2,qw⟩ := allThree hr (X:=M.x12) (by omega) z1 z2 w3
  exact seven hp ha cover ⟨B,C,D,E,R,Q⟩ ⟨hB,hC,hD,hE,hR,hQ⟩
    (o1 C hC.1 cw) (o2 E hE.1 ew) (o3 Q hQ.1 qw)
    (k0 R hR.1 d0) (k1 Q hQ.1 d1) (k2 Q hQ.1 d2) (k3 R hR.1 d3)

#print axioms seven
#print axioms adaptive
end Escape
