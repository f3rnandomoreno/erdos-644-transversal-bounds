import EscapeGame

/-!
Seven actual rows, in the anchored four-star pattern.
The intersection in Live has a partner that covers the completed list.
Research directed by Fernando Moreno Ruiz.
-/
namespace Escape
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t T : ℕ} {F G R A Y : Finset α}

structure Board (α : Type*) where
  a0 : Finset α
  a1 : Finset α
  a2 : Finset α
  a3 : Finset α
  b1 : Finset α
  b2 : Finset α
  b3 : Finset α

namespace Board
variable (M : Board α)
def x01 := M.a0 ∪ M.a1 ∪ M.b1
def x23 := M.a2 ∪ M.a3 ∪ M.b1
def x02 := M.a0 ∪ M.a2 ∪ M.b2
def x13 := M.a1 ∪ M.a3 ∪ M.b2
def x03 := M.a0 ∪ M.a3 ∪ M.b3
def x12 := M.a1 ∪ M.a2 ∪ M.b3
def Covers (A Y : Finset α) :=
  A ⊆ M.a0 ∪ M.a1 ∪ M.a2 ∪ M.a3 ∧ Y \ A ⊆ M.b1 ∪ M.b2 ∪ M.b3
def Fits (T r s t : ℕ) :=
  M.x01.card+r ≤ T ∧ M.x23.card+r ≤ T ∧
  M.x02.card+2*s ≤ T ∧ M.x13.card+2*s ≤ T ∧
  M.x03.card+2*t ≤ T ∧ M.x12.card+2*t ≤ T
end Board

structure Play (α : Type*) where
  p01 : Finset α
  p23 : Finset α
  p02 : Finset α
  p13 : Finset α
  p03 : Finset α
  p12 : Finset α

namespace Play
variable (Q : Play α)
def Valid (H : Set (Finset α)) (M : Board α) :=
  Q.p01 ∈ Replies H M.x01 ∧ Q.p23 ∈ Replies H M.x23 ∧
  Q.p02 ∈ Replies H M.x02 ∧ Q.p13 ∈ Replies H M.x13 ∧
  Q.p03 ∈ Replies H M.x03 ∧ Q.p12 ∈ Replies H M.x12
def Path (M : Board α) (x : α) (F G R : Finset α) :=
  (x ∈ M.a0 ∧ F=Q.p01 ∧ G=Q.p02 ∧ R=Q.p03) ∨
  (x ∈ M.a1 ∧ F=Q.p01 ∧ G=Q.p13 ∧ R=Q.p12) ∨
  (x ∈ M.a2 ∧ F=Q.p23 ∧ G=Q.p02 ∧ R=Q.p12) ∨
  (x ∈ M.a3 ∧ F=Q.p23 ∧ G=Q.p13 ∧ R=Q.p03)
def Rows (A : Finset α) := [A,Q.p01,Q.p23,Q.p02,Q.p13,Q.p03,Q.p12]
end Play

def Live (H : Set (Finset α)) (A Y : Finset α) (M : Board α) : Relation α :=
  fun F G R => ∃ Q : Play α, Q.Valid H M ∧ ∃ x ∈ A, ∃ y ∈ (F ∩ G ∩ R) \ Y,
    Q.Path M x F G R ∧ ∀ E ∈ (Q.Rows A).toFinset, x ∈ E ∨ y ∈ E

def Common (Y : Finset α) : Relation α :=
  fun F G R => ((F ∩ G ∩ R) \ Y).Nonempty

variable {M : Board α}

theorem common (p : Live H A Y M F G R) : Common Y F G R := by
  obtain ⟨_,_,_,_,y,h,_⟩ := p
  exact ⟨y,h⟩

set_option maxHeartbeats 900000 in
theorem stars (hp : P7 H) (ha : A ∈ H) (cover : M.Covers A Y)
    (Q : Play α) (valid : Q.Valid H M) :
    Live H A Y M Q.p01 Q.p02 Q.p03 ∨ Live H A Y M Q.p01 Q.p13 Q.p12 ∨
    Live H A Y M Q.p23 Q.p02 Q.p12 ∨ Live H A Y M Q.p23 Q.p13 Q.p03 := by
  obtain ⟨⟨h01,d01⟩,⟨h23,d23⟩,⟨h02,d02⟩,⟨h13,d13⟩,⟨h03,d03⟩,⟨h12,d12⟩⟩ :=
    (show Q.Valid H M from valid)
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
  obtain ⟨u,v,ua,covers⟩ := orient
  have b01 := covers Q.p01 (by simp [Play.Rows])
  have b23 := covers Q.p23 (by simp [Play.Rows])
  have b02 := covers Q.p02 (by simp [Play.Rows])
  have b13 := covers Q.p13 (by simp [Play.Rows])
  have b03 := covers Q.p03 (by simp [Play.Rows])
  have b12 := covers Q.p12 (by simp [Play.Rows])
  have ux := cover.1 ua
  have vy := @cover.2 v
  have va := @cover.1 v
  simp only [Board.x01,Board.x02,Board.x03,Board.x12,Board.x13,Board.x23,
    disjoint_left,mem_sdiff,mem_union] at d01 d23 d02 d13 d03 d12 ux vy va
  rcases ux with ((hu|hu)|hu)|hu
  · left
    refine ⟨Q,valid,u,ua,v,?_,Or.inl ⟨hu,rfl,rfl,rfl⟩,covers⟩
    simp only [mem_sdiff,mem_inter]
    grind
  · right; left
    refine ⟨Q,valid,u,ua,v,?_,Or.inr (Or.inl ⟨hu,rfl,rfl,rfl⟩),covers⟩
    simp only [mem_sdiff,mem_inter]
    grind
  · right; right; left
    refine ⟨Q,valid,u,ua,v,?_,Or.inr (Or.inr (Or.inl ⟨hu,rfl,rfl,rfl⟩)),covers⟩
    simp only [mem_sdiff,mem_inter]
    grind
  right; right; right
  refine ⟨Q,valid,u,ua,v,?_,Or.inr (Or.inr (Or.inr ⟨hu,rfl,rfl,rfl⟩)),covers⟩
  simp only [mem_sdiff,mem_inter]
  grind

theorem uniformOrientation (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (cover : M.Covers A Y) (fit : M.Fits T r s t) :
    ∃ X ∈ ({M.x01,M.x23} : Finset (Finset α)), X.card+r ≤ T ∧
      ∀ B ∈ Replies H X, Next H (Live H A Y M) s t B := by
  obtain ⟨c01,c23,c02,c13,c03,c12⟩ := fit
  have choice := orientation (P:=Live H A Y M) (X01:=M.x01) (X23:=M.x23)
    hr c02 c13 c03 c12 (by
      intro B hB C hC D hD E hE U hU V hV
      exact stars hp ha cover ⟨B,C,D,E,U,V⟩ ⟨hB,hC,hD,hE,hU,hV⟩)
  rcases choice with h|h
  · exact ⟨M.x01,by simp,c01,h⟩
  exact ⟨M.x23,by simp,c23,h⟩

theorem liveGame (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (cover : M.Covers A Y) (fit : M.Fits T r s t) :
    Game H (Live H A Y M) r s t := by
  obtain ⟨_,_,c,h⟩ := uniformOrientation hp hr ha cover fit
  exact ofOrientation hr c h

#print axioms uniformOrientation
#print axioms liveGame
end Escape
