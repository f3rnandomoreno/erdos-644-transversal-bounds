import StrictTriple

/-!
Two distinguished blocks containing the private points of their rows.
Fernando Moreno Ruiz, project lead. The hypotheses allow repeated rows.
-/

namespace Strong
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {k T N ρ s h : ℕ} {A B W F G X Y P Q : Finset α}

/-- Use a full veto inside Y, respecting the prescribed blocks. -/
private theorem choose_row (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (a : A∈H) (w : W∈H) (ay : A ⊆ Y) (wy : W ⊆ Y)
    (pa : P ⊆ A \ W) (qw : Q ⊆ W \ A) (cp : P.card=s) (cq : Q.card=s)
    (room : 2*k ≤ T+(A ∩ W).card+2*s) (big : T+2*s ≤ Y.card)
    (wide : ∀ R ∈ H, (Y ∪ R).card ≤ k+T+ρ) :
    ∃ G ∈ H, A ∩ G ⊆ P ∧ W ∩ G ⊆ Q ∧
      (2*s ≤ 2*(A ∩ G).card+ρ ∨ 2*s ≤ 2*(W ∩ G).card+ρ) := by
  have ka := un _ a
  have kw := un _ w
  have pw : Disjoint P W := sdiff_disjoint.mono_left pa
  have qa : Disjoint Q A := sdiff_disjoint.mono_left qw
  have ap : P ⊆ A := pa.trans sdiff_subset
  have wq : Q ⊆ W := qw.trans sdiff_subset
  have pq : Disjoint P Q := pw.mono_right wq
  have sub : P ∪ Q ⊆ A ∪ W := union_subset_union ap wq
  have sy := union_subset ay wy
  have c := card_union_of_disjoint pq
  have u := card_union_add_card_inter A W
  have l := card_sdiff_add_card_eq_card sub
  have g := card_sdiff_add_card_eq_card (sub.trans sy)
  have incl : (A ∪ W) \ (P ∪ Q) ⊆ Y \ (P ∪ Q) :=
    sdiff_subset_sdiff sy (Subset.refl _)
  obtain ⟨Z,left,right,cz⟩ := exists_subsuperset_card_eq (n := T) incl
    (by omega) (by omega)
  obtain ⟨G,fg,dg⟩ := hr Z (by omega)
  have forced : ∀ x ∈ G, x ∈ A ∪ W → x ∈ P ∪ Q := by
    intro x xg xa
    by_contra no
    exact disjoint_left.mp dg xg (left (mem_sdiff.mpr ⟨xa,no⟩))
  have ag : A ∩ G ⊆ P := by
    intro x hx
    obtain ⟨xa,xg⟩ := mem_inter.mp hx
    exact (mem_union.mp (forced x xg (mem_union_left _ xa))).resolve_right
      (disjoint_left.mp qa.symm xa)
  have wg : W ∩ G ⊆ Q := by
    intro x hx
    obtain ⟨xw,xg⟩ := mem_inter.mp hx
    exact (mem_union.mp (forced x xg (mem_union_right _ xw))).resolve_left
      (disjoint_left.mp pw.symm xw)
  have both : (P ∪ Q) ∩ G ⊆ A ∩ G ∪ W ∩ G := by
    intro x hx
    obtain ⟨xp,xg⟩ := mem_inter.mp hx
    rcases mem_union.mp (sub xp) with xa|xw
    · exact mem_union_left _ (mem_inter.mpr ⟨xa,xg⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨xw,xg⟩)
  have inter := (card_le_card both).trans (card_union_le _ _)
  have dp : Disjoint Z (P ∪ Q) := sdiff_disjoint.mono_left right
  have dz : Disjoint Z (P ∪ Q ∪ G) := disjoint_union_right.mpr ⟨dp,dg.symm⟩
  have join : Z ∪ (P ∪ Q ∪ G) ⊆ Y ∪ G :=
    union_subset ((right.trans sdiff_subset).trans subset_union_left)
      (union_subset_union (sub.trans sy) (Subset.refl _))
  have val := (card_le_card join).trans (wide _ fg)
  rw [card_union_of_disjoint dz] at val
  have total := card_union_add_card_inter (P ∪ Q) G
  have kg := un _ fg
  exact ⟨G,fg,ag,wg,by omega⟩

/-- If the entire unused set can be forbidden, only a point beyond Y
can extend the union. Otherwise exchange F for the two final replies.
Every private point lost in this exchange belongs to P but misses G. -/
private theorem finish (hp : P7 H) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (f : F ∈ H) (g : G ∈ H)
    (fy : F ⊆ Y) (priv : Y \ X ⊆ P) (pg : F ∩ G ⊆ P) (cp : P.card=s)
    (wide : ∀ R ∈ H, (Y ∪ R).card ≤ N)
    (swap : ∀ R ∈ H, (X ∪ G ∪ R).card ≤ N)
    (pos : 0<h) (gap : 7*h ≤ ρ+4) (half : 2*s+h=k) (price : s+k+ρ=2*T)
    (size : N=k+T+ρ) (full : 2*N+5 ≤ 2*Y.card+5*h)
    (lo : 2*s ≤ 2*(F ∩ G).card+ρ) : False := by
  have hi := card_le_card pg
  obtain ⟨Z,zy,cz⟩ := exists_subset_card_eq
    (s := Y \ (F ∪ G)) (n := min (Y \ (F ∪ G)).card (T-(F ∩ G).card)) (min_le_left _ _)
  obtain ⟨R,r,dr⟩ := hr ((F ∩ G) ∪ Z) (by
    have := card_union_le (F ∩ G) Z
    omega)
  obtain ⟨di,dz⟩ := disjoint_union_right.mp dr
  have lower := StrictTriple.interior hp hr un f g r di (by omega) (by omega)
  have kf := un _ f
  have kg := un _ g
  have pair := card_union_add_card_inter F G
  have sep : Disjoint Z (F ∪ G ∪ R) :=
    disjoint_union_right.mpr ⟨sdiff_disjoint.mono_left zy,dz.symm⟩
  by_cases all : (Y \ (F ∪ G)).card ≤ T-(F ∩ G).card
  · have eq : Z = Y \ (F ∪ G) := eq_of_subset_of_card_le zy (by omega)
    have cut : R \ (F ∪ G) ⊆ R \ Y := by
      intro x hx
      obtain ⟨xr,xout⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨xr,fun y => disjoint_left.mp dz xr
        (eq.symm ▸ (mem_sdiff.mpr ⟨y,xout⟩ : x ∈ Y \ (F ∪ G)))⟩
    have a := card_le_card cut
    have b := wide _ r
    have c := card_sdiff_add_card R Y
    have d := card_sdiff_add_card R (F ∪ G)
    rw [union_comm R] at c d
    omega
  have lost : Y \ (X ∪ G ∪ R) ⊆ P \ (F ∩ G) := by
    intro x hx
    obtain ⟨xy,no⟩ := mem_sdiff.mp hx
    have nx : x ∉ X := fun e => no (mem_union_left _ (mem_union_left _ e))
    have ng : x ∉ G := fun e => no (mem_union_left _ (mem_union_right _ e))
    exact mem_sdiff.mpr ⟨priv (mem_sdiff.mpr ⟨xy,nx⟩),fun e => ng (mem_inter.mp e).2⟩
  have cost := card_le_card lost
  have pay := card_sdiff_add_card_eq_card pg
  have bound := swap _ r
  have inc : Z ∪ (F ∪ G ∪ R) ⊆ Y ∪ (X ∪ G ∪ R) := by
    intro x hx
    rcases mem_union.mp hx with z|u
    · exact mem_union_left _ (zy.trans sdiff_subset z)
    rcases mem_union.mp u with fg|xr
    · rcases mem_union.mp fg with xf|xg
      · exact mem_union_left _ (fy xf)
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _ xg))
    · exact mem_union_right _ (mem_union_right _ xr)
  have ub := card_le_card inc
  rw [card_union_of_disjoint sep] at ub
  have join := card_sdiff_add_card Y (X ∪ G ∪ R)
  omega

/-- A near-maximal triple cannot coexist with an upper bound on all
quartets containing a pair of small overlap. No size assumption on the
ground type or the family is required. -/
theorem close (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pos : 0<h) (gap : 7*h ≤ ρ+4) (half : 2*s+h=k) (price : s+k+ρ=2*T)
    (size : N=k+T+ρ) (room : T+2*ρ ≤ 2*s)
    (a : A∈H) (b : B∈H) (w : W∈H) (ab : (A∩B).card+T≤k)
    (wp : Disjoint W (A∩B)) (aw : (A∩W).card≤s) (low : s≤(A∩W).card+ρ)
    (full : 2*N+5≤2*(A∪B∪W).card+5*h)
    (four : ∀ F ∈ H, ∀ G ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      (F ∩ G).card ≤ s → (F ∪ G ∪ C ∪ D).card ≤ N) : False := by
  let Y := A ∪ B ∪ W
  have ka := un _ a
  have kb := un _ b
  have kw := un _ w
  have ay : A ⊆ Y := subset_union_left.trans subset_union_left
  have wy : W ⊆ Y := subset_union_right
  have wide : ∀ R ∈ H, (Y ∪ R).card ≤ N :=
    fun R r => four A a B b W w R r (by omega)
  have bound : Y.card ≤ N := (card_le_card subset_union_left).trans (wide _ a)
  change 2*N+5 ≤ 2*Y.card+5*h at full
  have sa : Y \ (B ∪ W) ⊆ A \ W := by
    intro x hx
    simp only [Y,mem_union,mem_sdiff] at hx ⊢
    grind
  have sw : Y \ (A ∪ B) ⊆ W \ A := by
    intro x hx
    simp only [Y,mem_union,mem_sdiff] at hx ⊢
    grind
  have bw : A ∩ W ⊆ W \ B := by
    intro x hx
    obtain ⟨xa,xw⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xw,fun xb => disjoint_left.mp wp xw (mem_inter.mpr ⟨xa,xb⟩)⟩
  have cardbw := card_le_card bw
  have sbw := card_sdiff_add_card W B
  rw [union_comm W] at sbw
  have sab := card_union_add_card_inter A B
  have ua : B ∪ W ⊆ Y :=
    union_subset (subset_union_right.trans subset_union_left) subset_union_right
  have uw : A ∪ B ⊆ Y := subset_union_left
  have ya := card_sdiff_add_card_eq_card ua
  have yw := card_sdiff_add_card_eq_card uw
  have da := card_sdiff_add_card_inter A W
  have dw := card_sdiff_add_card_inter W A
  rw [inter_comm W] at dw
  obtain ⟨P,privA,pa,cp⟩ := exists_subsuperset_card_eq (n := s) sa (by omega) (by omega)
  obtain ⟨Q,privW,qw,cq⟩ := exists_subsuperset_card_eq (n := s) sw (by omega) (by omega)
  have wide' : ∀ R ∈ H, (Y ∪ R).card ≤ k+T+ρ := size ▸ wide
  obtain ⟨G,g,ag,wg,alt⟩ := choose_row hr un a w ay wy pa qw cp cq
    (by omega) (by omega) wide'
  rcases alt with lo|lo
  · have wg' : (W ∩ G).card ≤ s := (card_le_card wg).trans cq.le
    have swap : ∀ R ∈ H, (B ∪ W ∪ G ∪ R).card ≤ N := by
      intro R r
      rw [union_comm B W,union_assoc W B G,union_comm B G,← union_assoc W G B]
      exact four W w G g B b R r wg'
    exact finish hp hr un a g ay privA ag cp wide swap pos gap half price size full lo
  · have ag' : (A ∩ G).card ≤ s := (card_le_card ag).trans cp.le
    have swap : ∀ R ∈ H, (A ∪ B ∪ G ∪ R).card ≤ N := by
      intro R r
      rw [union_assoc A B G,union_comm B G,← union_assoc A G B]
      exact four A a G g B b R r ag'
    exact finish hp hr un w g wy privW wg cq wide swap pos gap half price size full lo

#print axioms choose_row
#print axioms finish
#print axioms close
end Strong
