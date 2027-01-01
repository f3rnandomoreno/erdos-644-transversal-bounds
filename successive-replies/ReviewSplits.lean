import ReviewStaged
import EscapeCut

/- Specialization of the original seven-line ordering in EscapeOpposite
with unequal second and third budgets. The odd opposite costs are
compensated exactly by the new board in ReviewStaged.
Fernando Moreno Ruiz, R9. OpenAI Codex revision_ternas. -/
namespace Escape.Review
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {r s t v u k c T L : ℕ} {F A Y Z X U V : Finset α}
variable {M : Board α}

theorem price3 (hr : Resiste H (T+1)) (room : X.card + r+s+t ≤ T)
    (z : Z.card ≤ r) (v : U.card ≤ s) (w : V.card ≤ t) :
    ∃ B ∈ Replies H X, Disjoint B Z ∧ Disjoint B U ∧ Disjoint B V := by
  have c := card_union_le Z U
  obtain ⟨B,hB,d,g⟩ := Escape.both hr (r:=r+s) (X:=X) (by omega)
    (Z:=Z ∪ U) (by omega) w
  exact ⟨B,hB,(disjoint_union_right.mp d).1,(disjoint_union_right.mp d).2,g⟩

/-- A single first row is valid for every distribution of the remaining budget. -/
def AllSplits (H : Set (Finset α)) (Y : Finset α) (b : ℕ) (F : Finset α) : Prop :=
  ∀ s t : ℕ, s+t=b → Next H (Common Y) s t F

theorem stagedWin (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (board : Staged M (A ∩ Y) Y T Z.card s t)
    (bad : ¬ Next H (Common Y) s t A)
    (cheap : ∀ F ∈ H, Disjoint F Z → ¬ AllSplits H Y (s+t) F) : False := by
  obtain ⟨c01,c23,stage⟩ := board
  have z : Z.card ≤ Z.card := le_rfl
  obtain ⟨U,uA,p⟩ := stopLast bad
  obtain ⟨B,hB,bz,bU⟩ := both hr (X:=M.x01) (by omega) z uA
  obtain ⟨W1,w1,o1⟩ := stopTriple (p B hB.1 bU)
  obtain ⟨C,hC,cz',cw⟩ := both hr (X:=M.x23) (by omega) z w1
  have bb := cheap B hB.1 bz
  have cc := cheap C hC.1 cz'
  unfold AllSplits at bb cc
  push Not at bb cc
  obtain ⟨sb,tb,eb,failB⟩ := bb
  obtain ⟨sc,tc,ec,failC⟩ := cc
  obtain ⟨N,cover,f1,f2,c02,c13,c03,c12⟩ := stage (sb+sc) (tb+tc) (by omega)
  obtain ⟨S,sa,f⟩ := stopLast failB
  obtain ⟨L,la,g⟩ := stopLast failC
  have b' : B ∈ Replies H N.x01 := f1.symm ▸ hB
  have c' : C ∈ Replies H N.x23 := f2.symm ▸ hC
  obtain ⟨D,hD,ds,dl,du⟩ := price3 hr (X:=N.x02) (by omega) sa la uA
  obtain ⟨W2,w2,o2⟩ := stopTriple (p D hD.1 du)
  obtain ⟨E,hE,es,el,ew⟩ := price3 hr (X:=N.x13) (by omega) sa la w2
  obtain ⟨Z0,z0,k0⟩ := stopTriple (f D hD.1 ds)
  obtain ⟨Z1,z1,k1⟩ := stopTriple (f E hE.1 es)
  obtain ⟨Z2,z2,k2⟩ := stopTriple (g D hD.1 dl)
  obtain ⟨Z3,z3,k3⟩ := stopTriple (g E hE.1 el)
  obtain ⟨R,hR,d0,d3,ru⟩ := price3 hr (X:=N.x03) (by omega) z0 z3 uA
  obtain ⟨W3,w3,o3⟩ := stopTriple (p R hR.1 ru)
  obtain ⟨Q,hQ,d1,d2,qw⟩ := price3 hr (X:=N.x12) (by omega) z1 z2 w3
  exact seven hp ha cover ⟨B,C,D,E,R,Q⟩ ⟨b',c',hD,hE,hR,hQ⟩
    (o1 C hC.1 cw) (o2 E hE.1 ew) (o3 Q hQ.1 qw)
    (k0 R hR.1 d0) (k1 Q hQ.1 d1) (k2 Q hQ.1 d2) (k3 R hR.1 d3)

theorem restoreAll (d : Disjoint F Z) (h : Next H (Common (Y \ Z)) s t F) :
    Next H (Common Y) s t F := by
  intro I i
  obtain ⟨G,⟨g,l⟩,dg⟩ := h I i
  refine ⟨G,⟨g,?_⟩,dg⟩
  intro J j
  obtain ⟨R,⟨o,⟨x,hx⟩⟩,dr⟩ := l J j
  obtain ⟨xr,xn⟩ := mem_sdiff.mp hx
  have xz := disjoint_left.mp d (mem_inter.mp (mem_inter.mp xr).1).1
  exact ⟨R,⟨o,x,mem_sdiff.mpr ⟨xr,fun xy => xn (mem_sdiff.mpr ⟨xy,xz⟩)⟩⟩,dr⟩


variable {b : ℕ}

theorem commonContact (hp : P7 H) (hr : Resiste H (T+1)) (ha : A ∈ H)
    (miss : Disjoint A Z)
    (a1 : (A ∩ Y).card+3+2*Z.card+max b (2*b-(A ∩ Y).card/3) ≤ 2*T)
    (a2 : (A ∩ Y).card+3+4*b+max b (2*b-(A ∩ Y).card/3) ≤ 2*T)
    (cut : ∀ F ∈ H, Disjoint F Z → ¬AllSplits H Y b F) :
    6*T < 2*Y.card + (A ∩ Y).card + 2*(Z \ Y).card + 4*b + 3*max b (2*b-(A ∩ Y).card/3) + 3 := by
  by_contra! no
  have ie : A ∩ (Y \ Z) = A ∩ Y := by
    ext x
    have : x ∈ A → x ∉ Z := fun h => disjoint_left.mp miss h
    simp only [mem_inter,mem_sdiff]
    tauto
  have yi := card_sdiff_add_card_inter Y Z
  have zi := card_sdiff_add_card_inter Z Y
  rw [inter_comm Z Y] at zi
  have stop : ∀ F ∈ H, Disjoint F Z → ¬AllSplits H (Y \ Z) b F :=
    fun F f d all => cut F f d (fun i j eq => restoreAll d (all i j eq))
  have p := stop A ha miss
  unfold AllSplits at p
  push Not at p
  obtain ⟨s,t,eq,bad⟩ := p
  let i := max s (t-(A ∩ Y).card/3)
  let j := max t (s-(A ∩ Y).card/3)
  have f : s ≤ i ∧ t ≤ j ∧ (j-i)+3*(i-j) ≤ (A ∩ Y).card ∧
      i+j ≤ max b (2*b-(A ∩ Y).card/3) := by
    unfold i j
    omega
  obtain ⟨M,board⟩ := adaptiveBoard (A:=A ∩ (Y \ Z)) (Y:=Y \ Z)
    (T:=T) (v:=Z.card) inter_subset_right f.1 f.2.1
    (by rw [ie]; exact f.2.2.1) (by rw [ie]; omega) (by rw [ie]; omega) (by rw [ie]; omega)
  exact stagedWin hp hr ha board bad (by rw [eq]; exact stop)

#print axioms stagedWin
#print axioms commonContact
end Escape.Review
