import TrimLayer

/-!
The precise prescribed-frame signature. In either family the minimum
is attained by the same repeated-reference list, and all prescribed
frames are provided with certificates for every cut.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura Seis CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T T₀ : ℕ} (M : Data α s)
variable {A B C D I J W : Finset α} {H : Set (Finset α)}

def LiveFrame (H : Set (Finset α)) (A D I J : Finset α) (T : ℕ) : Prop :=
  ∃ K : Frame α, K.a = A ∧ K.d = D ∧
    Disjoint K.b I ∧ Disjoint K.c (A \ I) ∧ J ⊆ D \ FocusBridge.base K ∧
    SpreadBridge.Joint H K (10*s) T ∧ dead K = ∅ ∧ cut K D = D ∩ FocusBridge.base K ∧
    (∃ S, K.d ∩ FocusBridge.base K ⊆ S ∧ S ⊆ K.d ∧ S.card = (3*(10*s)+3)/4) ∧
    ∀ S, K.d ∩ FocusBridge.base K ⊆ S → S ⊆ K.d → S.card = (3*(10*s)+3)/4 →
      Simultaneous.Conclusion H K S (10*s) T (quad M.referenceList).card

theorem live_frame (sub : H ⊆ M.family) (hr : Resiste H (T+1))
    (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A∈H) (d : D∈H) (b : M.Base B) (c : M.Base C) (bh : B∈H) (ch : C∈H)
    (join : B ∪ C = M.U \ J) (tri : A ∩ B ∩ C = ∅)
    (ia : I ⊆ A) (ci : I.card=5*s) (bi : Disjoint B I) (cr : Disjoint C (A \ I))
    (jx : J ⊆ D \ (A ∪ B ∪ C)) (cj : J.card=T-5*s) (wide : 2*T < (A ∪ B ∪ C).card) :
    M.LiveFrame H A D I J T := by
  let K : Frame α := ⟨A,B,C,D⟩
  have rows : K.In M.family := ⟨sub a,sub bh,sub ch,sub d⟩
  have joint := M.trim_joint sub hr margin small a d b c bh ch join tri ia ci bi cr jx cj wide
  obtain ⟨cut_eq,none⟩ := M.full_cut (sub a) b c D
  obtain ⟨pay,supp,full,out⟩ := M.stock margin (sub a) (sub d) b c join tri jx cj
  have bound : (K.d ∩ FocusBridge.base K).card + (4*T-3*(10*s))/2 ≤ T := pay
  have kd : K.d.card=10*s := M.uniform (sub d)
  refine ⟨K,rfl,rfl,bi,cr,jx,joint,none,cut_eq,?_,?_⟩
  · exact exists_subsuperset_card_eq
      (show K.d ∩ FocusBridge.base K ⊆ K.d from inter_subset_left) (by omega) (by omega)
  intro S low sd size
  rw [M.zero_minimum.2.1]
  have pos := M.pos
  have contacts := (PairBarrier.support_contacts (H:=H) (T:=T) (k:=10*s) (W:=M.W)
    (by rw [M.cw]; omega) (fun _ f => M.uniform (sub f)) (fun _ f => M.within (sub f))
    hr (by omega) (by omega) (by omega) (sd.trans (M.within (sub d))) size).1
  exact M.small_layer sub hr margin small rows tri none low sd size supp full out contacts

theorem original_live (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A∈M.family) (d : D∈M.family)
    (ia : I ⊆ A) (ci : I.card=(10*s+1)/2) (jd : J ⊆ D \ A) (cj : J.card=T-(10*s+1)/2) :
    M.LiveFrame M.family A D I J T := by
  obtain ⟨B,C,b,c,bi,cr,join,tri,jx,wide⟩ := M.fill_base margin small a ia (by omega) jd (by omega)
  exact M.live_frame (fun _ f => f) (fun _ h => M.resistant _ (by omega)) margin small
    a d b c (.inr (.inr b)) (.inr (.inr c)) join tri ia (by omega) bi cr jx (by omega) wide

theorem trim_live_frame (good : M.Good W T₀) (small : 3*T₀ < 23*s)
    (margin : 3*(10*s)+2 ≤ 4*T) (high : T≤T₀) (a : A∈M.trim W) (d : D∈M.trim W)
    (ia : I ⊆ A) (ci : I.card=(10*s+1)/2) (jd : J ⊆ D \ A) (cj : J.card=T-(10*s+1)/2) :
    M.LiveFrame (M.trim W) A D I J T := by
  obtain ⟨B,C,b,c,bh,ch,bi,cr,join,tri,jx,wide⟩ :=
    M.trim_fill good small margin high a ia (by omega) jd (by omega)
  exact M.live_frame (fun _ f => f.1) (fun _ h => good.resist _ (by omega)) margin (by omega)
    a d b c bh ch join tri ia (by omega) bi cr jx (by omega) wide

#print axioms live_frame
#print axioms original_live
#print axioms trim_live_frame
end PairBarrier.Data
