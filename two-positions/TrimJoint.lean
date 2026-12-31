import TrimCross
import TrimCuts
import SpreadBridge

/-!
Applying the final steps of FocusBridge.transversal and
FocusBridge.certificate to a directly established crossing condition.
No seven-row assumption is needed. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {A B C D I J Z W : Finset α} {K : Frame α} {H : Set (Finset α)}

private theorem from_cross (hr : Resiste H (T+1))
    (common : Cross (proj H K Z) (proj H K Z) (proj H K Z)) :
    ∃ p, Certificate H K Z T p := by
  let P := proj H K Z
  change Cross P P P at common
  have sub : ∀ F ∈ P, F ⊆ side K Z := by
    rintro _ ⟨_,_,_,rfl⟩
    exact inter_subset_right
  have global (F : Finset α) (f : F ∈ H) (fd : Disjoint F (cut K Z))
      (G : Finset α) (g : G ∈ H) (gd : Disjoint G (cut K Z)) :
      Hits H (cut K Z ∪ (F ∩ G ∩ side K Z)) := by
    have first : F ∩ side K Z ∈ proj H K Z := ⟨F,f,fd,rfl⟩
    have second : G ∩ side K Z ∈ proj H K Z := ⟨G,g,gd,rfl⟩
    have covers := common.pair first second
    have eq : F ∩ side K Z ∩ (G ∩ side K Z) = F ∩ G ∩ side K Z := by
      ext x
      simp only [mem_inter]
      grind
    rw [eq] at covers
    exact projected_hits (fun _ => inter_subset_left) covers
  by_cases ne : P.Nonempty
  · obtain ⟨p,hp'⟩ := common.number ne ne
    have pos := hp'.pos ne
    have size := common.bounds ne ne ne hp' hp' hp'
    have m := size.2.2 _ sub
    have lower := projected_lower (fun _ => inter_subset_left) hr hp'
    refine ⟨p,common,hp',⟨by omega,?_⟩,lower,size,by omega,global⟩
    intro hit
    obtain ⟨_,F,f,fd,_⟩ := ne
    obtain ⟨x,hx⟩ := hit F f
    exact False.elim (disjoint_left.mp fd (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  have hits : Hits H (cut K Z) := projected_empty ne
  have n0 : Number P 0 := by
    refine ⟨fun _ bad => False.elim ((Nat.not_lt_zero _) bad),∅,card_empty,?_⟩
    intro F f
    exact False.elim (ne ⟨F,f⟩)
  have num : Bounds P P P 0 0 0 :=
    ⟨fun _ _ _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  have low := lower_of_hits hr hits
  exact ⟨0,common,n0,⟨fun _ => hits,fun _ => rfl⟩,by omega,num,by omega,global⟩

/-- The full joint certificate includes every blocking set, not just
the prescribed fourth row. This works for any subfamily retaining
the frame and the required resistance. -/
theorem trim_joint (sub : H ⊆ M.family) (hr : Resiste H (T+1))
    (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A∈H) (d : D∈H) (b : M.Base B) (c : M.Base C) (bh : B∈H) (ch : C∈H)
    (join : B ∪ C = M.U \ J) (tri : A ∩ B ∩ C = ∅)
    (ia : I ⊆ A) (ci : I.card=5*s) (bi : Disjoint B I) (cr : Disjoint C (A \ I))
    (jx : J ⊆ D \ (A ∪ B ∪ C)) (cj : J.card=T-5*s) (wide : 2*T < (A ∪ B ∪ C).card) :
    SpreadBridge.Joint H (⟨A,B,C,D⟩ : Frame α) (10*s) T := by
  let K : Frame α := ⟨A,B,C,D⟩
  have rows : K.In H := ⟨a,bh,ch,d⟩
  have et : EmptyTriple K := tri
  have jd : J ⊆ D \ A := jx.trans (sdiff_subset_sdiff (Subset.refl _)
    (subset_union_left.trans subset_union_left))
  obtain ⟨pay,supp,full,_⟩ := M.stock margin (sub a) (sub d) b c join tri jx cj
  have all : ∀ Z, Blocks K Z → ∃ p, Certificate H K Z T p := by
    intro Z block
    have price := M.cut_price margin small (sub a) (sub d) b c join tri ia ci bi cr jd cj block
    exact from_cross hr (M.crossing sub supp full price)
  obtain ⟨p,hp⟩ := all K.d (fourth K)
  obtain ⟨cut_eq,none⟩ := M.full_cut (sub a) b c D
  have cost : (cut K K.d).card + (SpreadBridge.reserve (10*s) T + (dead K).card) ≤ T := by
    change (cut K D).card + ((4*T-3*(10*s))/2 + (dead K).card) ≤ T
    rw [cut_eq,none,card_empty,Nat.add_zero]
    exact pay
  have low := hp.2.2.2.1
  have high : SpreadBridge.reserve (10*s) T + (dead K).card < p := by omega
  have dist := card_le_card jx
  have add := card_sdiff_add_card_inter D (A ∪ B ∪ C)
  have size := card_union_add_card_inter D (A ∪ B ∪ C)
  rw [union_comm D] at size
  refine ⟨rows,et,wide,?_,?_,all,cost,⟨p,hp,high⟩,FocusBridge.residual hp high⟩
  · change T-(10*s+1)/2 ≤ (D \ (A ∪ B ∪ C)).card
    omega
  change 3*T < (A ∪ B ∪ C ∪ D).card + (10*s+1)/2
  omega

#print axioms trim_joint
end PairBarrier.Data
