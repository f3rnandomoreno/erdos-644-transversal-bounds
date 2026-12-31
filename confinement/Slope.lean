import Balanced
import Strong

/-!
The four-row estimate of Pressure applies to every quartet with a
pair of overlap at most s, because s is strictly below the minimum.
-/
namespace Slope
open Finset Cobertura Seis Confinement
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {k T : ℕ}

theorem alternative (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (small : 5*T < 4*k)
    {R : Lista α} (mn : Minima H R) (pos : 0 < (quad R).card) :
    67*T+13*(quad R).card+4 < 60*k ∨ 15*T+4*(quad R).card < 14*k := by
  have old := Spreading.strict_pressure hp hr un margin (by omega) mn pos
  by_contra! no
  rcases no with ⟨first,second⟩
  let q := (quad R).card
  let ρ := 3*k-(3*T+q)
  let N := k+T+ρ
  have eq : N+2*T+(quad R).card=4*k := by unfold N ρ q; omega
  have n : k+T+ρ=N := rfl
  let s := 2*T-k-ρ
  let l := T+s-k
  let h := 2*ρ+3*k-4*T
  have e1 : s+k+ρ=2*T := by unfold s; omega
  have e2 : k+l=T+s := by unfold l; omega
  have e3 : 2*s+h=k := by unfold h; omega
  have cap : s < (quad R).card := by omega
  have four : ∀ F ∈ H, ∀ G ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      (F ∩ G).card ≤ s → (F ∪ G ∪ C ∪ D).card ≤ N := by
    intro F f G g C c D d fg
    have sub : F ∩ G ∩ C ∩ D ⊆ F ∩ G := inter_subset_left.trans inter_subset_left
    have size := card_le_card sub
    have := NucleoMenor.amplitud hr un f g c d mn (by omega) (by omega)
    omega
  obtain ⟨A,a,_⟩ := hr ∅ (by simp)
  obtain ⟨B,b,ab⟩ := Spreading.distant hr un (by omega) a
  have p : Scope H A k T ρ s l h := by
    refine ⟨un,hp,hr,?_,by omega,by omega,e2,e1,⟨by omega,by omega⟩,
      by omega,by omega,by omega,by omega⟩
    intro F C D f c d fc
    have z := disjoint_iff_inter_eq_empty.mp fc.symm
    have := NucleoMenor.amplitud hr un a f c d mn (by omega)
      (by rw [z,empty_inter,card_empty]; exact pos)
    omega
  obtain ⟨W,w,wp,aw,lo,full⟩ := Balanced.triple p margin a b ab (by omega)
  exact Strong.close hp hr un (by omega) (by omega) e3 e1 n.symm
    (by omega) a b w ab wp aw lo full four

theorem improved (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (margin : 3*k+2 ≤ 4*T) (upper : 73*T+16 ≤ 58*k)
    {R : Lista α} (mn : Minima H R) (pos : 0 < (quad R).card) :
    67*T+13*(quad R).card+4 < 60*k := by
  have := alternative hp hr un margin (by omega) mn pos
  omega

#print axioms alternative
#print axioms improved
end Slope
