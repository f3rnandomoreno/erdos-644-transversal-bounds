import Leak
import MassSix
import WeightProfile
open Finset Cobertura Seis
namespace Transfer
variable {α : Type*} [DecidableEq α] {H K : Set (Finset α)}
variable {A Y F G D P Q R I J L M X B C : Finset α} {k T s t w : ℕ}

open CoverWeights ContactWeights
variable {ω : α → ℚ} {δ u : ℚ} {V Z : Finset α} {S : Lista α}

theorem frameCost (hp : P7 H) (un : ∀ F ∈ H, F.card=k) (ok : Corta H S)
    (sub : K ⊆ H) (hr : Resiste K (T+1)) (tk : T ≤ k) (rank : k ≤ 2*T)
    (pk : 0 < k) (cover : Fractional K V ω u) :
    165*(T : ℚ) ≤ 15*k+(quad S).card+144*k*u+72 := by
  have un' : ∀ F ∈ K, F.card=k := fun F h => un F (sub h)
  obtain ⟨A,L,μ,w,D⟩ := select_frame cover un' hr tk (by omega)
  have c := leak hp un ok sub hr D.core_card D.exterior
  have cr : 21*(T:ℚ) ≤ 15*k+(quad S).card+72*w+72 := by exact_mod_cast c
  have prod := D.exterior_product cover un'
  have bound : (1:ℚ) ≤ 2*u := by
    have rt : (k:ℚ) ≤ 2*T := by exact_mod_cast rank
    have p : (0:ℚ) < k := by exact_mod_cast pk
    apply le_of_mul_le_mul_left _ p
    linarith only [rt,prod,mul_nonneg (Nat.cast_nonneg w) (cover.nonneg_u D.anchor)]
  linarith only [cr,prod,mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℚ) w)]

theorem budget (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ok : Corta H S) (tk : T ≤ k) (pk : 0 < k) (rk : 3*k ≤ 4*T)
    (cover : Cover H V ω δ) (zv : Z ⊆ V) (size : 2*Z.card+k ≤ 2*T) :
    576*(k:ℚ)*(∑ x ∈ Z, ω x) ≤
      141*k+660*Z.card+576*k*δ+4*(quad S).card+288 := by
  have r := restrictCover cover zv
  let u := (∑ x ∈ V \ Z, ω x) - 1
  have m : u ≤ 1+δ-(∑ x ∈ Z, ω x) := by unfold u;linarith only [r.total]
  have pk' : (0:ℚ) < k := by exact_mod_cast pk
  by_cases hu : u ≤ 1
  · have C : Fractional (remaining H Z) (V \ Z) ω u :=
      ⟨r.inside,r.nonneg,r.covers,by unfold u;ring,hu⟩
    have hd := leftOver (Z:=Z) hr (by omega)
    have low := frameCost (K:=remaining H Z) hp un ok (fun _ h => h.1) hd (by omega) (by omega) pk C
    have rt : 3*(k:ℚ) ≤ 4*((T-Z.card:ℕ):ℚ)+4*Z.card := by
      exact_mod_cast (show 3*k ≤ 4*(T-Z.card)+4*Z.card by omega)
    linarith only [rt,low,mul_le_mul_of_nonneg_left m pk'.le]
  · have ma : (∑ x ∈ Z, ω x) ≤ δ := by linarith only [m,hu]
    linarith only [mul_le_mul_of_nonneg_left ma pk'.le,pk',
      Nat.cast_nonneg (α:=ℚ) Z.card,Nat.cast_nonneg (α:=ℚ) (quad S).card]

#print axioms frameCost
#print axioms budget
end Transfer
