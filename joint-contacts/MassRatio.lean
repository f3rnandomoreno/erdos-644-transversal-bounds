import MassHalf

/-!
One probability measure, independent of all the original comparison
lists. The inequalities are written without division.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem ratio {K L W M g : ℚ} (pk : 0 ≤ K) (ll : 0 ≤ L)
    (small : 2*M ≤ 1) (large : 3*M ≤ W)
    (loss : K*L ≤ K*M - g) (gg : 0 ≤ g) :
    3*K*L ≤ (K-2*g)*W := by
  have pos : 0 ≤ K - 2*g := by
    linarith only [mul_nonneg pk ll,loss,mul_le_mul_of_nonneg_left small pk]
  linarith only [loss,mul_le_mul_of_nonneg_left large pos,
    mul_le_mul_of_nonneg_left small gg]

theorem probability (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (ok : Corta H R) (g : ℚ) (gg : 0 ≤ g)
    (room : g + toll U R + 4*(k : ℚ)*δ ≤ Z.card) :
    (2*k+2*g)*(∑ x ∈ U, ω x) ≤ 3*k*(∑ x ∈ U ∩ triples R, ω x) := by
  have pk : (0 : ℚ) ≤ k := Nat.cast_nonneg _
  have small : 2*((∑ x ∈ Z, ω x)-δ) ≤ 1 := by linarith only [half h top good]
  have large : 3*((∑ x ∈ Z, ω x)-δ) ≤ ∑ x ∈ U, ω x := by linarith only [good.2]
  have ll : 0 ≤ ∑ x ∈ U \ triples R, ω x := sum_nonneg fun x hx =>
    h.nonneg _ (mem_sdiff.mp (good.1 (mem_sdiff.mp hx).1)).1
  have loss : (k : ℚ)*(∑ x ∈ U \ triples R, ω x) ≤ k*((∑ x ∈ Z, ω x)-δ) - g := by
    have low : 0 ≤ (Z.card : ℚ) - toll U R := by
      linarith only [room,gg,mul_nonneg pk nn]
    unfold toll at low room
    linarith only [room,mul_le_mul_of_nonneg_left (single h top ok good.1) pk,
      mul_le_mul_of_nonneg_right top.big low]
  have split := sum_inter_add_sum_sdiff U (triples R) ω
  linarith only [ratio pk ll small large loss gg,congrArg (fun x : ℚ => (k : ℚ)*x) split]

#print axioms ratio
#print axioms probability
end ManyContacts
