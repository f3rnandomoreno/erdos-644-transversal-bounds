import ContactEndpoint
/-!
Every degree-three centre L of a five-position prefix is allowed.
The completing row F need not minimise its intersection with L.
For a set U outside F, losses involve L ∩ F only once.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Presion
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {V Z U : Finset α} {k T z : ℕ} {R R₁ R₂ R₃ S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

open Positive
variable {A B C D E F L P Q I J : Finset α}

theorem centreLoss (h : Cover H V ω δ) (hf : F ∈ H)
    (hl : L ∈ centres H) (uv : U ⊆ V) (out : Disjoint U F) :
    (∑ x ∈ U \ L, ω x) ≤ (∑ x ∈ L ∩ F, ω x) + 3*δ := by
  obtain ⟨A,ha,B,hb,C,hc,D,hd,E,he,cap,eq⟩ := hl
  let R := lista A B C D E F
  have count (x : α) : (occ R x).card = five A B C D E x + ind F x := by
    exact seisFilas A B C D E F x
  have ok : Corta H R := by
    constructor
    · intro i
      unfold R lista
      split <;> assumption
    intro x
    rw [count]
    have := cap x
    unfold ind
    split <;> omega
  have small (x : α) (hx : x ∈ U \ L) : (occ R x).card ≤ 2 := by
    obtain ⟨xu,xl⟩ := mem_sdiff.mp hx
    have := cap x
    have ne := mt (eq x).mpr xl
    rw [count]
    simp only [ind,ite_eq_right (disjoint_left.mp out xu)]
    omega
  have paid := deficit h ok (sdiff_subset.trans uv) small
  have incl : positive ω (quad R) ⊆ L ∩ F := by
    intro x hx
    have t := es_quad.mp (mem_filter.mp hx).1
    rw [count] at t
    rw [mem_inter,eq]
    have := cap x
    unfold ind at t
    split at t <;> grind
  exact paid.trans (add_le_add_left (sum_le_sum_of_subset_of_nonneg incl
    fun _ hx _ => h.nonneg _ (h.inside F hf (mem_inter.mp hx).2)) _)

theorem centreBound (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (hf : F ∈ H) (hl : L ∈ centres H) (uv : U ⊆ V \ Z) (out : Disjoint U F)
    (pay : (∑ x ∈ Z, ω x) ≤ (∑ x ∈ U, ω x) + 3*δ) :
    (Z.card : ℚ) ≤ (U ∩ L).card + (L ∩ F).card + 6*k*δ := by
  have cap := mass_le (A:=U ∩ L) (ω:=ω) (μ:=μ) (fun _ hx => top.low _ (uv (mem_inter.mp hx).1))
  have loss' := centreLoss h hf hl (uv.trans sdiff_subset) out
  have price := upperTop top ((inter_subset_right (s₁:=L)).trans (h.inside F hf))
  let y : ℚ := (U ∩ L).card + (L ∩ F).card
  have tax : μ*Z.card ≤ μ*y + 6*δ := by
    unfold y
    linarith only [cap,pay,loss',price,sum_inter_add_sum_sdiff U L ω]
  change (Z.card : ℚ) ≤ y + _
  rcases le_total (Z.card : ℚ) y with a|a
  · have := mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) nn
    linarith only [this,a]
  linarith only [mul_le_mul_of_nonneg_right top.big (sub_nonneg.mpr a),
    mul_le_mul_of_nonneg_left tax (Nat.cast_nonneg (α:=ℚ) k)]

#print axioms centreLoss
#print axioms centreBound
end ContactWeights
