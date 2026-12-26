/-
Erdős 644 · **Teorema 1 (`main`) de cores.tex, completo (con `Z ≠ ∅`).**

Enunciado del manuscrito. `H` es una familia finita no vacía de subconjuntos no vacíos de `V`, de
tamaño `≤ k`, con `P₇`. Sean `t = τ(H)`, `B = t − 1` y `A ∈ H` con `|A| = a`. Se toma
`V = A ⊔ T ⊔ R ⊔ Z` con `|T| = B + c` (`c ≥ 0` entero), y cada punto de `Z` está en a lo sumo
`D` aristas (`D ≥ 1` entero). Además `s = 0` si `Z = ∅` y `s = ⌈(35k)^{1/3} log(kD)⌉ + 1` en
otro caso. Si `|E ∩ R| ≤ d` para toda arista y `d + s ≤ a`, entonces

  t ≤ θ + 5/4,  θ = 3a/4 + c/2 + 3(d+s)/4,

y si `a + d + s` y `a − d − s` son múltiplos de 4, entonces `t ≤ ⌈θ⌉`.
-/
import Erdos644.Greedy

set_option linter.unusedSectionVars false
set_option linter.style.header false
set_option linter.unusedDecidableInType false
set_option linter.unusedVariables false

namespace Erdos644

open Finset

variable {V : Type*} [DecidableEq V]

/-- **Teorema `main`**, forma generalizada: basta `|A| ≤ a` y `|T| ≤ B + c`, sin disjunción, y
basta que `A ∪ T ∪ R ∪ Z` contenga los puntos de las aristas (`V` puede ser infinito).
Conclusión en enteros: `4t ≤ 3a + 2c + 3(d+s) + 5`, y `4t ≤ 3a + 2c + 3(d+s) + 3` si
`4 ∣ a ± (d+s)`. -/
theorem main_theorem_gen (H : Finset (Finset V)) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (k : ℕ) (hk : RankLE H k) (hP7 : P7 H)
    (A : Finset V) (hA : A ∈ H) (T R Z : Finset V)
    (hcov : ∀ E ∈ H, ∀ v ∈ E, v ∈ A ∨ v ∈ T ∨ v ∈ R ∨ v ∈ Z)
    (D : ℕ) (hD : 1 ≤ D) (hdeg : ∀ z ∈ Z, (H.filter (fun E => z ∈ E)).card ≤ D)
    (a c d : ℕ) (ha : A.card ≤ a) (hT : T.card ≤ tau H - 1 + c)
    (hR : ∀ E ∈ H, (E ∩ R).card ≤ d) (hds : d + sParam k D Z ≤ a) :
    4 * tau H ≤ 3 * a + 2 * c + 3 * (d + sParam k D Z) + 5 ∧
      (4 ∣ a + (d + sParam k D Z) → 4 ∣ a - (d + sParam k D Z) →
        4 * tau H ≤ 3 * a + 2 * c + 3 * (d + sParam k D Z) + 3) := by
  obtain ⟨E0, hE0⟩ := hne
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt ((card_pos.mpr (hE E0 hE0)).trans_le (hk E0 hE0))
  exact anchored_bound_gen H hP7 A hA T R Z hcov k
    (fun E hE' => (card_le_card inter_subset_left).trans (hk E hE')) (sParam k D Z)
    (forbidCost_of_degree H hP7 hE k hk1 hk Z D hD hdeg) a c d ha hT hR hds

/-- **Teorema 1 (`main`) de cores.tex**, con las hipótesis literales del manuscrito:
`V = A ⊔ T ⊔ R ⊔ Z`, `|A| = a`, `|T| = B + c`, grado `≤ D` en `Z`, `|E ∩ R| ≤ d`, `d + s ≤ a`.
Conclusión: `t ≤ θ + 5/4` con `θ = 3a/4 + c/2 + 3(d+s)/4`, y `t ≤ ⌈θ⌉` si `4 ∣ a + d + s` y
`4 ∣ a − d − s`. -/
theorem main_theorem (H : Finset (Finset V)) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (k : ℕ) (hk : RankLE H k) (hP7 : P7 H)
    (A : Finset V) (hA : A ∈ H) (T R Z : Finset V)
    (hAT : Disjoint A T) (hAR : Disjoint A R) (hAZ : Disjoint A Z) (hTR : Disjoint T R)
    (hTZ : Disjoint T Z) (hRZ : Disjoint R Z)
    (hcov : ∀ v, v ∈ A ∨ v ∈ T ∨ v ∈ R ∨ v ∈ Z)
    (D : ℕ) (hD : 1 ≤ D) (hdeg : ∀ z ∈ Z, (H.filter (fun E => z ∈ E)).card ≤ D)
    (a c d : ℕ) (ha : A.card = a) (hT : T.card = tau H - 1 + c)
    (hR : ∀ E ∈ H, (E ∩ R).card ≤ d) (hds : d + sParam k D Z ≤ a) :
    (tau H : ℚ) ≤ (3 * a / 4 + c / 2 + 3 * (d + sParam k D Z) / 4) + 5 / 4 ∧
      (4 ∣ a + d + sParam k D Z → 4 ∣ a - d - sParam k D Z →
        (tau H : ℤ) ≤ ⌈(3 * a / 4 + c / 2 + 3 * (d + sParam k D Z) / 4 : ℚ)⌉) := by
  obtain ⟨h1, h2⟩ := main_theorem_gen H hne hE k hk hP7 A hA T R Z
    (fun _ _ v _ => hcov v) D hD hdeg a c d ha.le hT.le hR hds
  refine ⟨?_, fun hd1 hd2 => ?_⟩
  · have : ((4 * tau H : ℕ) : ℚ) ≤ ((3 * a + 2 * c + 3 * (d + sParam k D Z) + 5 : ℕ) : ℚ) := by
      exact_mod_cast h1
    push_cast at this ⊢
    linarith
  · have h3 := h2 (by rwa [← add_assoc]) (by rwa [Nat.sub_sub] at hd2)
    rw [Int.le_ceil_iff]
    have : ((4 * tau H : ℕ) : ℚ) ≤ ((3 * a + 2 * c + 3 * (d + sParam k D Z) + 3 : ℕ) : ℚ) := by
      exact_mod_cast h3
    push_cast at this ⊢
    linarith

end Erdos644
