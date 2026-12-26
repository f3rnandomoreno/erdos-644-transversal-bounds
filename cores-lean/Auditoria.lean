import Erdos644

/-! Auditoría: enunciados finales y axiomas. Ejecutar con `lake env lean Auditoria.lean`. -/

open Erdos644

-- Teorema `frac`, cota (F)
#check @Erdos644.frac_bound
#print axioms Erdos644.frac_bound
-- Teorema `frac`, cota (F⁺)
#check @Erdos644.frac_plus_le_two
#print axioms Erdos644.frac_plus_le_two
#check @Erdos644.frac_plus_ge_two
#print axioms Erdos644.frac_plus_ge_two
-- Corolario `cor`, primera afirmación
#check @Erdos644.frac_cor
#print axioms Erdos644.frac_cor
-- Teorema 1 (`main`) completo, con Z ≠ ∅: forma literal y forma generalizada
#check @Erdos644.main_theorem
#print axioms Erdos644.main_theorem
#check @Erdos644.main_theorem_gen
#print axioms Erdos644.main_theorem_gen
#print Erdos644.sParam
-- «Forbidding a set of low-degree points»: punto pesado, voraz, cota logarítmica
#check @Erdos644.heavy_point
#print axioms Erdos644.heavy_point
#check @Erdos644.greedy_log
#print axioms Erdos644.greedy_log
#check @Erdos644.forbidCost_of_degree
#print axioms Erdos644.forbidCost_of_degree
-- Teorema `main` con coste abstracto s (ForbidCost) y caso Z = ∅
#check @Erdos644.anchored_bound_gen
#print axioms Erdos644.anchored_bound_gen
#check @Erdos644.anchored_bound_gen0
#print axioms Erdos644.anchored_bound_gen0
#check @Erdos644.anchored_bound
#print axioms Erdos644.anchored_bound
-- Proposición `local` (Z general, coste s)
#check @Erdos644.local_prop
#print axioms Erdos644.local_prop
#check @Erdos644.local_prop_replies
#print axioms Erdos644.local_prop_replies
-- Proposición `equality` completa (P₇, t, τ*, igualdad en (F) y (F⁺))
#check @Erdos644.equality_prop
#print axioms Erdos644.equality_prop
#check @Erdos644.complete_P7
#print axioms Erdos644.complete_P7
#check @Erdos644.absence_core
#print axioms Erdos644.absence_core
#check @Erdos644.equality_family
#print axioms Erdos644.equality_family

-- Instanciaciones: pesos reales (como en el manuscrito) y racionales
example {V : Type} [DecidableEq V] [Fintype V] (H : Finset (Finset V)) (k : ℕ)
    (hne : H.Nonempty) (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → ℝ) (hw : IsFracCover H w) :
    (tau H : ℝ) ≤ k * (4 * (∑ v, w v) - 1) / 8 + 9 / 8 :=
  frac_bound H k hne hE hk hP7 w hw

example {V : Type} [DecidableEq V] [Fintype V] (H : Finset (Finset V)) (k : ℕ)
    (hne : H.Nonempty) (hE : ∀ E ∈ H, E.Nonempty) (hk : RankLE H k) (hP7 : P7 H)
    (w : V → ℚ) (hw : IsFracCover H w) :
    (tau H : ℚ) ≤ k * (4 * (∑ v, w v) - 1) / 8 + 9 / 8 :=
  frac_bound H k hne hE hk hP7 w hw

-- No vacuidad: la familia completa binom([9],5) (m = 1) cumple todas las hipótesis de (F),
-- y (F) con el peso uniforme 1/5 da exactamente t = 5.
example : (tau (complete 9 5) : ℚ) ≤ (5 : ℕ) * (4 * (∑ _v : Fin 9, (1 : ℚ) / (5 : ℕ)) - 1) / 8 + 9 / 8 :=
  frac_bound (complete 9 5) 5 (Finset.powersetCard_nonempty.mpr (by simp))
    (complete_nonempty_edges 9 5 (by norm_num))
    (fun E hE => (Finset.mem_powersetCard.mp hE).2.le) (complete_P7 1 le_rfl)
    _ (complete_uniform_cover 9 5 (by norm_num)).1
example : tau (complete 9 5) = 5 := tau_complete 9 5 (by norm_num) (by norm_num)
