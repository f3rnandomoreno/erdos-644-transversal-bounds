-- The elementary rank bound and existence of a critical subfamily.
import Erdos644.FanoEstatico
set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

theorem pair_of_card_le_two {T : Finset V} (hT : T.card ≤ 2) {z1 z2 : V} (h1 : z1 ∈ T)
    (h2 : z2 ∈ T) (hne : z1 ≠ z2) : ∀ z ∈ T, z = z1 ∨ z = z2 := by
  intro z hz
  by_contra hcon
  push Not at hcon
  have hsub : ({z, z1, z2} : Finset V) ⊆ T := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({z, z1, z2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hcon.1, hcon.2]),
      Finset.card_insert_of_notMem (by simpa using hne)]
    simp
  have := Finset.card_le_card hsub
  omega

theorem exists_min_transversal [Fintype V] (H : Finset (Finset V)) (hE : ∀ E ∈ H, E.Nonempty) :
    ∃ X : Finset V, IsTransversal H X ∧ X.card = tau H := by
  have hmem : tau H ∈ {n : ℕ | ∃ X : Finset V, IsTransversal H X ∧ X.card = n} :=
    Nat.sInf_mem ⟨_, _, isTransversal_univ hE, rfl⟩
  exact hmem

theorem tau_le_succ_of_P7 (H : Finset (Finset V)) (k : ℕ) (hu : IsUniform H k) (hP7 : P7 H) :
    tau H ≤ k + 1 := by
  by_contra hcon
  push Not at hcon
  have hnonempty : H.Nonempty := by
    by_contra hH
    rw [Finset.not_nonempty_iff_eq_empty] at hH
    have : IsTransversal H ∅ := by intro E hE; simp [hH] at hE
    have := tau_le_card this
    simp at this
    omega
  obtain ⟨E, hE⟩ := hnonempty
  by_cases hint : ∀ F ∈ H, ¬ Disjoint E F
  · have : IsTransversal H E := by
      intro F hF
      have := hint F hF
      rw [Finset.not_disjoint_iff] at this
      obtain ⟨x, hxE, hxF⟩ := this
      exact ⟨x, hxE, hxF⟩
    have := tau_le_card this
    rw [hu E hE] at this
    omega
  · push Not at hint
    obtain ⟨F, hF, hdisj⟩ := hint
    have hEc := hu E hE
    have hFc := hu F hF
    obtain ⟨Ea, hEac, hEav⟩ := split_cover 2 ((k + 1) / 2) E (by omega)
    obtain ⟨Fb, hFbc, hFbv⟩ := split_cover 2 ((k + 1) / 2) F (by omega)
    have hZ : ∀ p : Fin 2 × Fin 2, (Ea p.1 ∪ Fb p.2).card < tau H := by
      intro p
      have := Finset.card_union_le (Ea p.1) (Fb p.2)
      have h1 := hEac p.1
      have h2 := hFbc p.2
      omega
    choose G hGmem hGdisj using fun p : Fin 2 × Fin 2 => exists_reply (H := H) (hZ p)
    set S : Finset (Finset V) := insert E (insert F (Finset.univ.image G)) with hS
    have hSsub : S ⊆ H := by
      intro D hD
      rw [hS, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hD
      rcases hD with rfl | rfl | ⟨p, -, rfl⟩
      · exact hE
      · exact hF
      · exact hGmem p
    have hScard : S.card ≤ 7 := by
      have h1 := Finset.card_insert_le E (insert F (Finset.univ.image G))
      have h2 := Finset.card_insert_le F (Finset.univ.image G)
      have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 2 × Fin 2))) (f := G)
      simp at h3
      rw [hS]; omega
    obtain ⟨T, hT, htr⟩ := hP7 S hSsub hScard
    obtain ⟨z1, hz1T, hz1E⟩ := htr E (by simp [hS])
    obtain ⟨z2, hz2T, hz2F⟩ := htr F (by simp [hS])
    have hne : z1 ≠ z2 := fun h => (Finset.disjoint_left.mp hdisj) hz1E (h ▸ hz2F)
    have hpair := pair_of_card_le_two hT hz1T hz2T hne
    obtain ⟨i, hi⟩ := hEav z1 hz1E
    obtain ⟨j, hj⟩ := hFbv z2 hz2F
    obtain ⟨z, hzT, hzG⟩ := htr (G (i, j)) (by simp [hS])
    have hd := Finset.disjoint_left.mp (hGdisj (i, j))
    rcases hpair z hzT with rfl | rfl
    · exact hd hzG (Finset.mem_union_left _ hi)
    · exact hd hzG (Finset.mem_union_right _ hj)

theorem tau_mono {F G : Finset (Finset V)} (hFG : F ⊆ G) [Fintype V]
    (hne : ∀ E ∈ G, E.Nonempty) : tau F ≤ tau G := by
  obtain ⟨T, hT, hc⟩ := exists_min_transversal G hne
  rw [← hc]
  exact tau_le_card (fun E hE => hT E (hFG hE))

variable [Fintype V]
theorem exists_critical (H : Finset (Finset V)) (hne : ∀ E ∈ H, E.Nonempty) :
    ∃ H₀ ⊆ H, tau H₀ = tau H ∧ ∀ E ∈ H₀, tau (H₀.erase E) < tau H₀ := by
  obtain ⟨H₀, hH₀, hmin⟩ := Finset.exists_min_image (H.powerset.filter (fun F => tau F = tau H))
    Finset.card ⟨H, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hH₀
  obtain ⟨hsub, hτ⟩ := hH₀
  refine ⟨H₀, hsub, hτ, fun E hE => ?_⟩
  have hle : tau (H₀.erase E) ≤ tau H₀ :=
    tau_mono (Finset.erase_subset _ _) (fun F hF => hne F (hsub hF))
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hmem : H₀.erase E ∈ H.powerset.filter (fun F => tau F = tau H) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(Finset.erase_subset _ _).trans hsub, heq.trans hτ⟩
  have := hmin _ hmem
  have h2 := Finset.card_erase_lt_of_mem hE
  omega

def Q1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ (V : Type) [DecidableEq V] [Fintype V] (H : Finset (Finset V)),
      IsUniform H k → P7 H → (tau H : ℝ) ≤ (3 / 4 + ε) * k
end Erdos644
