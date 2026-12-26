-- A bound on the number of vertices from the Fano plane.
import Erdos644.Defs
import Erdos644.Cobertura

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

def fanoLine : Fin 7 → Finset (Fin 7) :=
  ![{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]

theorem fano_inter : ∀ a b : Fin 7, ∃ q, q ∈ fanoLine a ∧ q ∈ fanoLine b := by
  decide

theorem fano_deg : ∀ q : Fin 7, (Finset.univ.filter (fun l => q ∈ fanoLine l)).card = 3 := by
  decide

def IsProjection (H : Finset (Finset V)) (p : V → V) : Prop :=
  ∀ E ∈ H, ∀ x ∈ E, p x ∈ E

theorem fano_static [Fintype V] (H : Finset (Finset V)) (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) (p : V → V) (hp : IsProjection H p)
    (hcard : (Finset.univ.image p).card ≤ 7 * ((tau H - 1) / 3)) : ¬ P7 H := by
  intro hP7
  have hpos : 1 ≤ tau H := one_le_tau hne hE

  obtain ⟨A, hAcard, hAcov⟩ := split_cover 7 ((tau H - 1) / 3) (Finset.univ.image p) hcard

  have hl : ∀ v : V, ∃ l : Fin 7, p v ∈ A l := fun v =>
    hAcov (p v) (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  choose ℓ hℓ using hl

  let Sq : Fin 7 → Finset V := fun q =>
    (Finset.univ.filter (fun l => q ∈ fanoLine l)).biUnion A
  have hSq : ∀ q, (Sq q).card < tau H := by
    intro q
    have h1 := Finset.card_biUnion_le (s := Finset.univ.filter (fun l => q ∈ fanoLine l)) (t := A)
    have h2 : ∑ l ∈ Finset.univ.filter (fun l => q ∈ fanoLine l), (A l).card ≤
        3 * ((tau H - 1) / 3) := by
      calc _ ≤ ∑ l ∈ Finset.univ.filter (fun l => q ∈ fanoLine l), (tau H - 1) / 3 :=
            Finset.sum_le_sum (fun l _ => hAcard l)
        _ = 3 * ((tau H - 1) / 3) := by
            rw [Finset.sum_const, fano_deg q, smul_eq_mul]
    have : (Sq q).card ≤ 3 * ((tau H - 1) / 3) := le_trans h1 h2
    omega
  choose F hFmem hFdisj using fun q => exists_reply (H := H) (hSq q)

  set S : Finset (Finset V) := Finset.univ.image F with hS
  have hSsub : S ⊆ H := by
    intro G hG
    rw [hS, Finset.mem_image] at hG
    obtain ⟨q, -, rfl⟩ := hG
    exact hFmem q
  have hScard : S.card ≤ 7 := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin 7))) (f := F)
    simpa [hS] using this
  obtain ⟨X, hX, htr⟩ := hP7 S hSsub hScard

  have hq : ∃ q : Fin 7, ∀ z ∈ X, q ∈ fanoLine (ℓ z) := by
    rcases exists_pair_cover hX with h | ⟨a, h⟩ | ⟨a, b, h⟩
    · subst h
      exact ⟨0, by simp⟩
    · subst h
      obtain ⟨q, hq, -⟩ := fano_inter (ℓ a) (ℓ a)
      exact ⟨q, by simpa using hq⟩
    · subst h
      obtain ⟨q, hqa, hqb⟩ := fano_inter (ℓ a) (ℓ b)
      refine ⟨q, ?_⟩
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hqa
      · rw [Finset.mem_singleton.mp hz]; exact hqb
  obtain ⟨q, hq⟩ := hq
  obtain ⟨z, hzX, hzF⟩ := htr (F q) (by simp [hS])

  have hpz : p z ∈ F q := hp (F q) (hFmem q) z hzF
  have hin : p z ∈ Sq q := by
    rw [Finset.mem_biUnion]
    exact ⟨ℓ z, by simpa using hq z hzX, hℓ z⟩
  exact (Finset.disjoint_left.mp (hFdisj q)) hpz hin

end Erdos644
