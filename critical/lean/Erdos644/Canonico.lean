-- Completion, deletion of dominated vertices and the canonical reduction.
import Erdos644.Bounds

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos644

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

lemma P7_nonempty {H : Finset (Finset V)} (p7 : P7 H) : ∀ E ∈ H, E.Nonempty := by
  intro E hE
  obtain ⟨X, _, hX⟩ := p7 {E} (Finset.singleton_subset_iff.mpr hE) (by simp)
  obtain ⟨x, _, hx⟩ := hX E (Finset.mem_singleton_self E)
  exact ⟨x, hx⟩

lemma tau_vacia : tau (∅ : Finset (Finset V)) = 0 := by
  have := tau_le_card (H := (∅ : Finset (Finset V))) (X := ∅) (fun E hE => by simp at hE)
  simpa using this

lemma tau_le_de {U U' : Type*} [DecidableEq U] [DecidableEq U'] (A : Finset (Finset U))
    (B : Finset (Finset U')) (f : ∀ X, IsTransversal A X → ∃ Y, IsTransversal B Y ∧ Y.card ≤ X.card)
    (ex : ∃ X, IsTransversal A X) : tau B ≤ tau A := by
  obtain ⟨X0, h0⟩ := ex
  have mem : tau A ∈ {n : ℕ | ∃ X : Finset U, IsTransversal A X ∧ X.card = n} :=
    Nat.sInf_mem ⟨_, X0, h0, rfl⟩
  obtain ⟨X, hX, c⟩ := mem
  obtain ⟨Y, hY, c'⟩ := f X hX
  exact (tau_le_card hY).trans (by omega)

lemma tau_sin {U : Type*} [DecidableEq U] (A : Finset (Finset U))
    (h : ¬ ∃ X, IsTransversal A X) : tau A = 0 := by
  have : {n : ℕ | ∃ X : Finset U, IsTransversal A X ∧ X.card = n} = ∅ :=
    Set.eq_empty_of_forall_notMem fun n ⟨X, hX, _⟩ => h ⟨X, hX⟩
  rw [tau, this, Nat.sInf_empty]

lemma tau_igual {A : Finset (Finset V)} {B : Finset (Finset W)}
    (ab : ∀ X, IsTransversal A X → ∃ Y, IsTransversal B Y ∧ Y.card ≤ X.card)
    (ba : ∀ Y, IsTransversal B Y → ∃ X, IsTransversal A X ∧ X.card ≤ Y.card) : tau A = tau B := by
  by_cases hA : ∃ X, IsTransversal A X
  · have hB : ∃ Y, IsTransversal B Y := by
      obtain ⟨X, hX⟩ := hA
      obtain ⟨Y, hY, _⟩ := ab X hX
      exact ⟨Y, hY⟩
    exact le_antisymm (tau_le_de B A ba hB) (tau_le_de A B ab hA)
  · have hB : ¬ ∃ Y, IsTransversal B Y := fun ⟨Y, hY⟩ => by
      obtain ⟨X, hX, _⟩ := ba Y hY
      exact hA ⟨X, hX⟩
    rw [tau_sin A hA, tau_sin B hB]

def compl (G : Finset (Finset V)) (K : ℕ) : Finset (Finset V) :=
  (Finset.univ.powersetCard K).filter (fun F => ∃ E ∈ G, E ⊆ F)

lemma mem_compl' {G : Finset (Finset V)} {K : ℕ} {F : Finset V} :
    F ∈ compl G K ↔ F.card = K ∧ ∃ E ∈ G, E ⊆ F := by
  simp [compl, Finset.mem_powersetCard]

theorem compl_uniforme (G : Finset (Finset V)) (K : ℕ) : IsUniform (compl G K) K :=
  fun F hF => (mem_compl'.mp hF).1

theorem compl_P7 {G : Finset (Finset V)} (p7 : P7 G) (K : ℕ) : P7 (compl G K) := by
  intro S hS h7
  have h : ∀ F ∈ S, ∃ E ∈ G, E ⊆ F := fun F hF => (mem_compl'.mp (hS hF)).2
  choose f fG fF using h
  obtain ⟨T, hT⟩ : ∃ T, T = S.attach.image fun F => f F.1 F.2 := ⟨_, rfl⟩
  have TG : T ⊆ G := fun E hE => by
    rw [hT] at hE
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hE
    exact fG _ _
  have T7 : T.card ≤ 7 := by
    rw [hT]; exact Finset.card_image_le.trans (by simpa using h7)
  obtain ⟨X, X2, hX⟩ := p7 T TG T7
  refine ⟨X, X2, fun F hF => ?_⟩
  obtain ⟨x, xX, xf⟩ := hX (f F hF)
    (by rw [hT]; exact Finset.mem_image.mpr ⟨⟨F, hF⟩, Finset.mem_attach _ _, rfl⟩)
  exact ⟨x, xX, fF F hF xf⟩

theorem compl_tau {G : Finset (Finset V)} (ne : ∀ E ∈ G, E.Nonempty) (K : ℕ) (rk : RankLE G K)
    (n : K + tau G ≤ Fintype.card V + 1) : tau (compl G K) = tau G := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨E0, h0⟩
  · have : compl (∅ : Finset (Finset V)) K = ∅ :=
      Finset.eq_empty_of_forall_notMem fun F hF => by
        obtain ⟨E, hE, _⟩ := (mem_compl'.mp hF).2
        simp at hE
    rw [this]
  have K1 : 1 ≤ K := (Finset.card_pos.mpr (ne E0 h0)).trans_le (rk E0 h0)
  have neC : ∀ F ∈ compl G K, F.Nonempty := fun F hF =>
    Finset.card_pos.mp (by rw [(mem_compl'.mp hF).1]; omega)
  apply le_antisymm
  · obtain ⟨X, hX, c⟩ := exists_min_transversal G ne
    rw [← c]
    refine tau_le_card fun F hF => ?_
    obtain ⟨E, hE, sub⟩ := (mem_compl'.mp hF).2
    obtain ⟨x, xX, xE⟩ := hX E hE
    exact ⟨x, xX, sub xE⟩
  · obtain ⟨Z, hZ, c⟩ := exists_min_transversal (compl G K) neC
    rw [← c]
    by_contra h
    obtain ⟨E, hE, d⟩ := exists_reply (H := G) (S := Z) (by omega)
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
    rw [Finset.card_univ] at h1
    obtain ⟨F, EF, FZ, Fc⟩ := Finset.exists_subsuperset_card_eq (s := E) (t := Finset.univ \ Z)
      (n := K) (fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp d hx⟩)
      (rk E hE) (by omega)
    obtain ⟨x, xZ, xF⟩ := hZ F (mem_compl'.mpr ⟨Fc, E, hE, EF⟩)
    exact (Finset.mem_sdiff.mp (FZ xF)).2 xZ

def Domina (H : Finset (Finset V)) (x y : V) : Prop := x ≠ y ∧ ∀ E ∈ H, x ∈ E → y ∈ E

def borrar (x : V) (H : Finset (Finset V)) : Finset (Finset V) := H.image (fun E => E.erase x)

def cambia (x y : V) (X : Finset V) : Finset V := if x ∈ X then insert y (X.erase x) else X

lemma cambia_card (x y : V) (X : Finset V) : (cambia x y X).card ≤ X.card := by
  unfold cambia
  split
  · have := Finset.card_insert_le y (X.erase x)
    have := Finset.card_erase_add_one (s := X) (a := x) (by assumption)
    omega
  · exact le_rfl

lemma cambia_transversal {S : Finset (Finset V)} {x y : V} (d : Domina S x y) {X : Finset V}
    (hX : IsTransversal S X) : IsTransversal (borrar x S) (cambia x y X) := by
  intro E hE
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
  obtain ⟨z, zX, zF⟩ := hX F hF
  unfold cambia
  by_cases zx : z = x
  · subst zx
    rw [if_pos zX]
    exact ⟨y, Finset.mem_insert_self _ _, Finset.mem_erase.mpr ⟨d.1.symm, d.2 F hF zF⟩⟩
  · refine ⟨z, ?_, Finset.mem_erase.mpr ⟨zx, zF⟩⟩
    split
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨zx, zX⟩)
    · exact zX

lemma transversal_de_borrar {S : Finset (Finset V)} {x : V} {X : Finset V}
    (hX : IsTransversal (borrar x S) X) : IsTransversal S X := by
  intro E hE
  obtain ⟨z, zX, zE⟩ := hX (E.erase x) (Finset.mem_image_of_mem _ hE)
  exact ⟨z, zX, Finset.mem_of_mem_erase zE⟩

theorem tau_borrar {S : Finset (Finset V)} {x y : V} (d : Domina S x y) :
    tau (borrar x S) = tau S :=
  tau_igual (fun X hX => ⟨X, transversal_de_borrar hX, le_rfl⟩)
    (fun Y hY => ⟨cambia x y Y, cambia_transversal d hY, cambia_card x y Y⟩)

lemma domina_sub {H S : Finset (Finset V)} {x y : V} (d : Domina H x y) (h : S ⊆ H) :
    Domina S x y := ⟨d.1, fun E hE => d.2 E (h hE)⟩

theorem P7_borrar {H : Finset (Finset V)} {x y : V} (d : Domina H x y) :
    P7 (borrar x H) ↔ P7 H := by
  constructor
  · intro p7 S hS h7
    obtain ⟨X, X2, hX⟩ := p7 (borrar x S) (Finset.image_subset_image hS)
      (Finset.card_image_le.trans h7)
    exact ⟨X, X2, transversal_de_borrar hX⟩
  · intro p7 T hT h7
    have h : ∀ E ∈ T, ∃ F ∈ H, F.erase x = E := fun E hE => Finset.mem_image.mp (hT hE)
    choose f fH fe using h
    obtain ⟨S, hS⟩ : ∃ S, S = T.attach.image fun E => f E.1 E.2 := ⟨_, rfl⟩
    have SH : S ⊆ H := fun F hF => by
      rw [hS] at hF
      obtain ⟨E, _, rfl⟩ := Finset.mem_image.mp hF
      exact fH _ _
    have S7 : S.card ≤ 7 := by
      rw [hS]; exact Finset.card_image_le.trans (by simpa using h7)
    obtain ⟨X, X2, hX⟩ := p7 S SH S7
    refine ⟨cambia x y X, (cambia_card x y X).trans X2, fun E hE => ?_⟩
    have mem : E ∈ borrar x S :=
      Finset.mem_image.mpr ⟨f E hE, by
        rw [hS]; exact Finset.mem_image.mpr ⟨⟨E, hE⟩, Finset.mem_attach _ _, rfl⟩, fe E hE⟩
    exact cambia_transversal (domina_sub d SH) hX E mem

theorem critica_borrar {H : Finset (Finset V)} {x y : V} (d : Domina H x y)
    (ne : ∀ E ∈ H, E.Nonempty) (cr : ∀ E ∈ H, tau (H.erase E) < tau H) :
    ∀ E ∈ borrar x H, tau ((borrar x H).erase E) < tau (borrar x H) := by
  intro E hE
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
  have sub : (borrar x H).erase (F.erase x) ⊆ borrar x (H.erase F) := fun G hG => by
    obtain ⟨ne', hG'⟩ := Finset.mem_erase.mp hG
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hG'
    exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨fun h => ne' (by rw [h]), hF'⟩)
  have neB : ∀ G ∈ borrar x (H.erase F), G.Nonempty := fun G hG => by
    obtain ⟨F', hF', rfl⟩ := Finset.mem_image.mp hG
    have F'H := Finset.mem_of_mem_erase hF'
    obtain ⟨z, hz⟩ := ne F' F'H
    by_cases zx : z = x
    · exact ⟨y, Finset.mem_erase.mpr ⟨d.1.symm, d.2 F' F'H (zx ▸ hz)⟩⟩
    · exact ⟨z, Finset.mem_erase.mpr ⟨zx, hz⟩⟩
  have le := tau_mono sub neB
  rw [tau_borrar (domina_sub d (Finset.erase_subset _ _))] at le
  rw [tau_borrar d]
  exact lt_of_le_of_lt le (cr F hF)

lemma tau_map (f : W ↪ V) (H : Finset (Finset W)) : tau (H.image (Finset.map f)) = tau H := by
  refine tau_igual (fun X hX => ⟨X.preimage f f.injective.injOn, fun E hE => ?_, ?_⟩)
    (fun Y hY => ⟨Y.map f, fun E hE => ?_, by simp⟩)
  · obtain ⟨z, zX, zE⟩ := hX (E.map f) (Finset.mem_image_of_mem _ hE)
    obtain ⟨w, wE, rfl⟩ := Finset.mem_map.mp zE
    exact ⟨w, Finset.mem_preimage.mpr zX, wE⟩
  · refine Finset.card_le_card_of_injOn f (fun w hw => ?_) f.injective.injOn
    exact Finset.mem_preimage.mp hw
  · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨z, zY, zF⟩ := hY F hF
    exact ⟨f z, Finset.mem_map_of_mem f zY, Finset.mem_map_of_mem f zF⟩

lemma P7_map (f : W ↪ V) (H : Finset (Finset W)) : P7 (H.image (Finset.map f)) ↔ P7 H := by
  constructor
  · intro p7 S hS h7
    obtain ⟨X, X2, hX⟩ := p7 (S.image (Finset.map f)) (Finset.image_subset_image hS)
      (Finset.card_image_le.trans h7)
    refine ⟨X.preimage f f.injective.injOn, le_trans ?_ X2, fun E hE => ?_⟩
    · exact Finset.card_le_card_of_injOn f (fun w hw => Finset.mem_preimage.mp hw) f.injective.injOn
    · obtain ⟨z, zX, zE⟩ := hX (E.map f) (Finset.mem_image_of_mem _ hE)
      obtain ⟨w, wE, rfl⟩ := Finset.mem_map.mp zE
      exact ⟨w, Finset.mem_preimage.mpr zX, wE⟩
  · intro p7 T hT h7
    obtain ⟨S, SH, rfl⟩ := Finset.subset_image_iff.mp hT
    have c : S.card ≤ 7 := by
      rwa [Finset.card_image_of_injective _ (Finset.map_injective f)] at h7
    obtain ⟨X, X2, hX⟩ := p7 S (fun E hE => SH hE) c
    refine ⟨X.map f, by simpa using X2, fun E hE => ?_⟩
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨z, zX, zF⟩ := hX F hF
    exact ⟨f z, Finset.mem_map_of_mem f zX, Finset.mem_map_of_mem f zF⟩

def Hay (t k n : ℕ) : Prop := ∃ H : Finset (Finset (Fin n)), IsUniform H k ∧ P7 H ∧ tau H = t

lemma hay_de {H : Finset (Finset W)} {k : ℕ} (hu : IsUniform H k) (p7 : P7 H) :
    Hay (tau H) k (Fintype.card W) := by
  let f : W ↪ Fin (Fintype.card W) := (Fintype.equivFin W).toEmbedding
  refine ⟨H.image (Finset.map f), fun E hE => ?_, (P7_map f H).mpr p7, tau_map f H⟩
  obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hE
  rw [Finset.card_map]; exact hu F hF

theorem canonico (H : Finset (Finset V)) (k : ℕ) (hu : IsUniform H k) (p7 : P7 H) :
    ∃ k' n, ∃ H' : Finset (Finset (Fin n)), k' ≤ k ∧ IsUniform H' k' ∧ P7 H' ∧ tau H' = tau H ∧
      (∀ E ∈ H', tau (H'.erase E) < tau H') ∧ k' + tau H' ≤ n + 1 ∧
      ((∀ x y, ¬ Domina H' x y) ∨ n + 1 = k' + tau H') := by
  classical
  obtain ⟨t, ht⟩ : ∃ t, t = tau H := ⟨_, rfl⟩
  have ex : ∃ k', ∃ n, Hay t k' n := ⟨k, _, ht ▸ hay_de hu p7⟩
  obtain ⟨k', hk'⟩ : ∃ k', k' = Nat.find ex := ⟨_, rfl⟩
  have exn : ∃ n, Hay t k' n := hk' ▸ Nat.find_spec ex
  have k'k : k' ≤ k := hk' ▸ Nat.find_min' ex ⟨_, ht ▸ hay_de hu p7⟩
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.find exn := ⟨_, rfl⟩
  obtain ⟨H0, u0, p0, t0⟩ : Hay t k' n := hn ▸ Nat.find_spec exn
  obtain ⟨H', sub, tH, cr⟩ := exists_critical H0 (P7_nonempty p0)
  have u' : IsUniform H' k' := fun E hE => u0 E (sub hE)
  have p' : P7 H' := P7_mono p0 sub
  have t' : tau H' = t := tH.trans t0

  have cota : k' + t ≤ n + 1 := by
    rcases H'.eq_empty_or_nonempty with e | ⟨E, hE⟩
    · have z : t = 0 := by rw [← t', e]; exact tau_vacia
      have : k' = 0 := by
        have : Nat.find ex ≤ 0 := Nat.find_min' ex ⟨0, ∅, fun E hE => by simp at hE,
          fun S hS _ => ⟨∅, by simp, fun E hE => by simpa using hS hE⟩, by rw [z]; exact tau_vacia⟩
        omega
      omega
    have k1 : 1 ≤ k' := u' E hE ▸ Finset.card_pos.mpr (P7_nonempty p' E hE)
    have kn : k' ≤ n := by
      have := Finset.card_le_univ E
      rw [u' E hE, Fintype.card_fin] at this
      exact this
    obtain ⟨Z, _, Zc⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (n := n + 1 - k') (by simp; omega)
    have tr : IsTransversal H' Z := fun F hF => by
      by_contra h
      have dis : Disjoint F Z := Finset.disjoint_left.mpr fun x xF xZ => h ⟨x, xZ, xF⟩
      have := Finset.card_le_univ (F ∪ Z)
      rw [Finset.card_union_of_disjoint dis, u' F hF, Zc, Fintype.card_fin] at this
      omega
    have := tau_le_card tr
    omega
  refine ⟨k', n, H', k'k, u', p', t'.trans ht, cr, by omega, ?_⟩
  by_contra h
  simp only [not_or, not_forall, not_not] at h
  obtain ⟨⟨x, y, d⟩, ne'⟩ := h
  have n1 : 1 ≤ n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.succ_le_of_lt x.pos)

  let f : {v : Fin n // v ≠ x} ↪ Fin n := Function.Embedding.subtype _
  obtain ⟨G, hG⟩ : ∃ G : Finset (Finset {v : Fin n // v ≠ x}),
      G = (borrar x H').image (fun E => E.subtype (fun v => v ≠ x)) := ⟨_, rfl⟩
  have vuelta : G.image (Finset.map f) = borrar x H' := by
    rw [hG, Finset.image_image]
    conv_rhs => rw [← Finset.image_id (s := borrar x H')]
    refine Finset.image_congr fun E hE => ?_
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp hE
    exact Finset.subtype_map_of_mem fun v hv => (Finset.mem_erase.mp hv).1
  have pG : P7 G := (P7_map f G).mp (vuelta ▸ (P7_borrar d).mpr p')
  have tG : tau G = t := by rw [← tau_map f G, vuelta, tau_borrar d, t']
  have rk : RankLE G k' := fun E hE => by
    have hE' : E.map f ∈ borrar x H' := vuelta ▸ Finset.mem_image_of_mem _ hE
    obtain ⟨F, hF, e⟩ := Finset.mem_image.mp hE'
    have := Finset.card_erase_le (s := F) (a := x)
    rw [e, Finset.card_map, u' F hF] at this
    exact this
  have card : Fintype.card {v : Fin n // v ≠ x} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  have nk : k' + t ≤ n := by omega
  have H1 : Hay t k' (n - 1) := by
    have := hay_de (compl_uniforme G k') (compl_P7 pG k')
    rw [compl_tau (P7_nonempty pG) k' rk (by rw [tG, card]; omega), tG, card] at this
    exact this
  have : Nat.find exn ≤ n - 1 := Nat.find_min' exn H1
  omega

theorem canonico_reducido (H : Finset (Finset V)) (k : ℕ) (hu : IsUniform H k) (p7 : P7 H)
    (grande : 3 * k + 16 ≤ 4 * tau H) :
    ∃ k' n, ∃ H' : Finset (Finset (Fin n)), k' ≤ k ∧ IsUniform H' k' ∧ P7 H' ∧ tau H' = tau H ∧
      (∀ E ∈ H', tau (H'.erase E) < tau H') ∧ k' + tau H' ≤ n ∧ (∀ x y, ¬ Domina H' x y) := by
  obtain ⟨k', n, H', kk, u', p', t', cr, cota, alt⟩ := canonico H k hu p7
  have ne : H'.Nonempty := by
    rcases H'.eq_empty_or_nonempty with e | h
    · rw [e, tau_vacia] at t'; omega
    · exact h
  have nb : n + 1 ≠ k' + tau H' := fun h => by
    refine fano_static H' ne (P7_nonempty p') id (fun E _ x hx => hx) ?_ p'
    rw [Finset.image_id, Finset.card_univ, Fintype.card_fin]
    omega
  exact ⟨k', n, H', kk, u', p', t', cr, by omega, alt.resolve_right nb⟩

theorem grado_dos {H : Finset (Finset V)} {k : ℕ} (hu : IsUniform H k) (k2 : 2 ≤ k)
    (ne : H.Nonempty) (red : ∀ x y, ¬ Domina H x y) (x : V) :
    2 ≤ (H.filter (fun E => x ∈ E)).card := by
  by_contra h
  have otro : ∀ E ∈ H, ∃ y ∈ E, x ≠ y := fun E hE => by
    obtain ⟨y, hy, yx⟩ := Finset.exists_mem_ne (s := E) (by rw [hu E hE]; omega) x
    exact ⟨y, hy, yx.symm⟩
  rcases (H.filter (fun E => x ∈ E)).eq_empty_or_nonempty with e | ⟨E, hE⟩
  · obtain ⟨E, hE⟩ := ne
    obtain ⟨y, _, xy⟩ := otro E hE
    refine red x y ⟨xy, fun F hF xF => ?_⟩
    have : F ∈ H.filter (fun E => x ∈ E) := Finset.mem_filter.mpr ⟨hF, xF⟩
    simp [e] at this
  · obtain ⟨y, hy, xy⟩ := otro E (Finset.mem_filter.mp hE).1
    refine red x y ⟨xy, fun F hF xF => ?_⟩
    have : F = E := Finset.card_le_one.mp (by omega) F (Finset.mem_filter.mpr ⟨hF, xF⟩) E hE
    rw [this]; exact hy

def Q1_canonica : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),
    IsUniform H k → P7 H → (∀ E ∈ H, tau (H.erase E) < tau H) → (∀ x y, ¬ Domina H x y) →
      (tau H : ℝ) ≤ (3 / 4 + ε) * k

theorem Q1_iff_canonica : Q1 ↔ Q1_canonica := by
  constructor
  · intro q ε hε
    obtain ⟨k0, h⟩ := q ε hε
    exact ⟨k0, fun k hk n H hu p7 _ _ => h k hk (Fin n) H hu p7⟩
  · intro q ε hε
    obtain ⟨k0, h⟩ := q ε hε
    refine ⟨max (2 * k0 + 4) ⌈4 / ε⌉₊, fun k hk V _ _ H hu p7 => ?_⟩
    by_contra big
    push Not at big
    have k1 : 2 * k0 + 4 ≤ k := le_trans (le_max_left _ _) hk
    have k2 : 4 / ε ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
    have k3 : (4 : ℝ) ≤ ε * k := by
      rw [div_le_iff₀ hε] at k2; linarith
    have grande : 3 * k + 16 ≤ 4 * tau H := by
      have : ((3 * k + 16 : ℕ) : ℝ) ≤ ((4 * tau H : ℕ) : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast this
    obtain ⟨k', n, H', kk, u', p', t', cr, _, red⟩ := canonico_reducido H k hu p7 grande
    have tk : tau H' ≤ k' + 1 := tau_le_succ_of_P7 H' k' u' p'
    have k'0 : k0 ≤ k' := by omega
    have := h k' k'0 n H' u' p' cr red
    rw [t'] at this
    have : (3 / 4 + ε) * (k' : ℝ) ≤ (3 / 4 + ε) * k :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast kk) (by linarith)
    linarith

end Erdos644
