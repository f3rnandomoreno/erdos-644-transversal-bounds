import RankSharp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
Self-contained interface to the equality example in the earlier paper,
Section 7 of cores/cores.tex. The previous proof of the absence-set
lemma was formalized by Claude Code agents using Opus 5.5. We adapt
cores-lean/Erdos644/{Defs,IgualdadP7}.lean with focused imports,
order inequalities in place of interval_cases, and connect it to the
six-list extremum. Research directed by Fernando Moreno Ruiz.
-/
namespace RankFamily
open Finset
theorem double_count {ι β : Type*} [DecidableEq ι] (A : β → Finset ι) (P : Finset β)
    (J : Finset ι) :
    ∑ v ∈ P, (A v ∩ J).card = ∑ i ∈ J, (P.filter (fun v => i ∈ A v)).card := by
  calc ∑ v ∈ P, (A v ∩ J).card = ∑ v ∈ P, ∑ i ∈ J, if i ∈ A v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ i ∈ J, ∑ v ∈ P, if i ∈ A v then 1 else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]


section Core

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Fintype β]

/-- **Núcleo combinatorio de la Proposición `equality`.** -/
theorem absence_core (m : ℕ) (hm : 1 ≤ m) (hβ : Fintype.card β = 7 * m + 2)
    (I : Finset ι) (hI : I.card ≤ 7) (A : β → Finset ι) (hAI : ∀ v, A v ⊆ I)
    (hint : ∀ v w, (A v ∩ A w).Nonempty)
    (hdeg : ∀ i ∈ I, (univ.filter (fun v => i ∈ A v)).card = 3 * m + 1) : False := by
  -- S1: conteo por columnas
  have hJ : ∀ J ⊆ I, ∑ v, (A v ∩ J).card = J.card * (3 * m + 1) := by
    intro J hJI
    rw [double_count, sum_congr rfl (fun i hi => hdeg i (hJI hi)), sum_const, nsmul_eq_mul, Nat.cast_id]
  -- S2: |A v| ≥ 3
  have h3 : ∀ v, 3 ≤ (A v).card := by
    intro v
    by_contra hlt
    push Not at hlt
    have hs := hJ (A v) (hAI v)
    have hge : ∑ _u : β, 1 ≤ ∑ u, (A u ∩ A v).card :=
      sum_le_sum (fun u _ => card_pos.mpr (hint u v))
    simp only [sum_const, card_univ, hβ, nsmul_eq_mul, Nat.cast_id, mul_one] at hge
    have sz : (A v).card ≤ 2 := by omega
    have := Nat.mul_le_mul_right (3*m+1) sz
    omega
  -- S3: |I| = 7 y ∑ |A v| = 21m + 7
  have hsum : ∑ v, (A v).card = I.card * (3 * m + 1) := by
    rw [← hJ I subset_rfl]
    exact sum_congr rfl (fun v _ => by rw [inter_eq_left.mpr (hAI v)])
  have hsum3 : ∑ _v : β, 3 ≤ ∑ v, (A v).card := sum_le_sum (fun v _ => h3 v)
  simp only [sum_const, card_univ, hβ, nsmul_eq_mul, Nat.cast_id] at hsum3
  have hI7 : I.card = 7 := by
    by_contra ne
    have := Nat.mul_le_mul_right (3*m+1) (show I.card ≤ 6 by omega)
    omega
  rw [hI7] at hsum
  -- S4: un punto q con |A q| = 4; los demás tienen |A v| = 3
  obtain ⟨q, hq4⟩ : ∃ q, 4 ≤ (A q).card := by
    by_contra h
    push Not at h
    have : ∑ v, (A v).card ≤ ∑ _v : β, 3 := sum_le_sum (fun v _ => by have := h v; omega)
    simp only [sum_const, card_univ, hβ, nsmul_eq_mul, Nat.cast_id] at this
    omega
  have e1 := add_sum_erase univ (fun v => (A v).card) (mem_univ q)
  have hrest1 : ∑ _u ∈ univ.erase q, 3 ≤ ∑ u ∈ univ.erase q, (A u).card :=
    sum_le_sum (fun u _ => h3 u)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hrest1
  rw [card_erase_of_mem (mem_univ q), card_univ, hβ] at hrest1
  have hq : (A q).card = 4 := by omega
  have hT3 : ∀ v, v ≠ q → (A v).card = 3 := by
    intro v hvq
    have hv : v ∈ univ.erase q := mem_erase.mpr ⟨hvq, mem_univ v⟩
    have e2 := add_sum_erase (univ.erase q) (fun v => (A v).card) hv
    have hrest : ∑ _u ∈ (univ.erase q).erase v, 3 ≤ ∑ u ∈ (univ.erase q).erase v, (A u).card :=
      sum_le_sum (fun u _ => h3 u)
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at hrest
    rw [card_erase_of_mem hv, card_erase_of_mem (mem_univ q), card_univ, hβ] at hrest
    have := h3 v
    omega
  -- S5: los puntos «triples»
  set T : Finset β := univ.erase q with hTdef
  have hTcard : T.card = 7 * m + 1 := by
    rw [hTdef, card_erase_of_mem (mem_univ q), card_univ, hβ]; rfl
  have hT3' : ∀ v ∈ T, (A v).card = 3 := fun v hv => hT3 v (mem_erase.mp hv).1
  have hJT : ∀ J ⊆ I, (A q ∩ J).card + ∑ v ∈ T, (A v ∩ J).card = J.card * (3 * m + 1) := by
    intro J hJI
    rw [← hJ J hJI]
    exact add_sum_erase univ (fun v => (A v ∩ J).card) (mem_univ q)
  -- S6: cada triple aparece a lo sumo m veces
  have hmult : ∀ v0, (A v0).card = 3 → (univ.filter (fun v => A v = A v0)).card ≤ m := by
    intro v0 h0
    have hs := hJ (A v0) (hAI v0)
    rw [h0] at hs
    have hpt : ∀ v ∈ (univ : Finset β), 1 + (if A v = A v0 then 2 else 0) ≤ (A v ∩ A v0).card := by
      intro v _
      split_ifs with h
      · rw [h, inter_self, h0]
      · exact card_pos.mpr (hint v v0)
    have hge := sum_le_sum hpt
    rw [sum_add_distrib, sum_ite, sum_const_zero, sum_const, sum_const] at hge
    simp only [card_univ, hβ, nsmul_eq_mul, Nat.cast_id] at hge
    omega
  -- S7: triples distintos y pares buenos
  set Tr : Finset (Finset ι) := T.image A with hTrdef
  set G : Finset (Finset ι) :=
    (I.powersetCard 2).filter (fun p => 1 < (Tr.filter (fun τ => p ⊆ τ)).card) with hGdef
  obtain ⟨r, hr⟩ : ∃ r : Finset ι → ℕ, ∀ p, r p = (T.filter (fun v => p ⊆ A v)).card :=
    ⟨_, fun _ => rfl⟩
  -- S8: hay al menos ocho triples distintos y G no es vacío
  have hTr8 : 8 ≤ Tr.card := by
    have hle := card_le_mul_card_image (f := A) T m (fun τ hτ => by
      obtain ⟨v0, hv0T, rfl⟩ := mem_image.mp hτ
      refine (card_le_card ?_).trans (hmult v0 (hT3' v0 hv0T))
      intro v hv
      simp only [mem_filter] at hv ⊢
      exact ⟨mem_univ v, hv.2⟩)
    rw [hTcard] at hle
    by_contra h
    push Not at h
    have : m * Tr.card ≤ m * 7 := Nat.mul_le_mul_left m (by omega)
    nlinarith
  have hpairs : ∑ p ∈ I.powersetCard 2, (Tr.filter (fun τ => p ⊆ τ)).card = 3 * Tr.card := by
    calc _ = ∑ p ∈ I.powersetCard 2, ∑ τ ∈ Tr, if p ⊆ τ then 1 else 0 := by
          refine sum_congr rfl fun p _ => ?_
          rw [card_filter]
      _ = ∑ τ ∈ Tr, ∑ p ∈ I.powersetCard 2, if p ⊆ τ then 1 else 0 := sum_comm
      _ = ∑ _τ ∈ Tr, 3 := by
          refine sum_congr rfl fun τ hτ => ?_
          rw [← card_filter]
          obtain ⟨v, hvT, rfl⟩ := mem_image.mp hτ
          have : (I.powersetCard 2).filter (fun p => p ⊆ A v) = (A v).powersetCard 2 := by
            ext p
            simp only [mem_filter, mem_powersetCard]
            constructor
            · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨hp, h2⟩
            · rintro ⟨hp, h2⟩; exact ⟨⟨hp.trans (hAI v), h2⟩, hp⟩
          rw [this, card_powersetCard, hT3' v hvT]
          rfl
      _ = 3 * Tr.card := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have hGne : G.Nonempty := by
    by_contra hG0
    rw [not_nonempty_iff_eq_empty] at hG0
    have hle : ∀ p ∈ I.powersetCard 2, (Tr.filter (fun τ => p ⊆ τ)).card ≤ 1 := by
      intro p hp
      by_contra h
      push Not at h
      have : p ∈ G := mem_filter.mpr ⟨hp, h⟩
      rw [hG0] at this
      simp at this
    have hsum' := sum_le_sum hle
    rw [hpairs, sum_const, card_powersetCard, hI7] at hsum'
    have h72 : Nat.choose 7 2 = 21 := by decide
    rw [h72] at hsum'
    simp only [nsmul_eq_mul, Nat.cast_id, mul_one] at hsum'
    omega
  -- S9: conteo de los puntos triples que evitan un par
  have hdisj_count : ∀ p ⊆ I, p.card = 2 →
      (T.filter (fun v => Disjoint (A v) p)).card + 6 * m + 2 =
        7 * m + 1 + (A q ∩ p).card + r p := by
    intro p hpI hp2
    have hs := hJT p hpI
    rw [hp2] at hs
    have hpne : p.Nonempty := card_pos.mp (by omega)
    have hpt : ∀ v ∈ T, (A v ∩ p).card =
        (if Disjoint (A v) p then 0 else 1) + (if p ⊆ A v then 1 else 0) := by
      intro v _
      by_cases hsub : p ⊆ A v
      · have hnd : ¬ Disjoint (A v) p := by
          rw [Finset.not_disjoint_iff]
          obtain ⟨x, hx⟩ := hpne
          exact ⟨x, hsub hx, hx⟩
        rw [ite_eq_right hnd, ite_eq_left hsub, inter_eq_right.mpr hsub, hp2]
      · rw [ite_eq_right hsub]
        by_cases hd : Disjoint (A v) p
        · rw [ite_eq_left hd, disjoint_iff_inter_eq_empty.mp hd, card_empty]
        · rw [ite_eq_right hd]
          have h1 : 1 ≤ (A v ∩ p).card := by
            rw [Finset.not_disjoint_iff] at hd
            obtain ⟨x, hxA, hxp⟩ := hd
            exact card_pos.mpr ⟨x, mem_inter.mpr ⟨hxA, hxp⟩⟩
          have h2 : (A v ∩ p).card ≠ 2 := by
            intro h2
            have : A v ∩ p = p := eq_of_subset_of_card_le inter_subset_right (by omega)
            exact hsub (fun x hx => (mem_inter.mp (this ▸ hx)).1)
          have h3' : (A v ∩ p).card ≤ 2 := (card_le_card inter_subset_right).trans hp2.le
          omega
    rw [sum_congr rfl hpt, sum_add_distrib, sum_ite, sum_ite, sum_const_zero, sum_const_zero,
      sum_const, sum_const, nsmul_eq_mul, Nat.cast_id, nsmul_eq_mul, Nat.cast_id, mul_one, mul_one] at hs
    have hfc := card_filter_add_card_filter_not (s := T) (fun v => Disjoint (A v) p)
    rw [hr p]
    simp only [zero_add, add_zero] at hs
    omega
  -- S10: el paso
  have step : ∀ p ∈ G, ∃ p' ∈ G, Disjoint p p' ∧ m - 1 + (A q ∩ p).card + r p ≤ r p' := by
    intro p hpG
    obtain ⟨hpP, h1⟩ := mem_filter.mp hpG
    obtain ⟨hpI, hp2⟩ := mem_powersetCard.mp hpP
    obtain ⟨τ, hτ, τ', hτ', hne⟩ := one_lt_card.mp h1
    obtain ⟨hτTr, hpτ⟩ := mem_filter.mp hτ
    obtain ⟨hτ'Tr, hpτ'⟩ := mem_filter.mp hτ'
    obtain ⟨v1, hv1T, rfl⟩ := mem_image.mp hτTr
    obtain ⟨v2, hv2T, rfl⟩ := mem_image.mp hτ'Tr
    have c1 : (A v1 \ p).card = 1 := by
      rw [card_sdiff_of_subset hpτ, hT3' v1 hv1T, hp2]
    have c2 : (A v2 \ p).card = 1 := by
      rw [card_sdiff_of_subset hpτ', hT3' v2 hv2T, hp2]
    obtain ⟨a, ha⟩ := card_eq_one.mp c1
    obtain ⟨b, hb⟩ := card_eq_one.mp c2
    have haA : a ∈ A v1 \ p := by rw [ha]; exact mem_singleton_self a
    have hbA : b ∈ A v2 \ p := by rw [hb]; exact mem_singleton_self b
    have hab : a ≠ b := by
      intro hab
      apply hne
      rw [← union_sdiff_of_subset hpτ, ← union_sdiff_of_subset hpτ', ha, hb, hab]
    -- cada triple que evita p contiene a y b
    have hcov : ∀ v, Disjoint (A v) p → ({a, b} : Finset ι) ⊆ A v := by
      intro v hvp x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · obtain ⟨y, hy⟩ := hint v v1
        obtain ⟨hyv, hy1⟩ := mem_inter.mp hy
        have hyp : y ∉ p := fun h => disjoint_left.mp hvp hyv h
        have : y ∈ A v1 \ p := mem_sdiff.mpr ⟨hy1, hyp⟩
        rw [ha, mem_singleton] at this
        rw [← this]; exact hyv
      · obtain ⟨y, hy⟩ := hint v v2
        obtain ⟨hyv, hy2⟩ := mem_inter.mp hy
        have hyp : y ∉ p := fun h => disjoint_left.mp hvp hyv h
        have : y ∈ A v2 \ p := mem_sdiff.mpr ⟨hy2, hyp⟩
        rw [hb, mem_singleton] at this
        rw [← this]; exact hyv
    have hcnt := hdisj_count p hpI hp2
    have hrp' : (T.filter (fun v => Disjoint (A v) p)).card ≤ r {a, b} := by
      rw [hr]
      apply card_le_card
      intro v hv
      obtain ⟨hvT, hvd⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hvT, hcov v hvd⟩
    -- r p ≥ 2
    have hv12 : v1 ≠ v2 := fun h => hne (by rw [h])
    have hrp2 : 2 ≤ r p := by
      rw [hr]
      have : 1 < (T.filter (fun v => p ⊆ A v)).card :=
        one_lt_card.mpr ⟨v1, mem_filter.mpr ⟨hv1T, hpτ⟩, v2, mem_filter.mpr ⟨hv2T, hpτ'⟩, hv12⟩
      omega
    refine ⟨{a, b}, ?_, ?_, by omega⟩
    · -- {a, b} es un par bueno
      have hab2 : ({a, b} : Finset ι).card = 2 := card_pair hab
      have habI : ({a, b} : Finset ι) ⊆ I := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hAI v1 (mem_sdiff.mp haA).1
        · exact hAI v2 (mem_sdiff.mp hbA).1
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨habI, hab2⟩, ?_⟩
      by_contra hle
      push Not at hle
      have hbig : m + 1 ≤ r {a, b} := by omega
      have hne3 : (T.filter (fun v => ({a, b} : Finset ι) ⊆ A v)).Nonempty := by
        rw [← card_pos, ← hr]; omega
      obtain ⟨v3, hv3⟩ := hne3
      obtain ⟨hv3T, hv3s⟩ := mem_filter.mp hv3
      have hsmall : r {a, b} ≤ m := by
        rw [hr]
        refine (card_le_card ?_).trans (hmult v3 (hT3' v3 hv3T))
        intro v hv
        obtain ⟨hvT, hvs⟩ := mem_filter.mp hv
        refine mem_filter.mpr ⟨mem_univ v, ?_⟩
        have hm1 : A v ∈ Tr.filter (fun τ => ({a, b} : Finset ι) ⊆ τ) :=
          mem_filter.mpr ⟨mem_image_of_mem A hvT, hvs⟩
        have hm2 : A v3 ∈ Tr.filter (fun τ => ({a, b} : Finset ι) ⊆ τ) :=
          mem_filter.mpr ⟨mem_image_of_mem A hv3T, hv3s⟩
        exact card_le_one.mp hle _ hm1 _ hm2
      omega
    · rw [disjoint_left]
      intro x hxp hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_sdiff.mp haA).2 hxp
      · exact (mem_sdiff.mp hbA).2 hxp
  -- S11: conclusión
  obtain ⟨p0, hp0G, hp0max⟩ := exists_max_image G r hGne
  obtain ⟨p1, hp1G, hd01, hr1⟩ := step p0 hp0G
  have hr10 := hp0max p1 hp1G
  have hm1 : m = 1 := by omega
  have hh0 : (A q ∩ p0).card = 0 := by omega
  have hp1max : ∀ p ∈ G, r p ≤ r p1 := fun p hp => (hp0max p hp).trans (by omega)
  obtain ⟨p2, hp2G, -, hr2⟩ := step p1 hp1G
  have hr21 := hp1max p2 hp2G
  have hh1 : (A q ∩ p1).card = 0 := by omega
  obtain ⟨hp0I, hp02⟩ := mem_powersetCard.mp (mem_filter.mp hp0G).1
  obtain ⟨hp1I, hp12⟩ := mem_powersetCard.mp (mem_filter.mp hp1G).1
  have hsub : A q ⊆ I \ (p0 ∪ p1) := by
    intro x hx
    refine mem_sdiff.mpr ⟨hAI q hx, ?_⟩
    rw [mem_union]
    rintro (h | h)
    · have : x ∈ A q ∩ p0 := mem_inter.mpr ⟨hx, h⟩
      rw [card_eq_zero.mp hh0] at this; simp at this
    · have : x ∈ A q ∩ p1 := mem_inter.mpr ⟨hx, h⟩
      rw [card_eq_zero.mp hh1] at this; simp at this
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (union_subset hp0I hp1I), card_union_of_disjoint hd01, hI7, hp02,
    hp12, hq] at hc
  omega

end Core


theorem covers (m : ℕ) (hm : 1 ≤ m) :
    Cobertura.P7 (RankSharp.complete (univ : Finset (Fin (7*m+2))) m) := by
  apply RankSharp.of_complete_P7 (m:=m) (by simp)
  intro S hS hS7
  by_contra hno
  refine absence_core (β := Fin (7 * m + 2)) m hm (by simp) S hS7
    (fun v => S.filter (fun E => v ∉ E)) (fun v => filter_subset _ _) ?_ ?_
  · intro v w
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    refine hno ⟨{v, w}, ((card_insert_le _ _).trans (by simp)), ?_⟩
    intro E hE
    by_contra hvw
    push Not at hvw
    have : E ∈ (S.filter fun E => v ∉ E) ∩ (S.filter fun E => w ∉ E) := by
      simp only [mem_inter, mem_filter]
      exact ⟨⟨hE, hvw v (by simp)⟩, ⟨hE, hvw w (by simp)⟩⟩
    rw [h] at this
    simp at this
  · intro E hE
    have hEc : E.card = 4 * m + 1 := (mem_powersetCard.mp (hS hE)).2
    have : (univ.filter fun v => E ∈ S.filter (fun E => v ∉ E)) = Eᶜ := by
      ext v
      simp [hE]
    rw [this, card_compl, Fintype.card_fin, hEc]
    omega


theorem both (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : Set (Finset (Fin (7*m+2))), Cobertura.P7 H ∧
     (∀ F ∈ H, F.card = 4*m+1) ∧ Cobertura.Resiste H (3*m+1+1) ∧
      ¬Cobertura.Resiste H (3*m+2+1) ∧
       ∃ R, Seis.Minima H R ∧ (Seis.quad R).card=3*m ∧
        7*(3*m+1)+(Seis.quad R).card=6*(4*m+1)+1 ∧
        66*(3*m+1)+10*(Seis.quad R).card=57*(4*m+1)+9 := by
  have n : (univ : Finset (Fin (7*m+2))).card=7*m+2 := by simp
  obtain ⟨R,mn⟩ := RankSharp.minimum_exists n
  obtain ⟨q,f⟩ := RankSharp.minimum_value n mn
  refine ⟨_, covers m hm, fun _ h => h.2, RankSharp.resistance n, RankSharp.blocking n, R,mn,q,f,?_⟩
  omega

#print axioms absence_core
#print axioms covers
#print axioms both
end RankFamily
