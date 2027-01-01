import ContactDouble

/-!
A maximum taken across the z-subsets of all rows.
Weights and the row of departure are fixed before the split.
Research directed by Fernando Moreno Ruiz.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U P Q I J : Finset α} {k T z : ℕ}
variable {ω : α → ℚ} {μ δ : ℚ}

def maximum (H : Set (Finset α)) (ω : α → ℚ) (Z : Finset α) :=
  ∀ B ∈ H, ∀ I : Finset α, I ⊆ B → I.card = Z.card → (∑ x ∈ I, ω x) ≤ ∑ x ∈ Z, ω x

omit [DecidableEq α] in
theorem chooseRow (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (zk : z ≤ k) :
    ∃ A ∈ H, ∃ Z ⊆ A, Z.card = z ∧ maximum H ω Z := by
  classical
  obtain ⟨B,hb,_⟩ := hr ∅ (by simp)
  obtain ⟨I,ib,ci⟩ := exists_subset_card_eq (s:=B) (n:=z) (by rw [un _ hb];exact zk)
  let L := (V.powersetCard z).filter (fun J => ∃ A ∈ H, J ⊆ A)
  have ex : I ∈ L := mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨ib.trans (h.inside _ hb),ci⟩,B,hb,ib⟩
  obtain ⟨Z,hz,high⟩ := exists_max_image L (fun J => ∑ x ∈ J, ω x) ⟨I,ex⟩
  obtain ⟨size,A,ha,za⟩ := mem_filter.mp hz
  have cz := (mem_powersetCard.mp size).2
  refine ⟨A,ha,Z,za,cz,?_⟩
  intro F hf J jf cj
  exact high J (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨jf.trans (h.inside _ hf),cj.trans cz⟩,F,hf,jf⟩)

theorem average {n : ℕ} (size : n ≤ B.card) (ω : α → ℚ) :
    ∃ I ⊆ B, I.card = n ∧
      (n : ℚ) * (∑ x ∈ B, ω x) ≤ (B.card : ℚ) * (∑ x ∈ I, ω x) := by
  obtain ⟨I,sub,sz,order⟩ := heaviest ω size
  have h := heaviest_remainder sub order
  rw [← sum_sdiff (f:=ω) sub,sz] at h
  refine ⟨I,sub,sz,?_⟩
  rw [← sum_sdiff (f:=ω) sub]
  linarith only [h]

theorem areaCap (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k) (zv : Z ⊆ V) (zt : Z.card ≤ T) :
    (T : ℚ)-Z.card-k*δ ≤ k*(1-(∑ x ∈ Z, ω x)) := by
  obtain ⟨F,hf,miss⟩ := hr Z (by omega)
  obtain ⟨I,fi,ci,av⟩ := average (B:=F) (n:=T-Z.card) (by rw [un _ hf];omega) ω
  rw [un _ hf,Nat.cast_sub zt] at av
  have a : (T : ℚ)-Z.card ≤ k*(∑ x ∈ I, ω x) := by
    have ns : 0 ≤ (T : ℚ)-Z.card := sub_nonneg.mpr (Nat.cast_le.mpr zt)
    linarith only [av,mul_le_mul_of_nonneg_left (h.covers F hf) ns]
  obtain ⟨G,hg,away⟩ := hr (Z ∪ I) ((card_union_le ..).trans_lt (by omega))
  have sub : Z ∪ I ∪ G ⊆ V := union_subset
    (union_subset zv (fi.trans (h.inside _ hf))) (h.inside _ hg)
  have m := sum_le_sum_of_subset_of_nonneg (f:=ω) sub (fun x hx _ => h.nonneg _ hx)
  rw [sum_union away.symm,sum_union (miss.symm.mono_right fi)] at m
  have cut : (∑ x ∈ Z, ω x) + (∑ x ∈ I, ω x) ≤ 1 + δ :=
    by linarith only [m,h.total,h.covers _ hg]
  linarith only [a,mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg (α:=ℚ) k)]

theorem extend (h : Cover H V ω δ) (un : ∀ F ∈ H, F.card=k)
    (best : maximum H ω Z) (zk : Z.card ≤ k) (hb : B ∈ H) (ub : U ⊆ B) (small : U.card ≤ Z.card) :
    ((Z.card : ℚ)-U.card) * (1-(∑ x ∈ Z, ω x)) ≤
      ((k : ℚ)-Z.card) * ((∑ x ∈ Z, ω x)-(∑ x ∈ U, ω x)) := by
  have kb := un _ hb
  obtain ⟨J,sub,sz,av⟩ := average (B:=B \ U) (n:=Z.card-U.card)
    (by rw [card_sdiff_of_subset ub];omega) ω
  have dj := sdiff_disjoint.symm.mono_right sub
  have bj := best B hb (U ∪ J) (union_subset ub (sub.trans sdiff_subset))
    (by rw [card_union_of_disjoint dj];omega)
  rw [sum_union dj] at bj
  rw [card_sdiff_of_subset ub, kb,Nat.cast_sub small,Nat.cast_sub (small.trans zk)] at av
  have loss : 1 - (∑ x ∈ U, ω x) ≤ (∑ x ∈ B \ U, ω x) := by
    linarith only [h.covers _ hb,sum_sdiff (f:=ω) ub]
  have nn := sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr small)
  have mm := sub_nonneg.mpr (Nat.cast_le (α:=ℚ) |>.mpr (small.trans zk))
  linarith only [av,mul_le_mul_of_nonneg_left loss nn,mul_le_mul_of_nonneg_left bj mm]

theorem count (h : Cover H V ω δ) (hr : Resiste H (T+1))
    (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k) (zv : Z ⊆ V) (zt : Z.card ≤ T)
    (best : maximum H ω Z) (hb : B ∈ H) (ub : U ⊆ B)
    (price : (∑ x ∈ Z, ω x) ≤ (∑ x ∈ U, ω x) + 3*δ) (small : U.card ≤ Z.card) :
    ((Z.card : ℚ)-U.card) * ((T : ℚ)-Z.card-k*δ) ≤ 3*(k : ℚ)*((k : ℚ)-Z.card)*δ := by
  have cap := areaCap h hr un tk zv zt
  have upper := extend h un best (zt.trans tk) hb ub small
  have nz : 0 ≤ (Z.card : ℚ)-U.card := sub_nonneg.mpr (Nat.cast_le.mpr small)
  have nk : 0 ≤ (k : ℚ)-Z.card := sub_nonneg.mpr (Nat.cast_le.mpr (zt.trans tk))
  have p := mul_le_mul_of_nonneg_left cap nz
  have q := mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℚ) k)
  have t := mul_le_mul_of_nonneg_left price (mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) nk)
  linarith only [p,q,t]

#print axioms chooseRow
#print axioms areaCap
#print axioms extend
#print axioms count
end ContactWeights
