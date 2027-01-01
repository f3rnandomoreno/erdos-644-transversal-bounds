import PositiveLive
import ThresholdSix

/-!
Weight on the points omitted from one or more positions. A single
heaviest set is fixed before any six-list is chosen. All charged
quadruples are required to lie on the positive support.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U : Finset α} {k T z : ℕ} {R : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

structure Cover (H : Set (Finset α)) (V : Finset α) (ω : α → ℚ) (δ : ℚ) : Prop where
  inside : ∀ F ∈ H, F ⊆ V
  nonneg : ∀ x ∈ V, 0 ≤ ω x
  covers : ∀ F ∈ H, 1 ≤ ∑ x ∈ F, ω x
  total : ∑ x ∈ V, ω x ≤ 2+δ

structure Top (k : ℕ) (V Z : Finset α) (ω : α → ℚ) (μ : ℚ) : Prop where
  sub : Z ⊆ V
  big : 1 ≤ k*μ
  pos : 0 < μ
  low : ∀ x ∈ V \ Z, ω x ≤ μ
  high : ∀ x ∈ Z, μ ≤ ω x

theorem select (h : Cover H V ω δ) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (sz : z ≤ T) (tk : T ≤ k) :
    ∃ Z : Finset α, Z.card = z ∧ ∃ μ : ℚ, Top k V Z ω μ := by
  obtain ⟨A,ha,_⟩ := hr ∅ (by simp)
  have sup := card_le_card (h.inside A ha)
  rw [un _ ha] at sup
  obtain ⟨Z,zv,cz,order⟩ := heaviest (A:=V) (B:=z) ω (by omega)
  obtain ⟨F,hf,miss⟩ := hr Z (by omega)
  have fv : F ⊆ V \ Z := fun x hx => mem_sdiff.mpr ⟨h.inside F hf hx,disjoint_left.mp miss hx⟩
  have ne : (V \ Z).Nonempty := (card_pos.mp (by rw [un _ hf];omega : 0 < F.card)).mono fv
  obtain ⟨x,hx,maxw⟩ := exists_max_image (V \ Z) ω ne
  have b := mass_le (A:=F) (ω:=ω) (μ:=ω x) (fun y hy => maxw y (fv hy))
  rw [un _ hf] at b
  have big := (h.covers F hf).trans b
  have pos : 0 < ω x := by
    by_contra! no
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℚ) k) no
    linarith only [this,big]
  exact ⟨Z,cz,ω x,zv,big,pos,maxw,order x hx⟩

def positive (ω : α → ℚ) (U : Finset α) := U.filter fun x => 0 < ω x

private theorem score (h : Cover H V ω δ) (ok : Corta H R) :
    6 ≤ ∑ x ∈ V, ((occ R x).card : ℚ) * ω x := by
  have inc (i : Idx) : V.filter (fun x => x ∈ R i) = R i := by
    ext x
    exact mem_filter.trans ⟨And.right, fun a => ⟨h.inside _ (ok.1 i) a, a⟩⟩
  have eq : ∑ x ∈ V, ((occ R x).card : ℚ) * ω x =
      ∑ i : Idx, ∑ x ∈ R i, ω x := by
    simp_rw [occ, card_filter, Nat.cast_sum, sum_mul]
    rw [sum_comm]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul,
      ← sum_filter, inc]
  have low := sum_le_sum (s := (univ : Finset Idx)) (fun i _ => h.covers _ (ok.1 i))
  rw [sum_const, nsmul_eq_mul, seis] at low
  rw [eq]
  simpa only [Nat.cast_ofNat, mul_one] using low

theorem weighted (h : Cover H V ω δ) (ok : Corta H R) (top : Top k V Z ω μ)
    (p : α → ℕ) (cost : ∀ x ∈ Z, (occ R x).card + p x ≤ 3) :
    μ * (∑ x ∈ Z, (p x : ℚ)) ≤ μ * (positive ω (quad R)).card + 3*δ := by
  let Q := positive ω (quad R)
  have qv : Q ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact h.inside _ (ok.1 i) xi
  have one (x : α) (hx : x ∈ V) :
      ((occ R x).card : ℚ) * ω x + (if x ∈ Z then μ * p x else 0) ≤
      3 * ω x + if x ∈ Q then μ else 0 := by
    have nn := h.nonneg x hx
    by_cases xz : x ∈ Z
    · have b : ((occ R x).card : ℚ) + p x ≤ 3 := by exact_mod_cast cost x xz
      have ne : x ∉ Q := fun u => by
        have r := es_quad.mp (mem_filter.mp u).1
        have := cost x xz
        omega
      rw [ite_eq_left xz,ite_eq_right ne]
      linarith only [mul_le_mul_of_nonneg_right b nn,
        mul_le_mul_of_nonneg_right (top.high x xz) (Nat.cast_nonneg (p x) : (0:ℚ) ≤ _)]
    rw [ite_eq_right xz]
    by_cases xq : x ∈ Q
    · rw [ite_eq_left xq,es_quad.mp (mem_filter.mp xq).1]
      push_cast
      linarith only [top.low x (mem_sdiff.mpr ⟨hx,xz⟩)]
    rw [ite_eq_right xq]
    by_cases pos : 0 < ω x
    · have no : (occ R x).card ≠ 4 := fun e => xq (mem_filter.mpr ⟨es_quad.mpr e,pos⟩)
      have cap : ((occ R x).card : ℚ) ≤ 3 := by
        exact_mod_cast (show (occ R x).card ≤ 3 by have := ok.2 x; omega)
      exact add_le_add (mul_le_mul_of_nonneg_right cap nn) le_rfl
    simp [le_antisymm (le_of_not_gt pos) nn]
  have bound := sum_le_sum one
  have zr : V.filter (fun x => x ∈ Z) = Z := by
    ext x
    exact mem_filter.trans ⟨And.right, fun m => ⟨top.sub m,m⟩⟩
  have qr : V.filter (fun x => x ∈ Q) = Q := by
    ext x
    exact mem_filter.trans ⟨And.right, fun m => ⟨qv m,m⟩⟩
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, zr, qr,
    ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at bound
  change μ * _ ≤ μ * Q.card + _
  linarith only [bound,h.total,score h ok]

theorem payment (h : Cover H V ω δ) (nn : 0 ≤ δ) (ok : Corta H R) (top : Top k V Z ω μ)
    (p : α → ℕ) (cost : ∀ x ∈ Z, (occ R x).card + p x ≤ 3) :
    (∑ x ∈ Z, (p x : ℚ)) ≤ (positive ω (quad R)).card + 3*k*δ := by
  have w := weighted h ok top p cost
  let X : ℚ := ∑ x ∈ Z, (p x : ℚ)
  let Y : ℚ := (positive ω (quad R)).card
  change μ * X ≤ μ * Y + 3*δ at w
  change X ≤ Y + 3*k*δ
  rcases le_total X Y with a|a
  · have := mul_nonneg (Nat.cast_nonneg (α:=ℚ) k) nn
    linarith only [this,a]
  have p := mul_le_mul_of_nonneg_right top.big (sub_nonneg.mpr a)
  linarith only [p,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℚ) k)]

/-- A set of points of degree at most two may be chosen with no
heaviness assumption. -/
theorem deficit (h : Cover H V ω δ) (ok : Corta H R)
    (zv : Z ⊆ V) (cost : ∀ x ∈ Z, (occ R x).card ≤ 2) :
    (∑ x ∈ Z, ω x) ≤ (∑ x ∈ positive ω (quad R), ω x) + 3*δ := by
  let Q := positive ω (quad R)
  have qv : Q ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hx).1).1
    exact h.inside _ (ok.1 i) xi
  have one (x : α) (hx : x ∈ V) :
      ((occ R x).card : ℚ) * ω x + (if x ∈ Z then ω x else 0) ≤
      3 * ω x + if x ∈ Q then ω x else 0 := by
    have nn := h.nonneg x hx
    by_cases xz : x ∈ Z
    · have b : ((occ R x).card : ℚ) ≤ 2 := by exact_mod_cast cost x xz
      have ne : x ∉ Q := fun u => by
        have r := es_quad.mp (mem_filter.mp u).1
        have := cost x xz
        omega
      rw [ite_eq_left xz,ite_eq_right ne]
      linarith only [mul_le_mul_of_nonneg_right b nn]
    rw [ite_eq_right xz]
    by_cases xq : x ∈ Q
    · rw [ite_eq_left xq,es_quad.mp (mem_filter.mp xq).1]
      push_cast
      linarith
    rw [ite_eq_right xq]
    by_cases pos : 0 < ω x
    · have no : (occ R x).card ≠ 4 := fun e => xq (mem_filter.mpr ⟨es_quad.mpr e,pos⟩)
      have cap : ((occ R x).card : ℚ) ≤ 3 := by
        exact_mod_cast (show (occ R x).card ≤ 3 by have := ok.2 x; omega)
      exact add_le_add (mul_le_mul_of_nonneg_right cap nn) le_rfl
    simp [le_antisymm (le_of_not_gt pos) nn]
  have bound := sum_le_sum one
  have zr : V.filter (fun x => x ∈ Z) = Z := by
    ext x
    exact mem_filter.trans ⟨And.right, fun m => ⟨zv m,m⟩⟩
  have qr : V.filter (fun x => x ∈ Q) = Q := by
    ext x
    exact mem_filter.trans ⟨And.right, fun m => ⟨qv m,m⟩⟩
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, zr, qr, ← mul_sum] at bound
  change _ ≤ (∑ x ∈ Q, ω x) + _
  linarith only [bound,h.total,score h ok]

#print axioms deficit
#print axioms select
#print axioms weighted
#print axioms payment
end ContactWeights
