import Mathlib.Tactic

/-!
Rounding with block deletions. AI-assisted independent check.
Two analytic/geometric inputs are explicit arguments of the final result.
-/
noncomputable section
namespace ScoresReview

open Finset
variable {n q : ℕ}

abbrev Weights (q : ℕ) := {w : Fin q → ℝ // (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1}

def SimplexFixedPoint (q : ℕ) : Prop :=
  ∀ f : Weights q → Weights q, Continuous f → ∃ w, f w = w

def price (w : Weights q) (x : Fin q → ℝ) : ℝ := ∑ a, w.val a * x a

theorem clearDeficits (fixed : SimplexFixedPoint q) (z : Fin q → ℝ)
    (y : Weights q → Fin q → ℝ) (hy : Continuous y)
    (h : ∀ w, price w z ≤ price w (y w)) :
    ∃ w, ∀ a, z a ≤ y w a := by
  by_contra! hbad
  let d : Weights q → Fin q → ℝ := fun w a => max (z a - y w a) 0
  let m := fun w => ∑ a, d w a
  have dm (w : Weights q) (a : Fin q) : 0 ≤ d w a := le_max_right _ _
  have md (w : Weights q) : 0 < m w := by
    obtain ⟨a, ha⟩ := hbad w
    exact sum_pos' (fun b _ => dm w b)
      ⟨a, mem_univ _, lt_of_lt_of_le (sub_pos.mpr ha) (le_max_left _ _)⟩
  let g : Weights q → Fin q → ℝ := fun w a => d w a / m w
  have hg (w : Weights q) : (∀ a, 0 ≤ g w a) ∧ ∑ a, g w a = 1 := by
    refine ⟨fun a => div_nonneg (dm w a) (md w).le, ?_⟩
    simp only [g, ← Finset.sum_div]
    exact div_self (md w).ne'
  have cg : Continuous g := by
    apply continuous_pi
    intro a
    have cd (b : Fin q) : Continuous (fun w => d w b) := by
      unfold d
      fun_prop
    exact (cd a).div (continuous_finsetSum _ (fun b _ => cd b)) (fun w => (md w).ne')
  obtain ⟨w, hw⟩ := fixed (fun w => ⟨g w, hg w⟩) (cg.subtype_mk hg)
  have he (a : Fin q) : d w a / m w = w.val a :=
    congrArg (fun t : Weights q => t.val a) hw
  have small (a : Fin q) (ha : 0 < w.val a) : y w a < z a := by
    by_contra! bad
    have hz : d w a = 0 := max_eq_right (sub_nonpos.mpr bad)
    rw [← he, hz, zero_div] at ha
    exact lt_irrefl _ ha
  apply (not_lt_of_ge (h w))
  unfold price
  apply sum_lt_sum
  · intro a _
    rcases (w.property.1 a).eq_or_lt with ha | ha
    · simp [← ha]
    · exact (mul_lt_mul_of_pos_left (small a ha) ha).le
  · obtain ⟨a, ha⟩ := hbad w
    have wp : 0 < w.val a := by
      rw [← he]
      exact div_pos (lt_of_lt_of_le (sub_pos.mpr ha) (le_max_left _ _)) (md w)
    exact ⟨a, mem_univ _, mul_lt_mul_of_pos_left ha wp⟩

variable {X : Fin n → Type} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (v : ∀ i, X i → Fin q → ℝ)

/-- Scalar condition (2), written using a tuple witnessing each scalar bound. -/
def Deletions (z : Fin q → ℝ) : Prop :=
  ∀ (w : Weights q) (J : Finset (Fin n)), J.card < q →
    ∃ t : ∀ i, X i, price w z ≤ ∑ i ∈ Jᶜ, price w (v i (t i))

/-- The assertion to prove for a fixed family of finite menus. -/
def Rounding : Prop :=
  (∀ i x a, 0 ≤ v i x a) → ∀ z, Deletions v z →
    ∃ t : ∀ i, X i, ∀ a, z a ≤ ∑ i, v i (t i) a

/-- Uniform separation outside fewer than q blocks after small perturbations. -/
def Separation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (c : ∀ i, X i → ℝ) (η : ℝ), 0 < η ∧
    (∀ i x, |c i x| ≤ ε/2) ∧
    ∀ w : Weights q, ∃ J : Finset (Fin n), J.card < q ∧
      ∀ i ∉ J, ∃ x : X i, ∀ u : X i, u ≠ x →
        price w (v i u) + c i u + η ≤ price w (v i x) + c i x

/-- A continuous sum of products instead of a discontinuous choice of a maximizer. -/
theorem smoothing (sep : Separation v) (hv : ∀ i x a, 0 ≤ v i x a)
    (ε : ℝ) (he : 0 < ε) :
    ∃ y : Weights q → Fin n → Fin q → ℝ, Continuous y ∧
      ∀ w, ∃ (J : Finset (Fin n)) (t : ∀ i, X i), J.card < q ∧
        (∀ i a, 0 ≤ y w i a ∧ y w i a ≤ v i (t i) a) ∧
        (∀ i ∉ J, ∀ u, price w (v i u) ≤ price w (y w i) + ε) := by
  classical
  obtain ⟨c, η, hη, hc, hgap⟩ := sep ε he
  let s := fun (w : Weights q) i x => price w (v i x) + c i x
  let f := fun (w : Weights q) i (x u : X i) =>
    min 1 (max 0 ((s w i x - s w i u) / η))
  let r := fun (w : Weights q) i (x : X i) => ∏ u ∈ univ.erase x, f w i x u
  let y := fun (w : Weights q) i (a : Fin q) => ∑ x, r w i x * v i x a
  refine ⟨y, ?_, ?_⟩
  · have cs (i : Fin n) (x : X i) : Continuous (fun w => s w i x) := by
      unfold s price
      refine (continuous_finsetSum (f := fun a (w : Weights q) => w.val a * v i x a)
        univ ?_).add continuous_const
      intro a _
      exact ((continuous_apply a).comp continuous_subtype_val).mul continuous_const
    apply continuous_pi
    intro i
    apply continuous_pi
    intro a
    apply continuous_finsetSum
    intro x _
    apply Continuous.mul _ continuous_const
    apply continuous_finsetProd
    intro u _
    unfold f
    exact continuous_const.min (continuous_const.max (((cs i x).sub (cs i u)).div_const η))
  intro w
  obtain ⟨J, hJ, hwin⟩ := hgap w
  have mx (i : Fin n) : ∃ t, ∀ u, s w i u ≤ s w i t := by
    obtain ⟨t, _, ht⟩ := exists_max_image univ (s w i) univ_nonempty
    exact ⟨t, fun u => ht u (mem_univ _)⟩
  choose t ht using mx
  have yr (i : Fin n) (a : Fin q) : y w i a = r w i (t i) * v i (t i) a := by
    apply sum_eq_single (t i)
    · intro u _ hne
      have hzero : f w i u (t i) = 0 := by
        unfold f
        rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht i u)) hη.le),
          min_eq_right zero_le_one]
      have ru : r w i u = 0 := prod_eq_zero (mem_erase.mpr ⟨hne.symm, mem_univ _⟩) hzero
      rw [ru, zero_mul]
    · simp
  refine ⟨J, t, hJ, ?_, ?_⟩
  · intro i a
    rw [yr]
    have f0 (u : X i) : 0 ≤ f w i (t i) u :=
      le_min zero_le_one (le_max_left _ _)
    have r0 : 0 ≤ r w i (t i) := prod_nonneg fun u _ => f0 u
    have r1 : r w i (t i) ≤ 1 :=
      prod_le_one₀ (fun u _ => f0 u) (fun u _ => min_le_left _ _)
    exact ⟨mul_nonneg r0 (hv _ _ _), mul_le_of_le_one_left (hv _ _ _) r1⟩
  · intro i hi u
    obtain ⟨x, hx⟩ := hwin i hi
    have eq : t i = x := by
      by_contra hn
      have hlt : s w i (t i) < s w i x :=
        lt_of_lt_of_le (lt_add_of_pos_right _ hη) (hx (t i) hn)
      exact hlt.not_ge (ht i x)
    subst x
    have ro : r w i (t i) = 1 := by
      apply prod_eq_one
      intro b hb
      apply min_eq_left
      apply le_max_of_le_right
      apply (le_div_iff₀ hη).mpr
      have hdiff : s w i b + η ≤ s w i (t i) := hx b (mem_erase.mp hb).1
      linarith
    have yeq : y w i = v i (t i) := by
      funext a
      rw [yr, ro, one_mul]
    rw [yeq]
    have hu : price w (v i u) + c i u ≤ price w (v i (t i)) + c i (t i) := ht i u
    linarith [(abs_le.mp (hc i u)).1, (abs_le.mp (hc i (t i))).2]

theorem approximate (fixed : SimplexFixedPoint q) (sep : Separation v)
    (hv : ∀ i x a, 0 ≤ v i x a) (z : Fin q → ℝ) (hd : Deletions v z)
    (ε : ℝ) (he : 0 < ε) :
    ∃ t : ∀ i, X i, ∀ a, z a - n * ε ≤ ∑ i, v i (t i) a := by
  obtain ⟨y, cy, good⟩ := smoothing v sep hv ε he
  let Y := fun (w : Weights q) (a : Fin q) => ∑ i, y w i a
  have cY : Continuous Y := by
    apply continuous_pi
    intro a
    apply continuous_finsetSum
    intro i _
    exact (continuous_apply a).comp ((continuous_apply i).comp cy)
  have scalar (w : Weights q) : price w (fun a => z a - n * ε) ≤ price w (Y w) := by
    obtain ⟨J, _, hJ, hy, near⟩ := good w
    obtain ⟨u, hu⟩ := hd w J hJ
    have nonneg (i : Fin n) : 0 ≤ price w (y w i) :=
      sum_nonneg fun a _ => mul_nonneg (w.property.1 a) (hy i a).1
    have bound : price w z ≤ ∑ i, (price w (y w i) + ε) := by
      exact hu.trans ((sum_le_sum (fun i hi => near i (mem_compl.mp hi) (u i))).trans
        (sum_le_univ_sum_of_nonneg fun i => add_nonneg (nonneg i) he.le))
    have rhs : price w (Y w) = ∑ i, price w (y w i) := by
      simp only [price, Y, Finset.mul_sum]
      rw [sum_comm]
    have lhs : price w (fun a => z a - n * ε) = price w z - n * ε := by
      simp only [price, mul_sub, sum_sub_distrib, ← sum_mul, w.property.2, one_mul]
    rw [rhs, lhs]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
    exact sub_le_iff_le_add.mpr bound
  obtain ⟨w, hw⟩ := clearDeficits fixed _ Y cY scalar
  obtain ⟨_, t, _, hy, _⟩ := good w
  exact ⟨t, fun a => (hw a).trans (sum_le_sum fun i _ => (hy i a).2)⟩

/-- Finite elimination of the error, with the two analytic inputs kept explicit. -/
theorem rounding (fixed : SimplexFixedPoint q) (sep : Separation v) : Rounding v := by
  classical
  intro hv z hd
  by_contra! hbad
  choose a ha using hbad
  let gap := fun t : ∀ i, X i => z (a t) - ∑ i, v i (t i) (a t)
  obtain ⟨t, _, ht⟩ := exists_min_image univ gap univ_nonempty
  have hpos : 0 < gap t := sub_pos.mpr (ha t)
  let ε := gap t / (n + 1 : ℝ)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨u, hu⟩ := approximate v fixed sep hv z hd ε he
  have hl : gap t ≤ gap u := ht u (mem_univ _)
  have heq : ε * (n + 1 : ℝ) = gap t := div_mul_cancel₀ _ (by positivity)
  have hu' : gap u ≤ n * ε := by
    unfold gap
    linarith [hu (a u)]
  linarith

#print axioms clearDeficits
#print axioms smoothing
#print axioms approximate
#print axioms rounding

end ScoresReview
