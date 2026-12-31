import TrimRetention
import TrimWidth

/-!
One restricted example with exact transversal number and all tests on
two original positions. Numerical inversion and the prescribed width
apply simultaneously at every indicated budget.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura
variable {α : Type*} [DecidableEq α] {m T₀ T : ℕ} (M : Data α m)
variable {R : Lista α} {Z : Finset α}

theorem trim_live (good : M.Good Z T₀) (rows : ∀ i, R i ∈ M.trim Z) (few : load R<4*m) :
    pago R=∅ ∧ vivos (M.trim Z) R=M.W := by
  classical
  have original := M.below (R:=R) (fun i => (rows i).1) few
  obtain ⟨pn,live⟩ := original.live
  refine ⟨pn,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨xb,grade,pair,F,f,dis,xf⟩ := mem_filter.mp h
    rw [← live]
    exact mem_filter.mpr ⟨xb,grade,pair,F,f.1,dis,xf⟩
  intro h
  obtain ⟨xb,grade,pair,_⟩ := mem_filter.mp (show x ∈ vivos M.family R by rwa [live])
  refine mem_filter.mpr ⟨xb,grade,pair,?_⟩
  rcases mem_union.mp h with a|b
  · exact ⟨M.A,good.left,by simp [pn],a⟩
  · exact ⟨M.B,good.right,by simp [pn],b⟩

theorem trim_outside (good : M.Good Z T₀) (rows : ∀ i, R i ∈ M.trim Z) (few : load R<4*m)
    (V : Lista α) (v : ∀ i, V i ∈ M.trim Z) :
    (∑ x ∈ base V \ vivos (M.trim Z) R, wt V x)=0 := by
  have original := M.below (R:=R) (fun i => (rows i).1) few
  rw [(M.trim_live good rows few).2,← original.live.2]
  exact original.outside V (fun i => (v i).1)

theorem trim_one (good : M.Good Z T₀) (rows : ∀ i, R i ∈ M.trim Z) (few : load R<4*m)
    (i : Idx) : M.Witness Z (R i) := by
  rcases (M.classify_sharp (R:=R) (fun j => (rows j).1) few).1 i with a|b
  · rw [a]
    exact good.oneL
  · rw [b]
    exact good.oneR

structure Restricted (Z : Finset α) (T₀ : ℕ) : Prop where
  good : M.Good Z T₀
  cover : Z.card=T₀+1 ∧ ∀ F ∈ M.trim Z, (F ∩ Z).Nonempty
  rank : ∀ F ∈ M.trim Z, F.card=10*m
  six : P6 (M.trim Z)
  two : ∀ R : Lista α, (∀ i, R i ∈ M.trim Z) → 2*load R≤9*m →
    ∀ i j : Idx, ∀ L : Finset (Finset α), (L : Set (Finset α)) ⊆ M.trim Z →
      L.card ≤ 5 → Covered (insert (R i) (insert (R j) L))
  old : ∀ R : Lista α, (∀ i, R i ∈ M.trim Z) → load R<4*m →
    ((∀ i, R i=M.A ∨ R i=M.B) ∧ (copies R M.A).card=3 ∧ (copies R M.B).card=3) ∧
    load R=0 ∧ (pago R=∅ ∧ vivos (M.trim Z) R=M.W) ∧
    (∀ V : Lista α, (∀ i, V i ∈ M.trim Z) →
      (∑ x ∈ base V \ vivos (M.trim Z) R, wt V x)=0) ∧
    ∀ i : Idx, M.Witness Z (R i)
  boundary : ∃ R : Lista α, (∀ i, R i ∈ M.trim Z) ∧ load R=4*m ∧
    ∃ i, R i ≠ M.A ∧ R i ≠ M.B
  inversion : ∀ K : Finset (Finset α), (K : Set (Finset α)) ⊆ M.trim Z →
    K.card≤4 → (∀ x, ∃ R ∈ K, x ∉ R) →
    ∀ V : Finset α, IsCut K V → ∀ F ∈ M.trim Z, Disjoint F V →
      let I := trace K F
      let N := neighbors K I V
      16*m < I.card+N.card+min I.card N.card
  width : ∀ T, 5*m ≤ T → T ≤ T₀ → M.TrimWide Z T

theorem restricted (good : M.Good Z T₀) (room : 3*T₀<23*m) : M.Restricted Z T₀ := by
  refine ⟨good,⟨good.size,fun _ f => f.2⟩,fun _ f => M.uniform f.1,?_,?_,?_,
    M.trim_boundary good,?_,?_⟩
  · exact fun _ rows size => M.six _ (fun _ q => (rows q).1) size
  · exact fun _ rows low i j _ l size => M.trim_retention rows low i j l size
  · intro R rows low
    have old := M.below (R:=R) (fun i => (rows i).1) low
    exact ⟨old.shape,old.zero,M.trim_live good rows low,M.trim_outside good rows low,
      M.trim_one good rows low⟩
  · intro K rows size empty V cut F f dis
    exact M.inverse_cut (K:=K) (fun _ q => (rows q).1) size empty cut f.1 dis
  · intro T budget high
    exact M.trim_wide_lower good.core good.size (by omega) high budget (by omega)

theorem restricted_exists (margin : 3*(10*m)+2 ≤ 4*T₀) (room : 3*T₀<23*m) :
    ∃ Z, M.Restricted Z T₀ := by
  obtain ⟨Z,good⟩ := M.good_exists margin room
  exact ⟨Z,M.restricted good room⟩

/-- An explicit infinite sequence at its true maximum budget. -/
theorem sequence (n : ℕ) (large : 3 ≤ n) :
    ∃ M : Data (Fin (20*(3*n))) (3*n), ∃ Z, M.Restricted Z (23*n-1) := by
  obtain ⟨M⟩ := data_exists (m:=3*n) (by omega)
  exact ⟨M,M.restricted_exists (by omega) (by omega)⟩

#print axioms trim_live
#print axioms trim_outside
#print axioms trim_one
#print axioms restricted
#print axioms restricted_exists
#print axioms sequence
end PairBarrier.Data
