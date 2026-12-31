import BarrierThreshold
import BarrierCuts
import BarrierSupport

/-!
Combined statements for the old-position obstruction.
The family, the fixed-reference estimate and the K4 pattern are
due to Plasma AI. The notes separate those inputs from the claims
checked here. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier
open Cobertura Seis Finset
variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- The degree, live support and retention conclusions apply to
every old list below the sharp classification threshold 4m. -/
structure OldList (M : Data α m) (R : Lista α) : Prop where
  shape : (∀ i, R i=M.A ∨ R i=M.B) ∧ (copies R M.A).card=3 ∧ (copies R M.B).card=3
  zero : load R=0
  live : pago R=∅ ∧ vivos M.family R=M.W
  outside : ∀ V : Lista α, (∀ i, V i ∈ M.family) →
    (∑ x ∈ base V \ vivos M.family R, wt V x)=0
  two : ∀ i j : Idx, ∀ L : Finset (Finset α),
    (L : Set (Finset α)) ⊆ M.family → L.card≤5 →
    Covered (insert (R i) (insert (R j) L))
  one : ∀ i : Idx, ∃ J : Finset (Finset α), J.card=6 ∧ (∀ F ∈ J, M.Base F) ∧
    (insert (R i) J).card=7 ∧ ¬ Covered (insert (R i) J)

/-- All assertions refer to a single example at rank 10m and T=8m. -/
structure Obstruction (M : Data α m) : Prop where
  rank : ∀ F ∈ M.family, F.card=10*m
  lower : Resiste M.family (8*m+1)
  upper : ∃ Z : Finset α, Z.card=8*m+1 ∧ ∀ F ∈ M.family, (F ∩ Z).Nonempty
  six : P6 M.family
  fixed_pair : ∀ L : Finset (Finset α), (L : Set (Finset α)) ⊆ M.family →
    L.card≤7 → M.A∈L → M.B∈L → Covered L
  failure : ¬ P7 M.family
  minimum : Minima M.family M.referenceList ∧
    (quad M.referenceList).card=0 ∧ load M.referenceList=0
  below : ∀ R : Lista α, (∀ i, R i ∈ M.family) → load R<4*m → OldList M R
  boundary : ∃ R : Lista α, (∀ i, R i ∈ M.family) ∧ load R=4*m ∧
    ∃ i, R i ≠ M.A ∧ R i ≠ M.B
  inversion : ∀ K : Finset (Finset α), (K : Set (Finset α)) ⊆ M.family →
    K.card≤4 → (∀ x, ∃ R ∈ K, x ∉ R) →
    ∀ Z : Finset α, IsCut K Z → ∀ F ∈ M.family, Disjoint F Z →
      let I := trace K F
      let N := neighbors K I Z
      16*m < I.card+N.card+min I.card N.card
  prescribed : ∀ A ∈ M.family, ∀ B ∈ M.family, (A ∩ B).card ≤ 2*m →
    ∀ r : ℕ, 9*r ≤ 6*m → ∀ D ∈ M.family,
      (∃ Z ⊆ D, Z.card=8*m-r) ∧ ∀ Z ⊆ D, Z.card=8*m-r →
      Resiste (replies M.family Z) (r+1) ∧
      ∀ F ∈ replies M.family Z, ∀ G ∈ replies M.family Z,
        40*m < 9*(F ∩ G).card ∧ 2*m < (F ∩ G ∩ (A ∪ B)).card

theorem Data.below (M : Data α m) {R : Lista α} (rows : ∀ i, R i ∈ M.family)
    (low : load R < 4*m) : OldList M R := by
  have zero := M.small_is_zero rows low
  have few : 5*load R ≤ 10*m := by omega
  exact ⟨M.classify_sharp rows low,zero,M.old_live rows few,
    fun _ v => M.exterior_zero rows few v,
    fun i j _ l size => M.retain_two rows few i j l size,M.retain_one rows few⟩

theorem Data.obstruction (M : Data α m) : Obstruction M := by
  refine ⟨fun _ f => M.uniform f,M.resistant,M.cover,M.six,
    fun _ l s => M.anchored l s,M.not_seven,M.zero_minimum,
    fun _ rows low => M.below rows low,M.boundary,
    fun _ k size empty _ cut _ f avoid => M.inverse_cut k size empty cut f avoid,?_⟩
  intro A a B b far r radius D d
  have := M.pos
  obtain ⟨ex,all⟩ := prescribed (W:=M.W) (T:=8*m) (k:=10*m) (r:=r)
    (by rw [M.cw]; omega) M.resistant (fun _ f => M.uniform f) (fun _ f => M.within f)
    (by omega) (by omega) (by omega) (by omega) a b (by omega) d
  refine ⟨ex,?_⟩
  intro Z zd size
  obtain ⟨rs,per⟩ := all Z zd size
  refine ⟨rs,?_⟩
  intro F f G g
  obtain ⟨p,q,_⟩ := per F f G g
  omega

theorem exists_obstruction (hm : 0<m) :
    ∃ M : Data (Fin (20*m)) m, Obstruction M := by
  obtain ⟨M⟩ := data_exists hm
  exact ⟨M,M.obstruction⟩

#print axioms Data.below
#print axioms Data.obstruction
#print axioms exists_obstruction
end PairBarrier
