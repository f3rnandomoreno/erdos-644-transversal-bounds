import HighApply
import TrimLimits
import TrimSharp

/-!
Sharp two-position retention, the live-contact conclusions, the
prescribed-star escape estimate and the every-row confinement test
in one family at its exact transversal number.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura CrossTraces
variable {α : Type*} [DecidableEq α] {s T₀ n : ℕ} (M : Data α s)
variable {W : Finset α}

/-- Positions are labelled. The upper endpoint n is included. -/
def Retains (H : Set (Finset α)) (n : ℕ) : Prop :=
  ∀ R : Lista α, (∀ i, R i∈H) → load R≤n → ∀ i j : Idx,
    ∀ L : Finset (Finset α), (L : Set (Finset α)) ⊆ H → L.card≤5 →
      Covered (insert (R i) (insert (R j) L))

/-- Even imposing maximum degree four and retaining two distinct
positions with exactly five further rows gives the same threshold. -/
def RetainsCapped (H : Set (Finset α)) (n : ℕ) : Prop :=
  ∀ R : Lista α, Corta H R → load R≤n → ∀ i j : Idx, i≠j →
    ∀ L : Finset (Finset α), (L : Set (Finset α)) ⊆ H → L.card=5 →
      Covered (insert (R i) (insert (R j) L))

theorem retention_iff (good : M.Good W T₀) (n : ℕ) :
    (Retains (M.trim W) n ↔ n<8*s) ∧ (RetainsCapped (M.trim W) n ↔ n<8*s) := by
  have pos : n<8*s → Retains (M.trim W) n := by
    intro low R rows pay i j L sub small
    exact M.trim_high rows (by omega) i j sub small
  have imp : Retains (M.trim W) n → RetainsCapped (M.trim W) n := by
    intro h R rows pay i j _ L sub size
    exact h R rows.1 pay i j L sub size.le
  have neg : RetainsCapped (M.trim W) n → n<8*s := by
    intro ok
    by_contra! h
    obtain ⟨R,cap,pay,_,i,j,ne,_,_,L,sub,size,no⟩ :=
      M.trim_sharp good (A:=M.A) (.inl rfl)
    exact no (ok R cap (by omega) i j ne L sub size)
  exact ⟨⟨fun h => neg (imp h),pos⟩,⟨neg,fun h => imp (pos h)⟩⟩

/-- All tests use the same trimming set at every available budget.
Live Theorems 1 and 4 are in the first field. The third live theorem
is strengthened to arbitrary load in the contact field. -/
structure JointBarrier (W : Finset α) (T₀ : ℕ) : Prop where
  live : M.CompleteBarrier W T₀
  sharp : ∀ n : ℕ, (Retains (M.trim W) n ↔ n<8*s) ∧
    (RetainsCapped (M.trim W) n ↔ n<8*s)
  contact : ∀ T : ℕ, ∀ R : Lista α, (∀ i, R i∈M.trim W) → ∀ A ∈ M.trim W,
    2*min (125*T) (108*(10*s)) <
      240*(A ∩ ContactReader.support R).card+120*(10*s)+15*ContactReader.load R
  confinement : ∀ T ≤ T₀, ∀ A ∈ M.trim W,
    ∃ B ∈ M.trim W, ∃ C ∈ M.trim W, ∃ D ∈ M.trim W,
      A ∩ B ∩ C = ∅ ∧ (A ∪ B ∪ C ∪ D).card = 20*s ∧
        83*T+8 < 27*(A ∪ B ∪ C ∪ D).card + 15*(10*s)
  exterior : ∀ T ≤ T₀, ∀ A ∈ M.trim W, ∀ Y : Finset α, A ⊆ Y →
    ∀ t : ℕ, Y.card≤10*s+T+t → ∀ I ⊆ Y, I.card ≤ T₀ →
    ∃ G ∈ M.trim W, Disjoint G I ∧ 8*s ≤ T+t+(G \ Y).card ∧
      4*T+2 ≤ 3*(10*s)+2*t+2*(G \ Y).card
  anchor : ∀ T ≤ T₀, ∀ A ∈ M.trim W, ∀ Y : Finset α, A ⊆ Y →
    ∀ t : ℕ, Y.card≤10*s+T+t → ∀ I ⊆ A, I.card+T ≤ 10*s →
      ∀ w : ℕ, (∀ F ∈ M.trim W, Disjoint F I → (F \ Y).card ≤ w) →
        4*T+2 ≤ 3*(10*s)+2*t+2*w
  prescribed : ∀ T ≤ T₀, 10*s ≤ 2*T → ∀ A ∈ M.trim W, ∀ B ∈ M.trim W,
    (A ∩ B).card+T≤10*s →
    ∃ G ∈ M.trim W, Disjoint G (A ∩ B) ∧
      4*T+2 ≤ 3*(10*s)+2*(10*s-T-(A ∩ B).card)+2*(G \ (A ∪ B)).card

theorem joint_barrier (good : M.Good W T₀) (small : 3*T₀<23*s) :
    M.JointBarrier W T₀ := by
  refine ⟨M.complete_barrier good small,M.retention_iff good,?_,?_,?_,?_,?_⟩
  · exact fun _ _ rows _ a => M.trim_contact rows a
  · exact fun _ high _ a => M.trim_four good small high a
  · exact fun _ high _ a _ ay _ size _ iy limit => M.trim_star good small high a ay size iy limit
  · intro T high A a Y ay t size I ia limit w bound
    by_cases rank : 10*s ≤ 2*T
    · obtain ⟨G,g,dis,_,bill⟩ := M.trim_star good small high a ay size (ia.trans ay) (by omega)
      have := bound G g dis
      omega
    omega
  exact fun _ high rank _ a _ b far => M.trim_prescribed_pair good small high rank a b far

theorem joint_exists (margin : 3*(10*s)+2 ≤ 4*T₀) (small : 3*T₀<23*s) :
    ∃ W, M.JointBarrier W T₀ := by
  obtain ⟨W,good⟩ := M.good_exists margin small
  exact ⟨W,M.joint_barrier good small⟩

/-- At rank 30n the exact transversal number is 23n, and the first
failing two-position test is at load 24n, including among capped lists. -/
theorem joint_sequence (n : ℕ) (large : 3 ≤ n) :
    ∃ M : Data (Fin (20*(3*n))) (3*n), ∃ W,
      M.JointBarrier W (23*n-1) ∧ Number (M.trim W) (23*n) ∧
      (∀ F ∈ M.trim W, F.card=30*n) ∧ P6 (M.trim W) ∧ ¬ P7 (M.trim W) ∧
      (∀ l, Retains (M.trim W) l ↔ l<24*n) ∧
      ∀ l, RetainsCapped (M.trim W) l ↔ l<24*n := by
  obtain ⟨M⟩ := data_exists (m:=3*n) (by omega)
  obtain ⟨W,all⟩ := M.joint_exists (T₀:=23*n-1) (by omega) (by omega)
  have size := all.live.number
  rw [show 23*n-1+1 = 23*n by omega] at size
  refine ⟨M,W,all,size,?_,all.live.old.six,all.live.not_seven,?_,?_⟩
  · intro F f
    rw [all.live.old.rank F f]
    omega
  · intro l
    rw [(all.sharp l).1]
    omega
  intro l
  rw [(all.sharp l).2]
  omega

#print axioms retention_iff
#print axioms joint_barrier
#print axioms joint_exists
#print axioms joint_sequence
end PairBarrier.Data
