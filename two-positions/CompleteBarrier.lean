import TrimTests
import TrimReader

/-!
One family, at its actual transversal number. Both live-contact
tests hold for every admissible budget and all the prescriptions.
The stronger universal seven-row hypothesis fails.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura Seis CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T T₀ : ℕ} (M : Data α s)
variable {A B D I J W : Finset α}

/-- The word "complete" concerns the list of tests in this statement.
The construction is not a counterexample to the original conjecture. -/
structure CompleteBarrier (W : Finset α) (T₀ : ℕ) : Prop where
  old : M.Restricted W T₀
  number : Number (M.trim W) (T₀+1)
  zero : Minima (M.trim W) M.referenceList ∧ (quad M.referenceList).card=0
  not_seven : ¬ P7 (M.trim W)
  distant : ∀ T ≤ T₀, ∀ A ∈ M.trim W, ∃ D ∈ M.trim W, (A ∩ D).card+T≤10*s
  first : ∀ T ≤ T₀, 3*(10*s)+2 ≤ 4*T → ∀ A ∈ M.trim W, ∀ D ∈ M.trim W,
    ∀ I ⊆ A, I.card=(10*s+1)/2 → ∀ J ⊆ D \ A, J.card=T-(10*s+1)/2 →
      M.LiveFrame (M.trim W) A D I J T
  fourth : ∀ T ≤ T₀, 3*(10*s) ≤ 4*T → ∀ A ∈ M.trim W, ∀ B ∈ M.trim W,
    (A ∩ B).card+T≤10*s → ∀ r : ℕ, 9*r+5*(10*s)≤7*T → ∀ D ∈ M.trim W,
      (∃ S ⊆ D, S.card+r=T) ∧
      ∀ S ⊆ D, S.card+r=T → PairAll.Result (M.trim W) A B S (10*s) T r

theorem complete_barrier (good : M.Good W T₀) (small : 3*T₀ < 23*s) :
    M.CompleteBarrier W T₀ := by
  refine ⟨M.restricted good small,⟨good.resist,W,good.size,fun _ f => f.2⟩,
    ⟨good.minimum.1,good.minimum.2.1⟩,good.fail,?_,?_,?_⟩
  · intro T t A a
    exact Spreading.distant (T:=T) (fun _ h => good.resist _ (by omega))
      (fun _ f => M.uniform f.1) (by omega) a
  · intro T t rank A a D d I ia ci J jd cj
    exact M.trim_live_frame good small rank t a d ia ci jd cj
  intro T t rank A a B b far r budget
  exact M.trim_pair_result good small rank t budget a b far

theorem complete_exists (margin : 3*(10*s)+2 ≤ 4*T₀) (small : 3*T₀ < 23*s) :
    ∃ W, M.CompleteBarrier W T₀ := by
  obtain ⟨W,good⟩ := M.good_exists margin small
  exact ⟨W,M.complete_barrier good small⟩

/-- At rank 30n the exact transversal number is 23n. -/
theorem complete_sequence (n : ℕ) (large : 3 ≤ n) :
    ∃ M : Data (Fin (20*(3*n))) (3*n), ∃ W, M.CompleteBarrier W (23*n-1) := by
  obtain ⟨M⟩ := data_exists (m:=3*n) (by omega)
  exact ⟨M,M.complete_exists (by omega) (by omega)⟩

/-- The exact signature after the hypotheses of Simultaneous.main. -/
theorem simultaneous (all : M.CompleteBarrier W T₀) (high : T ≤ T₀)
    (margin : 3*(10*s)+2 ≤ 4*T) (a : A∈M.trim W) (d : D∈M.trim W)
    (ia : I ⊆ A) (ci : I.card=(10*s+1)/2) (jd : J ⊆ D \ A) (cj : J.card=T-(10*s+1)/2) :
    ∃ R : Lista α, Minima (M.trim W) R ∧
    ∃ K : Frame α, K.a = A ∧ K.d = D ∧
      Disjoint K.b I ∧ Disjoint K.c (A \ I) ∧ J ⊆ D \ FocusBridge.base K ∧
      SpreadBridge.Joint (M.trim W) K (10*s) T ∧
      (∃ S, K.d ∩ FocusBridge.base K ⊆ S ∧ S ⊆ K.d ∧ S.card = (3*(10*s)+3)/4) ∧
      ∀ S, K.d ∩ FocusBridge.base K ⊆ S → S ⊆ K.d → S.card = (3*(10*s)+3)/4 →
        Simultaneous.Conclusion (M.trim W) K S (10*s) T (quad R).card := by
  obtain ⟨K,ka,kd,bi,cr,jx,joint,_,_,ex,all'⟩ :=
    all.first T high margin A a D d I ia ci J jd cj
  exact ⟨M.referenceList,all.zero.1,K,ka,kd,bi,cr,jx,joint,ex,all'⟩

/-- The exact signature after the hypotheses of PairAll.main. -/
theorem pair_main (all : M.CompleteBarrier W T₀) (high : T ≤ T₀)
    (rank : 3*(10*s) ≤ 4*T) (a : A∈M.trim W) (b : B∈M.trim W)
    (far : (A ∩ B).card+T ≤ 10*s) :
    let r := (7*T-5*(10*s))/9
    (10*s)/36 ≤ r ∧ ∃ D ∈ M.trim W, ∃ Z ⊆ D, Z.card+r=T ∧
      PairAll.Result (M.trim W) A B Z (10*s) T r ∧
      ∀ F ∈ SplitVetos.Replies (M.trim W) Z, ∀ G ∈ SplitVetos.Replies (M.trim W) Z,
        10*s < 6*(F ∩ G ∩ (A ∪ B)).card := by
  let r := (7*T-5*(10*s))/9
  obtain ⟨⟨Z,za,cz⟩,full⟩ := all.fourth T high rank A a B b far r (by unfold r; omega) A a
  have res := full Z za cz
  refine ⟨by omega,A,a,Z,za,cz,res,?_⟩
  intro F f G g
  have h := res.2.2 F f G g
  unfold PairPayment.share at h
  omega

#print axioms complete_barrier
#print axioms complete_exists
#print axioms complete_sequence
#print axioms simultaneous
#print axioms pair_main
end PairBarrier.Data
