import PlasmaReply

/-!
The conclusions of the two main results on live contacts hold together
in Plasma AI's fixed-pair family, although the full seven-row condition
fails. All choices of the prescribed sets are quantified.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura Seis CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {A B C D I J : Finset α}

/-- The four rows and all allowed extensions of the veto. -/
def FrameReport (A D I J : Finset α) (T : ℕ) : Prop :=
  ∃ K : Frame α, K.a = A ∧ K.d = D ∧ K.In M.family ∧ EmptyTriple K ∧
    Disjoint K.b I ∧ Disjoint K.c (A \ I) ∧
    J ⊆ D \ FocusBridge.base K ∧ 2*T < (FocusBridge.base K).card ∧
    dead K = ∅ ∧ cut K D = D ∩ FocusBridge.base K ∧
    (cut K D).card + ((4*T-3*(10*s))/2+(dead K).card) ≤ T ∧
    (∃ S, D ∩ FocusBridge.base K ⊆ S ∧ S ⊆ D ∧ S.card=(3*(10*s)+3)/4) ∧
    ∀ S, D ∩ FocusBridge.base K ⊆ S → S ⊆ D → S.card=(3*(10*s)+3)/4 → M.Report K S T

theorem prescribed_frame (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A∈M.family) (d : D∈M.family) (ia : I ⊆ A) (ci : I.card=5*s)
    (jd : J ⊆ D \ A) (cj : J.card=T-5*s) :
    M.FrameReport A D I J T := by
  obtain ⟨B,C,b,c,bi,cr,join,tri,jx,wide⟩ := M.fill_base margin small a ia ci jd cj
  let K : Frame α := ⟨A,B,C,D⟩
  have rows : K.In M.family := ⟨a,.inr (.inr b),.inr (.inr c),d⟩
  obtain ⟨cut_eq,none⟩ := M.full_cut a b c D
  obtain ⟨pay,supp,full,out⟩ := M.stock margin a d b c join tri jx cj
  have bound : (D ∩ FocusBridge.base K).card + (4*T-3*(10*s))/2 ≤ T := pay
  refine ⟨K,rfl,rfl,rows,tri,bi,cr,jx,wide,none,cut_eq,?_,?_,?_⟩
  · rw [cut_eq,none,card_empty,Nat.add_zero]
    exact bound
  · exact exists_subsuperset_card_eq
      (show D ∩ FocusBridge.base K ⊆ D from inter_subset_left) (by omega)
      (by rw [M.uniform d]; omega)
  intro S _ sd size
  exact M.report margin small rows tri none sd size supp full out

/-- All estimates of the prescribed-pair theorem hold for *every*
veto of the specified size in every row. The full reply family can
serve as its own subclass. -/
theorem every_pair (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (a : A∈M.family) (b : B∈M.family) (far : (A ∩ B).card+T≤10*s)
    {r : ℕ} (radius : 9*r+5*(10*s) ≤ 7*T) (d : D∈M.family) :
    (∃ Z ⊆ D, Z.card=T-r) ∧
    ∀ Z ⊆ D, Z.card=T-r → Resiste (replies M.family Z) (r+1) ∧
      ∀ F ∈ replies M.family Z, ∀ G ∈ replies M.family Z,
        5*T < 9*(F ∩ G).card ∧ 2*T < 10*s+3*(F ∩ G ∩ (A ∪ B)).card ∧
        10*s < 6*(F ∩ G ∩ (A ∪ B)).card := by
  have pos := M.pos
  exact PairBarrier.prescribed (W:=M.W) (by rw [M.cw]; omega)
    (fun _ h => M.resistant _ (by omega)) (fun _ f => M.uniform f)
    (fun _ f => M.within f) (by omega) (by omega) (by omega) radius a b far d

/-- All parameters refer to a single family. In particular P7 is
false, whereas the first and fourth conclusions hold simultaneously. -/
structure Barrier (T : ℕ) : Prop where
  old : PairBarrier.Obstruction M
  lower : Resiste M.family (T+1)
  zero : Minima M.family M.referenceList ∧ (quad M.referenceList).card=0
  not_seven : ¬ P7 M.family
  distant : ∀ A ∈ M.family, ∃ D ∈ M.family, (A ∩ D).card+T≤10*s
  first : ∀ A ∈ M.family, ∀ D ∈ M.family, ∀ I ⊆ A, I.card=5*s →
    ∀ J ⊆ D \ A, J.card=T-5*s → M.FrameReport A D I J T
  fourth : ∀ A ∈ M.family, ∀ B ∈ M.family, (A ∩ B).card+T≤10*s →
    ∀ r : ℕ, 9*r+5*(10*s) ≤ 7*T → ∀ D ∈ M.family,
      (∃ Z ⊆ D, Z.card=T-r) ∧
      ∀ Z ⊆ D, Z.card=T-r → Resiste (replies M.family Z) (r+1) ∧
        ∀ F ∈ replies M.family Z, ∀ G ∈ replies M.family Z,
          5*T < 9*(F ∩ G).card ∧ 2*T < 10*s+3*(F ∩ G ∩ (A ∪ B)).card ∧
          10*s < 6*(F ∩ G ∩ (A ∪ B)).card

theorem barrier (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s) : M.Barrier T := by
  have lower : Resiste M.family (T+1) := fun _ h => M.resistant _ (by omega)
  exact ⟨M.obstruction,lower,⟨M.zero_minimum.1,M.zero_minimum.2.1⟩,M.not_seven,
    fun _ a => Spreading.distant lower (fun _ f => M.uniform f) (by omega) a,
    fun _ a _ d _ ia ci _ jd cj => M.prescribed_frame margin small a d ia ci jd cj,
    fun _ a _ b far _ radius _ d => M.every_pair margin small a b far radius d⟩

theorem exists_barrier (pos : 0 < s) (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s) :
    ∃ M : Data (Fin (20*s)) s, M.Barrier T := by
  obtain ⟨M⟩ := PairBarrier.data_exists pos
  exact ⟨M,M.barrier margin small⟩

#print axioms prescribed_frame
#print axioms every_pair
#print axioms barrier
#print axioms exists_barrier
end PairBarrier.Data
