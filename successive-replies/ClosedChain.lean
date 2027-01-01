import ClosedTogether

/-!
Arbitrary finite depth. Each pair of replies inherits the surviving
points of every preceding pair. The deletions and prices can depend
on the entire history. The same exceptional veto applies throughout.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Closed
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {M H : Set (Finset α)}
variable {r h b N c w k T q j : ℕ} {Y L E D S F G R X W P : Finset α}
variable {K : Frame α}

structure Round where
  width : ℕ
  gain : ℕ
  erase : ℕ
  length : ℕ
  allowed : ℕ → ℕ → Prop
  rate : ℕ → ℕ
  cap : ∀ i < length, ∀ s t, allowed s t → s+i*t ≤ rate i

def bill : List Round → ℕ
  | [] => 0
  | a::l => total a.rate a.length + bill l

def duration : List Round → ℕ
  | [] => 0
  | a::l => a.length + duration l

def fits (n : ℕ) : List Round → ℕ → Prop
  | [],_ => True
  | a::l,h => a.width + a.erase ≤ h ∧
    2*n + loss a.gain (a.length+1) < (a.length+1)*a.width ∧ fits n l (a.gain+1)

def together (M : Set (Finset α)) (L : Finset α) : List Round → Prop
  | [] => True
  | a::l => Stable M L a.width a.gain a.allowed ∧ together M L l

def play (M : Set (Finset α)) : List Round → Finset α → Finset α → Prop
  | [],_,_ => True
  | a::l,F,P => ∀ W : Finset α, (F ∩ P ∩ W).card ≤ a.erase →
      ∀ s t, a.allowed s t → Next M (fun U G R =>
        a.gain < (U ∩ G ∩ R ∩ (P \ W)).card ∧
          play M l R (U ∩ G ∩ R ∩ (P \ W))) s t F

theorem finite (M : Set (Finset α)) {l : List Round} (valid : fits L.card l h) :
    Permitted (fun X => together (Replies M X) L l) (bill l) (duration l) := by
  induction l generalizing h with
  | nil =>
    exact ⟨fun _ _ _ => True,trivial,fun _ _ _ _ _ _ => trivial,
      fun _ _ _ _ no => False.elim (no trivial)⟩
  | cons a l ih =>
    obtain ⟨_,mass,tail⟩ := valid
    exact (test M a.cap mass).combine (ih tail)

theorem run {l : List Round} (valid : fits L.card l h) (good : together M L l)
    (f : F ∈ M) (pl : P ⊆ L) (size : h ≤ (F ∩ P).card) : play M l F P := by
  induction l generalizing F P h with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨len,_,tail⟩ := valid
    obtain ⟨now,later⟩ := good
    intro W w s t st
    have cnt := card_sdiff_add_card_inter (F ∩ P) W
    have eq : (F ∩ P) \ W = F ∩ (P \ W) := by
      ext x
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [eq] at cnt
    have next := now F f (P \ W) (sdiff_subset.trans pl) (by omega) s t st
    intro U u
    obtain ⟨G,⟨g,last⟩,gu⟩ := next U u
    refine ⟨G,⟨g,?_⟩,gu⟩
    intro V v
    obtain ⟨R,⟨o,heavy⟩,rv⟩ := last V v
    refine ⟨R,⟨o,heavy,ih tail later o
      (inter_subset_right.trans (sdiff_subset.trans pl)) ?_⟩,rv⟩
    have incl : F ∩ G ∩ R ∩ (P \ W) ⊆ R :=
      inter_subset_left.trans inter_subset_right
    rw [inter_eq_right.mpr incl]
    exact heavy

theorem depth (M : Set (Finset α)) {l : List Round} (valid : fits L.card l h) :
    ∃ X : Finset α, X.card ≤ bill l ∧
      ∀ F ∈ Replies M X, ∀ P ⊆ L, h ≤ (F ∩ P).card → play (Replies M X) l F P := by
  obtain ⟨X,x,z⟩ := (finite M valid).finish
  exact ⟨X,x,fun _ f _ pl size => run valid z f pl size⟩

theorem beforeFrame (sub : M ⊆ avoiding H S) (e : E ∈ avoiding H S)
    {l : List Round} (valid : fits E.card l (max ((4*T-3*k)/2+1) q)) :
    ∃ X : Finset α, X.card ≤ bill l ∧
      ∀ F ∈ Replies M X, ∀ K : Frame α, Fixed H D S K k T q →
        play (Replies M X) l F (E ∩ side K D) := by
  obtain ⟨X,x,z⟩ := depth M valid
  refine ⟨X,x,?_⟩
  intro F f K fx
  have pair := (fx.full.pair F (sub f.1) E e).1
  have same := fx.last
  subst D
  unfold Simultaneous.common at pair
  apply z F f _ inter_subset_left
  rw [← inter_assoc]
  omega

#print axioms finite
#print axioms run
#print axioms depth
#print axioms beforeFrame
end Lock.Closed
