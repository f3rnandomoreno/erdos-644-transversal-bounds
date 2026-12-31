import TriplePrice

/-!
Classifying vertex covers of the graph of all pairs that meet four rows.
This is the four-point maximal intersecting family classification
applied to the sets of missed rows. See Brouwer, Mills, Mills and
Verbeek (2013), Proposition 1.2, and the diagram after Definition
1.2.8 of Notes on CSPs and Polymorphisms. The three opposite pairs of edges in K4 give eight orientations, each
a star or a triangle. This elementary observation is also used for a
different purpose in Energy, "Four weak cross contacts". See paper.pdf.
Research directed by Fernando Moreno Ruiz.
-/
namespace FourCuts
open Finset CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {A B C D X Y Z : Finset α} {K L : Frame α}

def triangle (A B C : Finset α) := (A ∩ B) ∪ (A ∩ C) ∪ (B ∩ C)

def star (A B C D : Finset α) :=
  (A ∩ (B ∪ C ∪ D)) ∪ ((B ∩ C ∩ D) \ A)

/-- A list of twelve candidates, with coincidences and inclusions allowed. -/
def canonical (A B C D Z : Finset α) : Prop :=
  (A ⊆ Z ∨ B ⊆ Z ∨ C ⊆ Z ∨ D ⊆ Z) ∨
  (triangle A B C ⊆ Z ∨ triangle A B D ⊆ Z ∨
   triangle A C D ⊆ Z ∨ triangle B C D ⊆ Z) ∨
  (star A B C D ⊆ Z ∨ star B A C D ⊆ Z ∨
   star C A B D ⊆ Z ∨ star D A B C ⊆ Z)

omit [DecidableEq α] in
private theorem force (w : ¬ X ⊆ Z)
    (test : ∀ x ∈ X, ∀ y ∈ Y, x ∈ Z ∨ y ∈ Z) : Y ⊆ Z := by
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp w
  exact fun y hy => (test x hx y hy).resolve_left nx

private theorem fan (ab : A ∩ B ⊆ Z) (ac : A ∩ C ⊆ Z) (ad : A ∩ D ⊆ Z)
    (bcd : B ∩ C ∩ D ⊆ Z) : star A B C D ⊆ Z := by
  intro x hx
  rcases mem_union.mp hx with first|second
  · obtain ⟨xa,h⟩ := mem_inter.mp first
    rcases mem_union.mp h with bc|xd
    · rcases mem_union.mp bc with xb|xc
      · exact ab (mem_inter.mpr ⟨xa,xb⟩)
      · exact ac (mem_inter.mpr ⟨xa,xc⟩)
    · exact ad (mem_inter.mpr ⟨xa,xd⟩)
  · exact bcd (mem_sdiff.mp second).1

private theorem face (ab : A ∩ B ⊆ Z) (ac : A ∩ C ⊆ Z) (bc : B ∩ C ⊆ Z) :
    triangle A B C ⊆ Z := union_subset (union_subset ab ac) bc

/-- Only eight choices remain after ruling out the four whole rows. -/
theorem classify (h : Blocks (⟨A,B,C,D⟩ : Frame α) Z) :
    canonical A B C D Z := by
  by_cases a : A ⊆ Z
  · exact .inl (.inl a)
  by_cases b : B ⊆ Z
  · exact .inl (.inr (.inl b))
  by_cases c : C ⊆ Z
  · exact .inl (.inr (.inr (.inl c)))
  by_cases d : D ⊆ Z
  · exact .inl (.inr (.inr (.inr d)))
  have bcd : B ∩ C ∩ D ⊆ Z := force a (by
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind)
  have acd : A ∩ C ∩ D ⊆ Z := force b (by
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind)
  have abd : A ∩ B ∩ D ⊆ Z := force c (by
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind)
  have abc : A ∩ B ∩ C ⊆ Z := force d (by
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind)
  have p : A ∩ B ⊆ Z ∨ C ∩ D ⊆ Z := by
    refine or_iff_not_imp_left.mpr fun no => force no ?_
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind
  have q : A ∩ C ⊆ Z ∨ B ∩ D ⊆ Z := by
    refine or_iff_not_imp_left.mpr fun no => force no ?_
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind
  have r : A ∩ D ⊆ Z ∨ B ∩ C ⊆ Z := by
    refine or_iff_not_imp_left.mpr fun no => force no ?_
    intro x hx y hy
    apply h
    simp only [Frame.covers,mem_inter] at *
    grind
  right
  rcases p with ab|cd <;> rcases q with ac|bd <;> rcases r with ad|bc
  · exact .inr (.inl (fan ab ac ad bcd))
  · exact .inl (.inl (face ab ac bc))
  · exact .inl (.inr (.inl (face ab ad bd)))
  · rw [inter_comm A B] at ab
    exact .inr (.inr (.inl (fan ab bc bd acd)))
  · exact .inl (.inr (.inr (.inl (face ac ad cd))))
  · rw [inter_comm A C] at ac
    rw [inter_comm B C] at bc
    exact .inr (.inr (.inr (.inl (fan ac bc cd abd))))
  · rw [inter_comm A D] at ad
    rw [inter_comm B D] at bd
    rw [inter_comm C D] at cd
    exact .inr (.inr (.inr (.inr (fan ad bd cd abc))))
  · exact .inl (.inr (.inr (.inr (face bc bd cd))))

theorem triangle_blocks (A B C D : Finset α) :
    Blocks (⟨A,B,C,D⟩ : Frame α) (triangle A B C) := by
  intro x y cov
  simp only [Frame.covers] at cov
  simp only [triangle,mem_union,mem_inter]
  grind

theorem star_blocks (A B C D : Finset α) :
    Blocks (⟨A,B,C,D⟩ : Frame α) (star A B C D) := by
  intro x y cov
  apply TriplePrice.star A B C D
  simp only [Frame.covers] at cov ⊢
  grind

omit [DecidableEq α] in
private theorem up (sub : X ⊆ Z) (block : Blocks L X)
    (perm : ∀ x y, K.covers x y → L.covers x y) : Blocks K Z := by
  intro x y cov
  exact (block x y (perm x y cov)).imp (fun hx => sub hx) (fun hy => sub hy)

theorem sufficient (h : canonical A B C D Z) :
    Blocks (⟨A,B,C,D⟩ : Frame α) Z := by
  rcases h with (a|b|c|d)|(abc|abd|acd|bcd)|(sa|sb|sc|sd)
  · exact fun _ _ c => c.1.imp (fun x => a x) (fun y => a y)
  · exact fun _ _ c => c.2.1.imp (fun x => b x) (fun y => b y)
  · exact fun _ _ h => h.2.2.1.imp (fun x => c x) (fun y => c y)
  · exact fun _ _ c => c.2.2.2.imp (fun x => d x) (fun y => d y)
  · exact up abc (triangle_blocks A B C D) (fun _ _ h => h)
  · exact up abd (triangle_blocks A B D C) (by simp only [Frame.covers]; grind)
  · exact up acd (triangle_blocks A C D B) (by simp only [Frame.covers]; grind)
  · exact up bcd (triangle_blocks B C D A) (by simp only [Frame.covers]; grind)
  · exact up sa (star_blocks A B C D) (fun _ _ h => h)
  · exact up sb (star_blocks B A C D) (by simp only [Frame.covers]; grind)
  · exact up sc (star_blocks C A B D) (by simp only [Frame.covers]; grind)
  · exact up sd (star_blocks D A B C) (by simp only [Frame.covers]; grind)

/-- No assumptions on sizes, cardinality of the ground set, repetitions
or common intersections. Every inclusion-minimal cover is on the list. -/
theorem blocks_iff :
    Blocks (⟨A,B,C,D⟩ : Frame α) Z ↔ canonical A B C D Z := ⟨classify,sufficient⟩


/-- Testing a lower price for every cover reduces to twelve inequalities.
One can also use any other predicate monotone under inclusion by the
same proof. -/
theorem price_iff {t : ℕ} :
    (∀ W : Finset α, Blocks (⟨A,B,C,D⟩ : Frame α) W → t ≤ W.card) ↔
    (t ≤ A.card ∧ t ≤ B.card ∧ t ≤ C.card ∧ t ≤ D.card) ∧
    (t ≤ (triangle A B C).card ∧ t ≤ (triangle A B D).card ∧
     t ≤ (triangle A C D).card ∧ t ≤ (triangle B C D).card) ∧
    (t ≤ (star A B C D).card ∧ t ≤ (star B A C D).card ∧
     t ≤ (star C A B D).card ∧ t ≤ (star D A B C).card) := by
  constructor
  · intro price
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩ <;>
      apply price <;> apply sufficient <;> simp [canonical]
  · rintro ⟨⟨a,b,c,d⟩,⟨abc,abd,acd,bcd⟩,⟨sa,sb,sc,sd⟩⟩ W w
    rcases classify w with (h|h|h|h)|(h|h|h|h)|(h|h|h|h)
    all_goals apply le_trans _ (card_le_card h); assumption


theorem row_as_star (A : Finset α) : star A A A A = A := by
  ext x
  simp [star]

theorem triangle_as_star (A B C : Finset α) : star A B C C = triangle A B C := by
  ext x
  simp only [star,triangle,mem_union,mem_inter,mem_sdiff]
  grind

/-- A common threshold on all vertex covers over all ordered quadruples
is equivalent to a single inequality on ordered quadruples, allowing
repetitions. This equivalence has no uniformity or P7 assumption. -/
theorem all_prices_iff {H : Set (Finset α)} {t : ℕ} :
    (∀ K : Frame α, K.In H → ∀ W, Blocks K W → t ≤ W.card) ↔
    (∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, ∀ D ∈ H,
      t ≤ (A ∩ (B ∪ C ∪ D)).card + ((B ∩ C ∩ D) \ A).card) := by
  have count (A B C D : Finset α) :
      (star A B C D).card = (A ∩ (B ∪ C ∪ D)).card + ((B ∩ C ∩ D) \ A).card :=
    card_union_of_disjoint (sdiff_disjoint.symm.mono_left inter_subset_left)
  constructor
  · intro price A a B b C c D d
    rw [← count]
    exact price ⟨A,B,C,D⟩ ⟨a,b,c,d⟩ _ (star_blocks A B C D)
  · intro test
    have s {A B C D : Finset α} (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H) :
        t ≤ (star A B C D).card := by
      rw [count]
      exact test A a B b C c D d
    have r {A : Finset α} (a : A ∈ H) : t ≤ A.card := by
      simpa only [row_as_star] using s a a a a
    have tri {A B C : Finset α} (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) :
        t ≤ (triangle A B C).card := by
      simpa only [triangle_as_star] using s a b c c
    rintro ⟨A,B,C,D⟩ ⟨a,b,c,d⟩
    exact price_iff.mpr ⟨⟨r a,r b,r c,r d⟩,
      ⟨tri a b c,tri a b d,tri a c d,tri b c d⟩,
      ⟨s a b c d,s b a c d,s c a b d,s d a b c⟩⟩

#print axioms classify
#print axioms triangle_blocks
#print axioms star_blocks
#print axioms sufficient
#print axioms blocks_iff
#print axioms price_iff
#print axioms row_as_star
#print axioms triangle_as_star
#print axioms all_prices_iff
end FourCuts
