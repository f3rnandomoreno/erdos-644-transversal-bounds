import FourRows

/-!
Empty triples and projections onto the live endpoints of covering pairs.
The first row is prescribed. No finiteness of the ambient set or family
is required. Project led by Fernando Moreno Ruiz.
-/
namespace FocusBridge
open Finset Cobertura CrossTraces

variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F G J X Y Z : Finset α} {K : Frame α} {k T p : ℕ}

/-- The first three rows have no single common point. -/
def EmptyTriple (K : Frame α) : Prop := K.a ∩ K.b ∩ K.c = ∅

def base (K : Frame α) := K.a ∪ K.b ∪ K.c

/-- A vertex cover of the graph of pairs meeting the four fixed rows. -/
def Blocks (K : Frame α) (Z : Finset α) : Prop :=
  ∀ x y, K.covers x y → x ∈ Z ∨ y ∈ Z

/-- Only endpoints that have a partner in a cover of all four rows. -/
noncomputable def live (K : Frame α) : Finset α := by
  classical
  exact (base K).filter (fun x => ∃ y, K.covers x y)

noncomputable def cut (K : Frame α) (Z : Finset α) := live K ∩ Z
noncomputable def side (K : Frame α) (Z : Finset α) := live K \ Z

noncomputable def proj (H : Set (Finset α)) (K : Frame α) (Z : Finset α) :=
  Proj H (cut K Z) (fun F => F ∩ side K Z)

noncomputable def dead (K : Frame α) := (base K ∩ K.d) \ live K

omit [DecidableEq α] in
theorem fourth (K : Frame α) : Blocks K K.d := fun _ _ c => c.2.2.2

theorem live_mem {x : α} : x ∈ live K ↔ x ∈ base K ∧ ∃ y, K.covers x y := by
  classical
  exact mem_filter

theorem endpoint {x y : α} (z : EmptyTriple K) (cov : K.covers x y) : x ∈ live K := by
  refine live_mem.mpr ⟨?_,y,cov⟩
  by_contra outside
  simp only [base,mem_union,not_or] at outside
  have inside : y ∈ K.a ∩ K.b ∩ K.c :=
    mem_inter.mpr ⟨mem_inter.mpr ⟨cov.1.resolve_left outside.1.1,
      cov.2.1.resolve_left outside.1.2⟩,cov.2.2.1.resolve_left outside.2⟩
  rw [z] at inside
  exact notMem_empty _ inside

/-- Deleting all dead points preserves the blocking property. -/
theorem trimmed (z : EmptyTriple K) (block : Blocks K Z) : Blocks K (cut K Z) := by
  intro x y cov
  rcases block x y cov with xz|yz
  · exact .inl (mem_inter.mpr ⟨endpoint z cov,xz⟩)
  · exact .inr (mem_inter.mpr ⟨endpoint z cov.flip,yz⟩)

/-- The projection test is an equivalence for three fixed replies.
The three replies need avoid only the live part of the cut. -/
theorem exact_test (z : EmptyTriple K) (block : Blocks K Z)
    (fd : Disjoint F (cut K Z)) (gd : Disjoint G (cut K Z))
    (jd : Disjoint J (cut K Z)) :
    Covered K F G J ↔ ∃ x, x ∈ F ∩ side K Z ∧ x ∈ G ∩ side K Z ∧ x ∈ J ∩ side K Z := by
  constructor
  · rintro ⟨x,y,cov,hf,hg,hj⟩
    have same {u v : α} (c : K.covers u v) (vc : v ∈ cut K Z)
        (a : u ∈ F ∨ v ∈ F) (b : u ∈ G ∨ v ∈ G) (d : u ∈ J ∨ v ∈ J) :
        ∃ x, x ∈ F ∩ side K Z ∧ x ∈ G ∩ side K Z ∧ x ∈ J ∩ side K Z := by
      have uf := a.resolve_right (fun e => disjoint_left.mp fd e vc)
      have ug := b.resolve_right (fun e => disjoint_left.mp gd e vc)
      have uj := d.resolve_right (fun e => disjoint_left.mp jd e vc)
      have lu := endpoint z c
      have other : u ∈ side K Z := mem_sdiff.mpr ⟨lu,fun uz =>
        disjoint_left.mp fd uf (mem_inter.mpr ⟨lu,uz⟩)⟩
      exact ⟨u,mem_inter.mpr ⟨uf,other⟩,mem_inter.mpr ⟨ug,other⟩,
        mem_inter.mpr ⟨uj,other⟩⟩
    rcases trimmed z block x y cov with xc|yc
    · exact same cov.flip xc hf.symm hg.symm hj.symm
    · exact same cov yc hf hg hj
  · rintro ⟨x,xf,xg,xj⟩
    have lx : x ∈ live K := (mem_sdiff.mp (mem_inter.mp xf).2).1
    obtain ⟨y,c⟩ := (live_mem.mp lx).2
    exact ⟨x,y,c,.inl (mem_inter.mp xf).1,.inl (mem_inter.mp xg).1,.inl (mem_inter.mp xj).1⟩

theorem seven (hp : P7 H) (rows : K.In H) (f : F ∈ H) (g : G ∈ H) (j : J ∈ H) :
    Covered K F G J := by
  let L : Finset (Finset α) := {K.a,K.b,K.c,K.d,F,G,J}
  have sub : (L : Set (Finset α)) ⊆ H := by
    obtain ⟨a,b,c,d⟩ := rows
    intro E hE
    simp only [L,mem_coe,mem_insert,mem_singleton] at hE
    rcases hE with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have sz : L.card ≤ 7 := by
    unfold L
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (Nat.add_le_add_right (by simp) _)) _)) _)) _)) _)) _)
  obtain ⟨x,y,h⟩ := hp L sub sz
  exact ⟨x,y,⟨h K.a (by simp [L]),h K.b (by simp [L]),h K.c (by simp [L]),
    h K.d (by simp [L])⟩,h F (by simp [L]),h G (by simp [L]),h J (by simp [L])⟩

theorem cross (hp : P7 H) (rows : K.In H) (z : EmptyTriple K) (block : Blocks K Z) :
    Cross (proj H K Z) (proj H K Z) (proj H K Z) := by
  rintro _ ⟨F,f,fd,rfl⟩ _ ⟨G,g,gd,rfl⟩ _ ⟨J,j,jd,rfl⟩
  exact (exact_test z block fd gd jd).mp (seven hp rows f g j)

/-- Any two replies provide one finite cover of the entire family. -/
theorem transversal (hp : P7 H) (rows : K.In H) (z : EmptyTriple K) (block : Blocks K Z)
    (f : F ∈ H) (fd : Disjoint F (cut K Z)) (g : G ∈ H) (gd : Disjoint G (cut K Z)) :
    Hits H (cut K Z ∪ (F ∩ G ∩ side K Z)) := by
  have first : F ∩ side K Z ∈ proj H K Z := ⟨F,f,fd,rfl⟩
  have second : G ∩ side K Z ∈ proj H K Z := ⟨G,g,gd,rfl⟩
  have covers := (cross hp rows z block).pair first second
  have eq : F ∩ side K Z ∩ (G ∩ side K Z) = F ∩ G ∩ side K Z := by
    ext x
    simp only [mem_inter]
    grind
  rw [eq] at covers
  exact projected_hits (fun _ => inter_subset_left) covers

/-- The measured transversal number may be zero precisely when the
cut itself hits every row. The same choice of cut controls all pairs. -/
def Certificate (H : Set (Finset α)) (K : Frame α) (Z : Finset α) (T p : ℕ) : Prop :=
  let P := proj H K Z
  Cross P P P ∧ Number P p ∧ (p = 0 ↔ Hits H (cut K Z)) ∧
  T+1 ≤ (cut K Z).card + p ∧ Bounds P P P p p p ∧
  3*p ≤ (side K Z).card + 2 ∧
  ∀ F ∈ H, Disjoint F (cut K Z) → ∀ G ∈ H, Disjoint G (cut K Z) →
    Hits H (cut K Z ∪ (F ∩ G ∩ side K Z))

theorem certificate (hp : P7 H) (hr : Resiste H (T+1)) (rows : K.In H)
    (z : EmptyTriple K) (block : Blocks K Z) :
    ∃ p, Certificate H K Z T p := by
  let P := proj H K Z
  have common : Cross P P P := cross hp rows z block
  have sub : ∀ F ∈ P, F ⊆ side K Z := by
    rintro _ ⟨_,_,_,rfl⟩
    exact inter_subset_right
  have global := fun (F : Finset α) (f : F ∈ H) (fd : Disjoint F (cut K Z))
      (G : Finset α) (g : G ∈ H) (gd : Disjoint G (cut K Z)) =>
    transversal hp rows z block f fd g gd
  by_cases ne : P.Nonempty
  · obtain ⟨p,hp'⟩ := common.number ne ne
    have pos := hp'.pos ne
    have size := common.bounds ne ne ne hp' hp' hp'
    have m := size.2.2 _ sub
    have lower := projected_lower (fun _ => inter_subset_left) hr hp'
    refine ⟨p,common,hp',⟨by omega,?_⟩,lower,size,by omega,global⟩
    intro hit
    obtain ⟨_,F,f,fd,_⟩ := ne
    obtain ⟨x,hx⟩ := hit F f
    exact False.elim (disjoint_left.mp fd (mem_inter.mp hx).1 (mem_inter.mp hx).2)
  have hits : Hits H (cut K Z) := projected_empty ne
  have n0 : Number P 0 := by
    refine ⟨fun _ bad => False.elim ((Nat.not_lt_zero _) bad),∅,card_empty,?_⟩
    intro F f
    exact False.elim (ne ⟨F,f⟩)
  have num : Bounds P P P 0 0 0 :=
    ⟨fun _ _ _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _,fun _ _ => Nat.zero_le _⟩
  have low := lower_of_hits hr hits
  exact ⟨0,common,n0,⟨fun _ => hits,fun _ => rfl⟩,by omega,num,by omega,global⟩

/-- Count dead points exactly once. -/
theorem accounting (K : Frame α) :
    (cut K K.d).card + (dead K).card = (base K ∩ K.d).card := by
  have js : (base K ∩ K.d) ∩ live K = cut K K.d := by
    ext x
    simp only [cut,mem_inter,live_mem]
    grind
  have c := card_sdiff_add_card_inter (base K ∩ K.d) (live K)
  rw [js] at c
  unfold dead
  omega

/-- Quantitative residual alternative. In this branch the projected
class really is nonempty and the displayed inequalities apply to all
replies to the same cut. -/
theorem residual (cert : Certificate H K Z T p) {m : ℕ}
    (big : m < p) :
    (proj H K Z).Nonempty ∧
    (∀ F ∈ H, Disjoint F (cut K Z) → 2*m+1 ≤ (F ∩ side K Z).card) ∧
    (∀ F ∈ H, Disjoint F (cut K Z) → ∀ G ∈ H, Disjoint G (cut K Z) →
      m+1 ≤ (F ∩ G ∩ side K Z).card ∧ Hits H (cut K Z ∪ (F ∩ G ∩ side K Z))) ∧
    3*m+1 ≤ (side K Z).card := by
  obtain ⟨_,_,zero,_,cost,supp,all⟩ := cert
  refine ⟨?_,?_,?_,by omega⟩
  · by_contra no
    have := zero.mpr (projected_empty no)
    omega
  · intro F f fd
    have first : F ∩ side K Z ∈ proj H K Z := ⟨F,f,fd,rfl⟩
    have := cost.2.1 _ first
    omega
  · intro F f fd G g gd
    have first : F ∩ side K Z ∈ proj H K Z := ⟨F,f,fd,rfl⟩
    have second : G ∩ side K Z ∈ proj H K Z := ⟨G,g,gd,rfl⟩
    have pair := cost.1 _ first _ second
    have eq : F ∩ side K Z ∩ (G ∩ side K Z) = F ∩ G ∩ side K Z := by
      ext x
      simp only [mem_inter]
      grind
    rw [eq] at pair
    exact ⟨by omega,all F f fd G g gd⟩

#print axioms seven
#print axioms trimmed
#print axioms exact_test
#print axioms cross
#print axioms transversal
#print axioms certificate
#print axioms accounting
#print axioms residual
end FocusBridge
