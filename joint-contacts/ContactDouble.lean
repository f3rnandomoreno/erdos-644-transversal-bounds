import ContactWeights

/-!
Arbitrary prescribed first rows. Two triples share a top-weight veto
on their double points. The resulting lower bound holds simultaneously
for all pairs of replies, without the hypothesis q > 0.
-/
open Finset Cobertura Seis Amplitud TripleCharge CoverWeights Positive
namespace ContactWeights
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F V Z U P Q I J : Finset α} {k T z : ℕ} {R : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ}

private theorem half (no : Disjoint (A ∩ B) C) (x : α) :
    ind A x + ind B x + ind C x ≤ 2 ∧
    (ind A x + ind B x + ind C x = 2 → x ∈ doubles A B C) := by
  have n := (disjoint_left.mp no) (a:=x)
  simp only [mem_inter,mem_union,doubles,ind] at n ⊢
  split_ifs <;> grind

theorem doubleCost (h : Cover H V ω δ) (hp : P ∈ doublesOf H A)
    (hq : Q ∈ doublesOf H D) (zv : Z ⊆ V) (pz : Disjoint P Z) (qz : Disjoint Q Z) :
    (∑ x ∈ Z, ω x) ≤ (∑ x ∈ positive ω (P ∩ Q), ω x) + 3*δ := by
  obtain ⟨ha,B,hb,C,hc,n,rfl⟩ := hp
  obtain ⟨hd,E,he,F,hf,m,rfl⟩ := hq
  let R := lista A B C D E F
  have val (x : α) : (occ R x).card ≤ 4 ∧
      ((occ R x).card = 4 → x ∈ doubles A B C ∩ doubles D E F) ∧
      (x ∈ Z → (occ R x).card ≤ 2) := by
    obtain ⟨l,u⟩ := half n x
    obtain ⟨r,v⟩ := half m x
    unfold R
    rw [seisFilas,mem_inter]
    simp only [grado]
    refine ⟨by omega,fun e => ⟨u (by omega),v (by omega)⟩,?_⟩
    intro xz
    have left : ind A x + ind B x + ind C x ≠ 2 := fun a => disjoint_left.mp pz (u a) xz
    have right : ind D x + ind E x + ind F x ≠ 2 := fun b => disjoint_left.mp qz (v b) xz
    omega
  have good : Corta H R := by
    constructor
    · intro i
      unfold R lista
      split <;> assumption
    exact fun x => (val x).1
  have cap := deficit h good zv (fun x hx => (val x).2.2 hx)
  have incl : positive ω (quad R) ⊆ positive ω (doubles A B C ∩ doubles D E F) :=
    fun x hx => mem_filter.mpr ⟨(val x).2.1 (es_quad.mp (mem_filter.mp hx).1),(mem_filter.mp hx).2⟩
  have pv : doubles A B C ⊆ V := union_subset
    (inter_subset_left.trans (h.inside A ha))
    (inter_subset_right.trans (h.inside C hc))
  have g : (∑ x ∈ positive ω (quad R), ω x) ≤
      ∑ x ∈ positive ω (doubles A B C ∩ doubles D E F), ω x :=
    sum_le_sum_of_subset_of_nonneg incl fun x hx _ => h.nonneg _ (pv (mem_inter.mp (mem_filter.mp hx).1).1)
  exact cap.trans (add_le_add_left g _)

#print axioms doubleCost
end ContactWeights
