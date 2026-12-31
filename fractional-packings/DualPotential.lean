import DualPairs
import DualVariation

open Finset
namespace FractionalDual.Law
variable {ι : Type*} [Fintype ι] (M : Law ι) (G : Geometry ι)

include M in
theorem support : (univ : Finset ι).Nonempty := by
  by_contra h
  have e := not_nonempty_iff_eq_empty.mp h
  have a := M.total
  rw [e, sum_empty] at a
  exact zero_ne_one a

variable [DecidableEq ι]

def basis (i : ι) : Vec ι := fun j => if i = j then 1 / M.mass i else 0

theorem unit (i : ι) (p : Vec ι) : M.dot (M.basis i) p = p i := by
  unfold dot
  rw [sum_eq_single i]
  · simp only [basis, ↓reduceIte, mul_div_cancel₀ _ (M.pos i).ne', one_mul]
  · intro j _ ne
    simp [basis, ne.symm]
  simp

def pairDir (i j : ι) : Vec ι := fun l => M.basis i l + M.basis j l

theorem both (i j : ι) (p : Vec ι) : M.dot (M.pairDir i j) p = p i + p j := by
  calc
    _ = M.dot (M.basis i) p + M.dot (M.basis j) p := by
      unfold dot
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      unfold pairDir
      ring
    _ = _ := by rw [M.unit,M.unit]

def cuts : Finset (Cut ι) :=
  (univ.image fun i : ι => (M.basis i, (71:ℚ)/40)) ∪
  ((univ ×ˢ univ).image fun t : ι × ι => (M.pairDir t.1 t.2, 9/2 - G.w t.1 t.2))

theorem cuts_iff (p : Vec ι) :
    M.ok (M.cuts G) p ↔ (∀ i, 71/40 ≤ p i) ∧ (∀ i j, 9/2-G.w i j ≤ p i+p j) := by
  constructor
  · intro h
    constructor
    · intro i
      rw [← M.unit i p]
      exact h (M.basis i,71/40) (mem_union.mpr (Or.inl (mem_image.mpr ⟨i,mem_univ _,rfl⟩)))
    intro i j
    rw [← M.both i j p]
    exact h (M.pairDir i j,9/2-G.w i j)
      (mem_union.mpr (Or.inr (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_univ _,mem_univ _⟩,rfl⟩)))
  rintro ⟨h,g⟩ k hk
  rcases mem_union.mp hk with a|b
  · obtain ⟨i,_,rfl⟩ := mem_image.mp a
    exact (h i).trans_eq (M.unit i p).symm
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp b
  exact (g i j).trans_eq (M.both i j p).symm

/-- p = 71/40 + λ is the shifted minimizer. -/
theorem potential :
    ∃ (L : Potential G) (p : Vec ι), (∀ i, p i = 71/40+L.val i) ∧
      M.ok (M.cuts G) p ∧ (∀ z, M.ok (M.cuts G) z → M.dot p p ≤ M.dot z z) := by
  let z : Vec ι := fun _ => 3
  have h : M.ok (M.cuts G) z := by
    rw [M.cuts_iff]
    constructor
    · intro i
      norm_num [z]
    intro i j
    unfold z
    linarith only [G.nn i j]
  obtain ⟨p,_,pi,low⟩ := M.minimize ∅ _ z (by simp [eqs]) h
  obtain ⟨ha,hb⟩ := (M.cuts_iff G _).mp pi
  refine ⟨⟨fun i => p i - 71/40, fun i => sub_nonneg.mpr (ha i), ?_⟩,p,?_,pi,
    fun z zi => low z (by simp [eqs]) zi⟩
  · intro i j
    linarith only [hb i j]
  intro i
  change p i = 71/40 + (p i - 71/40)
  ring

theorem active_pair {L : Potential G} {p : Vec ι} (hp : ∀ i, p i = 71/40+L.val i)
    (pi : M.ok (M.cuts G) p) (low : ∀ z, M.ok (M.cuts G) z → M.dot p p ≤ M.dot z z)
    (bad : ∃ i j, G.w i j ≤ 19/20) : Nonempty (Pair L) := by
  by_contra h
  have slack : ∀ i j, p i + p j ≠ 9/2-G.w i j := by
    intro i j eq
    exact h ⟨⟨i,j,by linarith only [eq,hp i,hp j]⟩⟩
  obtain ⟨a,b,ab⟩ := bad
  have high : ∃ i, 71/40 < p i := by
    by_contra! h0
    exact slack a b (le_antisymm (by linarith only [h0 a,h0 b,ab]) (((M.cuts_iff G _).mp pi).2 a b))
  obtain ⟨i,hi⟩ := high
  have g : ∀ j ∈ M.cuts G, M.dot j.1 p = j.2 → M.dot j.1 (M.basis i) ≤ 0 := by
    intro j hj eq
    rcases mem_union.mp hj with e|e
    · obtain ⟨k,_,rfl⟩ := mem_image.mp e
      have pk : p k = 71/40 := (M.unit k p).symm.trans eq
      have ne : i ≠ k := fun he => hi.ne (he ▸ pk.symm)
      change M.dot (M.basis k) _ ≤ _
      rw [M.unit]
      simp [basis, ne]
    obtain ⟨⟨k,l⟩,_,rfl⟩ := mem_image.mp e
    exact (slack k l ((M.both k l p).symm.trans eq)).elim
  have v := M.firstVariation pi low _ g
  rw [M.comm,M.unit] at v
  linarith only [v,hi]

#print axioms potential
#print axioms active_pair
end FractionalDual.Law
