import BarrierModel

/-!
The fixed-pair rectangle inequality is due to Plasma AI.
The six-row check adapts their omission count to this second family.
-/
namespace PairBarrier
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {m : ℕ}

def Covered (L : Finset (Finset α)) := ∃ x y : α, ∀ F ∈ L, x ∈ F ∨ y ∈ F
def P6 (H : Set (Finset α)) := ∀ L : Finset (Finset α),
  (L : Set (Finset α)) ⊆ H → L.card ≤ 6 → Covered L

namespace Data
variable (M : Data α m) {F : Finset α} {J L : Finset (Finset α)}

theorem omitted (f : M.Base F) : (M.U \ F).card = 8*m := by
  rw [card_sdiff_of_subset f.1,M.cu,f.2]
  omega

private theorem area (f : M.Base F) :
    ((M.X \ F) ×ˢ (M.Y \ F)).card ≤ 16*m*m := by
  have dis : Disjoint (M.X \ F) (M.Y \ F) :=
    (M.xy.mono_left sdiff_subset).mono_right sdiff_subset
  have h := M.omitted f
  rw [U,union_sdiff_distrib,card_union_of_disjoint dis] at h
  rw [card_product]
  generalize (M.X \ F).card = a at h ⊢
  generalize (M.Y \ F).card = b at h ⊢
  have eq : (a+b)*(a+b) = (8*m)*(8*m) := by rw [h]
  nlinarith [sq_nonneg ((a:ℤ)-b)]

theorem anchored (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card ≤ 7)
    (a : M.A ∈ L) (b : M.B ∈ L) : Covered L := by
  let J := (L.erase M.A).erase M.B
  have base (F : Finset α) (h : F ∈ J) : M.Base F := by
    obtain ⟨nb,p⟩ := mem_erase.mp h
    obtain ⟨na,l⟩ := mem_erase.mp p
    exact M.base_of (sub l) na nb
  have small : J.card ≤ 5 := by
    have bm : M.B ∈ L.erase M.A := mem_erase.mpr ⟨M.ne.symm,b⟩
    rw [show J = _ from rfl,card_erase_of_mem bm,card_erase_of_mem a]
    omega
  by_contra no
  let rect := fun F : Finset α => (M.X \ F) ×ˢ (M.Y \ F)
  have covers : M.X ×ˢ M.Y ⊆ J.biUnion rect := by
    rintro ⟨x,y⟩ p
    obtain ⟨xx,yy⟩ := mem_product.mp p
    have bad : ¬ ∀ F ∈ L, x ∈ F ∨ y ∈ F := fun h => no ⟨x,y,h⟩
    push Not at bad
    obtain ⟨F,v,xf,yf⟩ := bad
    have na : F ≠ M.A := by rintro rfl; exact xf (mem_union_left _ xx)
    have nb : F ≠ M.B := by rintro rfl; exact yf (mem_union_left _ yy)
    exact mem_biUnion.mpr ⟨F,mem_erase.mpr ⟨nb,mem_erase.mpr ⟨na,v⟩⟩,
      mem_product.mpr ⟨mem_sdiff.mpr ⟨xx,xf⟩,mem_sdiff.mpr ⟨yy,yf⟩⟩⟩
  have upper := sum_le_card_nsmul J (fun F => (rect F).card) (16*m*m)
    (fun F h => M.area (base F h))
  rw [Nat.nsmul_eq_mul] at upper
  have p := ((card_le_card covers).trans card_biUnion_le).trans
    (upper.trans (Nat.mul_le_mul_right _ small))
  rw [card_product,M.cx,M.cy] at p
  have pos := Nat.mul_pos M.pos M.pos
  nlinarith

def index (J : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  J.filter (fun F => x ∉ F)

private theorem omitted_sum (base : ∀ F ∈ J, M.Base F) :
    (∑ x ∈ M.U, (index J x).card) = J.card * (8*m) := by
  unfold index
  simp only [card_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro F h
  rw [← card_filter]
  have e : M.U.filter (fun x => x ∉ F) = M.U \ F := by ext; simp
  rw [e]
  exact M.omitted (base F h)

private theorem needed (base : ∀ F ∈ J, M.Base F) {V : Finset α} (vu : V ⊆ M.U) {x : α}
    (no : ∀ y ∈ V, ¬ ∀ F ∈ J, x ∈ F ∨ y ∈ F) :
    V.card ≤ (index J x).card * (8*m) := by
  have sub : V ⊆ (index J x).biUnion (fun F => M.U \ F) := by
    intro y hy
    have p := no y hy
    push Not at p
    obtain ⟨F,hF,xf,yf⟩ := p
    exact mem_biUnion.mpr ⟨F,mem_filter.mpr ⟨hF,xf⟩,mem_sdiff.mpr ⟨vu hy,yf⟩⟩
  have all := (card_le_card sub).trans card_biUnion_le
  have eq := sum_const_nat (s:=index J x) (m:=8*m) (f:=fun F => (M.U \ F).card)
    (fun F h => M.omitted (base F (mem_filter.mp h).1))
  exact all.trans eq.le

private theorem pure_six (base : ∀ F ∈ J, M.Base F) (small : J.card ≤ 6) : Covered J := by
  by_contra no
  have low (x : α) (_ : x ∈ M.U) : 3 ≤ (index J x).card := by
    have p := M.needed base (Subset.refl M.U) (x:=x) (fun y _ h => no ⟨x,y,h⟩)
    rw [M.cu] at p
    by_contra! h
    have := p.trans (Nat.mul_le_mul_right _ (show (index J x).card ≤ 2 by omega))
    have := M.pos
    omega
  have sum := sum_le_sum (s:=M.U) low
  rw [sum_const,Nat.nsmul_eq_mul,M.cu,M.omitted_sum base] at sum
  have := sum.trans (Nat.mul_le_mul_right _ small)
  have := M.pos
  omega

private theorem with_A (sub : (L : Set (Finset α)) ⊆ M.family) (size : L.card ≤ 6)
    (a : M.A ∈ L) (b : M.B ∉ L) : Covered L := by
  let J := L.erase M.A
  have base (F : Finset α) (h : F ∈ J) : M.Base F := by
    obtain ⟨na,l⟩ := mem_erase.mp h
    exact M.base_of (sub l) na (by rintro rfl; exact b l)
  have small : J.card ≤ 5 := by
    rw [show J = _ from rfl,card_erase_of_mem a]
    omega
  by_contra no
  have bad (x : α) (h : x ∈ M.X) (y : α) : ¬ ∀ F ∈ J, x ∈ F ∨ y ∈ F := by
    intro p
    apply no
    refine ⟨x,y,?_⟩
    intro F v
    by_cases e : F = M.A
    · exact Or.inl (e.symm ▸ (show x ∈ M.A from mem_union_left _ h))
    exact p F (mem_erase.mpr ⟨e,v⟩)
  have xx (x : α) (h : x ∈ M.X) : 3 ≤ (index J x).card := by
    have p := M.needed base (Subset.refl M.U) (x:=x) (fun y _ => bad x h y)
    rw [M.cu] at p
    by_contra! l
    have := p.trans (Nat.mul_le_mul_right _ (show (index J x).card ≤ 2 by omega))
    have := M.pos
    omega
  have yy (y : α) (_ : y ∈ M.Y) : 2 ≤ (index J y).card := by
    have p := M.needed base (show M.X ⊆ M.U from subset_union_left) (x:=y)
      (fun x h p => bad x h y (fun F f => (p F f).symm))
    rw [M.cx] at p
    by_contra! l
    have := p.trans (Nat.mul_le_mul_right _ (show (index J y).card ≤ 1 by omega))
    have := M.pos
    omega
  have sx := sum_le_sum (s:=M.X) xx
  have sy := sum_le_sum (s:=M.Y) yy
  rw [sum_const,Nat.nsmul_eq_mul,M.cx] at sx
  rw [sum_const,Nat.nsmul_eq_mul,M.cy] at sy
  have upper := (M.omitted_sum base).le.trans (Nat.mul_le_mul_right _ small)
  rw [U,sum_union M.xy] at upper
  have := M.pos
  omega

theorem six : P6 M.family := by
  intro L sub size
  by_cases a : M.A ∈ L
  · by_cases b : M.B ∈ L
    · exact M.anchored sub (by omega) a b
    exact M.with_A sub size a b
  by_cases b : M.B ∈ L
  · exact M.swap.with_A (by rwa [swap_family]) size b a
  exact M.pure_six (fun F h => M.base_of (sub h) (by rintro rfl; exact a h)
    (by rintro rfl; exact b h)) size

#print axioms anchored
#print axioms six
end Data
end PairBarrier
