import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Anchors
open Finset
variable {α : Type*} [Fintype α] [DecidableEq α] {ι : Type*} [Fintype ι]
variable {k : ℕ} {R : Fin 6 → Finset α} {A : Finset (Fin 6)}
  {F : Fin 3 → Finset α} {H : Set (Finset α)} {x y : α}

def seen (L : ι → Finset α) (x : α) := univ.filter fun i => x ∈ L i
def missing (L : ι → Finset α) (x : α) := univ.filter fun i => x ∉ L i
def level (R : Fin 6 → Finset α) (L : ι → Finset α) : Prop :=
  ∀ x y, seen R x = seen R y → (seen L x).card = (seen L y).card
def anchor (R : Fin 6 → Finset α) (S : Finset α) : Prop := ∃ i, S = R i
def opposite (R : Fin 6 → Finset α) (x y : α) : Prop :=
  ∀ i, x ∈ R i ↔ y ∉ R i
def covers (R : Fin 6 → Finset α) (A : Finset (Fin 6)) (x y : α) : Prop :=
  ∀ i ∈ A, x ∈ R i ∨ y ∈ R i

/-- This assumption is local to the four chosen anchors. -/
def meets (R : Fin 6 → Finset α) (H : Set (Finset α)) (A : Finset (Fin 6)) : Prop :=
  ∀ x y, opposite R x y → ∀ S ∈ H,
    ∃ z ∈ S, covers R A x z ∨ covers R A y z

def separates (R : Fin 6 → Finset α) (H : Set (Finset α)) (m : ℕ) : Prop :=
  ∀ L : Fin m → Finset α, (∀ j, L j ∈ H) → level R L → ∀ j, anchor R (L j)

omit [Fintype α] in
theorem seen_mem {L : ι → Finset α} {i : ι} : i ∈ seen L x ↔ x ∈ L i := by
  simp [seen]

omit [Fintype α] in
theorem counts (L : ι → Finset α) (x : α) :
    (seen L x).card + (missing L x).card = Fintype.card ι :=
  (card_filter_add_card_filter_not (s:=univ) (fun i => x ∈ L i)).trans card_univ

omit [Fintype α] in
theorem incidence (L : ι → Finset α) (M : Finset α) :
    ∑ x ∈ M, (seen L x).card = ∑ i, (M ∩ L i).card := by
  simp only [seen,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1

theorem uniform_sum (L : ι → Finset α) (un : ∀ i, (L i).card = k) :
    ∑ x, (seen L x).card = Fintype.card ι * k := by
  rw [incidence]
  simp [un]

omit [Fintype α] in
theorem opposite_covers (h : opposite R x y) : covers R A x y := by
  intro i _
  by_cases e : y ∈ R i
  · exact .inr e
  exact .inl ((h i).mpr e)

omit [Fintype α] in
theorem maskLower (hit : meets R H A) (rows : ∀ i, F i ∈ H)
    (bad : ∀ x y, covers R A x y → ∃ j, x ∉ F j ∧ y ∉ F j)
    (h : opposite R x y) :
    3 ≤ (missing F x).card + (missing F y).card := by
  obtain ⟨j,nx,ny⟩ := bad x y (opposite_covers h)
  have mx : j ∈ missing F x := mem_filter.mpr ⟨mem_univ _,nx⟩
  have my : j ∈ missing F y := mem_filter.mpr ⟨mem_univ _,ny⟩
  have px := card_pos.mpr ⟨j,mx⟩
  have py := card_pos.mpr ⟨j,my⟩
  by_contra! less
  obtain ⟨z,zj,c⟩ := hit x y h _ (rows j)
  rcases c with cx|cy
  · obtain ⟨t,a,b⟩ := bad x z cx
    have eq := card_le_one.mp (show (missing F x).card ≤ 1 by omega)
      j mx t (mem_filter.mpr ⟨mem_univ _,a⟩)
    exact b (eq ▸ zj)
  · obtain ⟨t,a,b⟩ := bad y z cy
    have eq := card_le_one.mp (show (missing F y).card ≤ 1 by omega)
      j my t (mem_filter.mpr ⟨mem_univ _,a⟩)
    exact b (eq ▸ zj)

theorem blockConstancy (size : Fintype.card α = 2*k) (uniform : ∀ i, (F i).card = k)
    (mate : Equiv.Perm α) (opp : ∀ x, opposite R x (mate x))
    (hit : meets R H A) (rows : ∀ i, F i ∈ H)
    (bad : ∀ x y, covers R A x y → ∃ j, x ∉ F j ∧ y ∉ F j) :
    level R F := by
  have s := uniform_sum F uniform
  have tot := sum_congr (s₁:=univ) (s₂:=univ) rfl (fun x _ => counts F x)
  rw [sum_add_distrib,s,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,size,Fintype.card_fin] at tot
  let m := fun x => (missing F x).card
  have total : ∑ x, m x = 3*k := by
    change ∑ x, (missing F x).card = 3*k
    omega
  have point (x : α) (_ : x ∈ univ) : 3 ≤ m x + m (mate x) :=
    maskLower hit rows bad (opp x)
  have eq (z : α) : 3 = m z + m (mate z) := by
    refine (sum_eq_sum_iff_of_le point).mp ?_ z (mem_univ _)
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,sum_add_distrib,
      Equiv.sum_comp mate m,total,size]
    omega
  have lower (x y : α) (h : seen R x = seen R y) : m y ≤ m x := by
    have pair : opposite R x (mate y) := by
      intro i
      rw [← seen_mem,h,seen_mem]
      exact opp y i
    have h' : 3 ≤ m x + m (mate y) := maskLower hit rows bad pair
    have := eq y
    omega
  intro x y h
  have sx : (seen F x).card + m x = Fintype.card (Fin 3) := counts F x
  have sy : (seen F y).card + m y = Fintype.card (Fin 3) := counts F y
  have l := lower x y h
  have g := lower y x h.symm
  omega

theorem protection (size : Fintype.card α = 2*k) (pos : 0 < k)
    (uniform : ∀ i, (F i).card = k)
    (mate : Equiv.Perm α) (opp : ∀ x, opposite R x (mate x))
    (hit : meets R H A) (rows : ∀ i, F i ∈ H) (sep : separates R H 3) :
    ∃ x y, covers R A x y ∧ ∀ j, x ∈ F j ∨ y ∈ F j := by
  by_contra! h
  have bad : ∀ x y, covers R A x y → ∃ j, x ∉ F j ∧ y ∉ F j := h
  have lev := blockConstancy size uniform mate opp hit rows bad
  have all := sep F rows lev
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega)
  obtain ⟨j,a,b⟩ := bad z (mate z) (opposite_covers (opp z))
  obtain ⟨t,eq⟩ := all j
  rw [eq] at a b
  exact a ((opp z t).mpr b)

theorem uniqueness (size : Fintype.card α = 2*k)
    (triple : ∀ i j t, ∃ z, z ∈ R i ∧ z ∈ R j ∧ z ∈ R t)
    (sep : separates R H 6)
    (L : Fin 6 → Finset α) (rows : ∀ i, L i ∈ H) (uniform : ∀ i, (L i).card = k)
    (cap : ∀ x, (seen L x).card ≤ 3) :
    ∃ σ : Equiv.Perm (Fin 6), ∀ j, L j = R (σ j) := by
  have eq : ∀ x, (seen L x).card = 3 := by
    intro x
    refine (sum_eq_sum_iff_of_le (s:=univ) (fun z _ => cap z)).mp ?_ x (mem_univ _)
    rw [uniform_sum L uniform,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,size]
    omega
  have lev : level R L := by intro x y _;rw [eq,eq]
  have atRow : ∀ j, ∃ i, L j = R i := sep L rows lev
  choose f hf using atRow
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    let P : Finset (Fin 6) := {i,j}
    have pc : P.card = 2 := by simp [P,ne]
    have room := card_sdiff_add_card_eq_card (subset_univ P)
    rw [card_univ,Fintype.card_fin] at room
    obtain ⟨T,ts,c⟩ := exists_subset_card_eq (s:=univ \ P) (n:=2) (by omega)
    obtain ⟨a,b,_,ab⟩ := card_eq_two.mp c
    obtain ⟨z,u,v,w⟩ := triple (f i) (f a) (f b)
    have sub : T ∪ P ⊆ seen L z := by
      intro t ht
      rw [seen_mem,hf]
      rcases mem_union.mp ht with t1|t2
      · rw [ab,mem_insert,mem_singleton] at t1
        rcases t1 with rfl|rfl <;> assumption
      · simp only [P,mem_insert,mem_singleton] at t2
        rcases t2 with rfl|rfl
        · exact u
        · rwa [← h]
    have dis : Disjoint T P := disjoint_left.mpr fun _ m => (mem_sdiff.mp (ts m)).2
    have big := card_le_card sub
    rw [card_union_of_disjoint dis,eq,c,pc] at big
    contradiction
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,rfl⟩),hf⟩

/-- Linear weights are differences of point and representative indicators. -/
def score (mark : α → α) (c : α → ℤ) (S : Finset α) :=
  ∑ x, ((if x ∈ S then c x else 0) - (if mark x ∈ S then c x else 0))

theorem linearSeparation (mark : α → α) (c : α → ℤ)
    (same : ∀ x, seen R x = seen R (mark x))
    (sgn : ∀ S ∈ H, 0 ≤ score mark c S ∧ (score mark c S = 0 → anchor R S))
    (m : ℕ) : separates R H m := by
  intro L rows lev
  have zero : ∑ i, score mark c (L i) = 0 := by
    unfold score
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [sum_sub_distrib,sub_eq_zero]
    have formula (y : α) : (∑ i, if y ∈ L i then c x else 0) =
        (seen L y).card • c x := by
      rw [← sum_filter,sum_const]
      rfl
    rw [formula,formula,lev _ _ (same x)]
  have nonneg (i) (_ : i ∈ univ) := (sgn _ (rows i)).1
  intro i
  exact (sgn _ (rows i)).2 ((sum_eq_zero_iff_of_nonneg nonneg).mp zero i (mem_univ _))

/- The divisibility rule used in the original construction. -/
omit [Fintype α] in
theorem modularSeparation (M : Finset α)
    (block : ∀ t, 7 ∣ (M.filter fun z => seen R z = t).card)
    (rule : ∀ S ∈ H, (M ∩ S).card % 7 ≤ 1 ∧ ((M ∩ S).card % 7 = 0 → anchor R S))
    (m : ℕ) (few : m < 7) : separates R H m := by
  intro L rows lev
  have div : 7 ∣ ∑ i, (M ∩ L i).card := by
    rw [← incidence,← sum_fiberwise_of_maps_to
      (s:=M) (t:=M.image (seen R)) (g:=seen R) (fun _ hz => mem_image_of_mem _ hz)]
    apply dvd_sum
    intro t ht
    obtain ⟨z,_,e⟩ := mem_image.mp ht
    have same (x : α) (hx : x ∈ M.filter fun u => seen R u = t) :
        (seen L x).card = (seen L z).card := lev x z ((mem_filter.mp hx).2.trans e.symm)
    rw [sum_const_nat same]
    exact dvd_mul_of_dvd_left (block t) _
  let f := fun i => (M ∩ L i).card
  have total : ∑ i, f i = ∑ i, f i % 7 + 7 * (∑ i, f i / 7) := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    omega
  have incl : ∑ i, f i % 7 ≤ ∑ _i : Fin m, 1 :=
    sum_le_sum (fun i _ => (rule _ (rows i)).1)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_one] at incl
  change 7 ∣ ∑ i, f i at div
  have zero : ∑ i, f i % 7 = 0 := by omega
  intro i
  have ci : f i % 7 ≤ ∑ j, f j % 7 :=
    single_le_sum (f:=fun a => f a % 7) (fun j _ => Nat.zero_le _) (mem_univ i)
  apply (rule _ (rows i)).2
  change f i % 7 = 0
  omega

/-- Only the 2+2 split needs a special hypothesis. If a partner misses a
single designated anchor, all points of that row are its neighbours. -/
theorem oneSide (size : Fintype.card α = 2*k) (uniform : ∀ i, (R i).card = k)
    {S : Finset α} (sc : S.card = k) (pos : 0 < k)
    (opp : opposite R x y) (small : (A ∩ seen R x).card ≤ 1) :
    ∃ z ∈ S, covers R A x z ∨ covers R A y z := by
  by_contra! none
  obtain ⟨z,zs⟩ := card_pos.mp (show 0 < S.card by omega)
  have ex : (A ∩ seen R x).Nonempty := by
    by_contra h
    apply (none z zs).2
    intro i hi
    have n : x ∉ R i := fun hx => h ⟨i,mem_inter.mpr ⟨hi,seen_mem.mpr hx⟩⟩
    exact .inl (by by_contra ny;exact n ((opp i).mpr ny))
  obtain ⟨i,ih⟩ := ex
  have yi := (opp i).mp (seen_mem.mp (mem_inter.mp ih).2)
  have ys : y ∉ S := fun u => (none y u).1 (opposite_covers opp)
  have dis : Disjoint S (R i) := by
    refine disjoint_left.mpr ?_
    intro w ws wi
    apply (none w ws).2
    intro j hj
    by_cases jy : y ∈ R j
    · exact .inl jy
    have jh := mem_inter.mpr ⟨hj,seen_mem.mpr ((opp j).mpr jy)⟩
    have eq := card_le_one.mp small j jh i ih
    exact .inr (eq.symm ▸ wi)
  have small' : (insert y (S ∪ R i)).card ≤ Fintype.card α := card_le_univ _
  rw [card_insert_of_notMem (by simp [ys,yi]),card_union_of_disjoint dis,sc,uniform,size] at small'
  omega

theorem neighbours (size : Fintype.card α = 2*k) (pos : 0 < k)
    (uniform : ∀ i, (R i).card = k) (ac : A.card = 4) (un : ∀ S ∈ H, S.card = k)
    (double : ∀ x y, opposite R x y → (A ∩ seen R x).card = 2 → ∀ S ∈ H,
      ∃ z ∈ S, covers R A x z ∨ covers R A y z) :
    meets R H A := by
  intro x y opp S hs
  have opp' : opposite R y x := by intro i;rw [opp i,not_not]
  have sides : (A ∩ seen R x).card + (A ∩ seen R y).card = 4 := by
    have eq : A ∩ seen R x ∪ A ∩ seen R y = A := by
      ext i
      simp only [mem_union,mem_inter,seen_mem,opp i]
      grind
    have di : Disjoint (A ∩ seen R x) (A ∩ seen R y) := by
      refine disjoint_left.mpr ?_
      intro i ix iy
      exact (opp i).mp (seen_mem.mp (mem_inter.mp ix).2) (seen_mem.mp (mem_inter.mp iy).2)
    rw [← card_union_of_disjoint di,eq,ac]
  by_cases a : (A ∩ seen R x).card ≤ 1
  · exact oneSide size uniform (un S hs) pos opp a
  by_cases b : (A ∩ seen R y).card ≤ 1
  · obtain ⟨z,u,h⟩ := oneSide size uniform (un S hs) pos opp' b
    exact ⟨z,u,h.symm⟩
  exact double x y opp (by omega) S hs

/- Four extra rows F,G0,G1,G2 suffice to destroy the chosen triple.
The hypotheses describe omissions and do not assume failure of a pair. -/
omit [Fintype α] [DecidableEq α] in
theorem tripleFailure (T : Fin 3 → Finset α) (S : Finset α) (G : Fin 3 → Finset α)
    (noCore : ∀ x ∈ S, ∃ i, x ∉ T i)
    (inside : ∀ x ∈ S, (∀ i, x ∉ G i) ∨ ∃ i, x ∉ G i ∧ ∀ j, j ≠ i → x ∉ T j)
    (outside : ∀ i, ∀ x ∈ G i, ∃ j, j ≠ i ∧ x ∉ T j)
    (all : ∀ x, (∀ i, x ∈ G i) → ∀ i, x ∉ T i) :
    ¬∃ x y, (∀ i, x ∈ T i ∨ y ∈ T i) ∧ (x ∈ S ∨ y ∈ S) ∧
                  ∀ i, x ∈ G i ∨ y ∈ G i := by
  have one (x y : α) (h : x ∈ S) (p : ∀ i, x ∈ T i ∨ y ∈ T i)
      (g : ∀ i, x ∈ G i ∨ y ∈ G i) : False := by
    rcases inside x h with a|⟨i,ng,miss⟩
    · obtain ⟨i,d⟩ := noCore x h
      exact all y (fun j => (g j).resolve_left (a j)) i ((p i).resolve_left d)
    · obtain ⟨j,ne,ny⟩ := outside i y ((g i).resolve_left ng)
      exact ny ((p j).resolve_left (miss j ne))
  rintro ⟨x,y,p,h,g⟩
  rcases h with a|b
  · exact one x y a p g
  · exact one y x b (fun i => (p i).symm) (fun i => (g i).symm)

def line (i : Fin 7) : Finset (Fin 7) := {i, i+1, i+3}

theorem intersectLines : ∀ i j : Fin 7, ∃ s, s ∈ line i ∧ s ∈ line j := by decide

theorem packets : (∀ s : Fin 7, (univ.filter fun i => s ∉ line i).card = 4) ∧
    (∀ s : Fin 7, (s ∉ line 0 ∨ s ∉ line 1 ∨ s ∉ line 2) ∧
                  (s ∉ line 3 ∨ s ∉ line 4 ∨ s ∉ line 5)) := by decide

omit [Fintype α] [DecidableEq α] in
theorem freeFailure (S : Fin 7 → Finset α)
    (miss : ∀ x, ∃ i, ∀ s ∈ line i, x ∉ S s) :
    ¬∃ x y, ∀ s, x ∈ S s ∨ y ∈ S s := by
  rintro ⟨x,y,h⟩
  obtain ⟨i,a⟩ := miss x
  obtain ⟨j,b⟩ := miss y
  obtain ⟨s,u,v⟩ := intersectLines i j
  exact b s v ((h s).resolve_left (a s u))

theorem lengths (b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₁₀ k h t : ℕ)
    (lo : 97 ≤ k)
    (ord : b₁ ≤ b₂ ∧ b₂ ≤ b₃ ∧ b₃ ≤ b₄ ∧ b₄ ≤ b₅ ∧ b₅ ≤ b₆ ∧
      b₆ ≤ b₇ ∧ b₇ ≤ b₈ ∧ b₈ ≤ b₉ ∧ b₉ ≤ b₁₀)
    (mass : b₁+b₂+b₃+b₄+b₅+b₆+b₇+b₈+b₉+b₁₀=k)
    (first : h=2*(b₁+b₂+b₃+b₄)) (last : t=b₇+b₈+b₉+b₁₀) (target : 3*k < 4*h) :
    5*h ≤ 4*k ∧ h+19 < k ∧ k < 16*b₁ ∧ 7 ≤ b₁ ∧ 2*t+13 ≤ k ∧
    2*b₁₀+18 ≤ k ∧ 8*(h+5*b₅) ≥ 13*h ∧ k < h+5*b₅ ∧
    7*((k+3)/4)+19 ≤ 2*k := by omega

theorem balanced (m r k h : ℕ) (lo : 97 ≤ k) (s : r < 10)
    (decomp : k=10*m+r) (defh : h=8*m+2*(r-6)) :
    3*k < 4*h ∧ 4*k ≤ 5*h+24 := by omega

#print axioms maskLower
#print axioms blockConstancy
#print axioms protection
#print axioms uniqueness
#print axioms linearSeparation
#print axioms modularSeparation
#print axioms oneSide
#print axioms neighbours
#print axioms tripleFailure
#print axioms intersectLines
#print axioms packets
#print axioms freeFailure
#print axioms lengths
#print axioms balanced

abbrev Tags := Finset (Fin 6)
def universe3 := (univ : Tags).powersetCard 3
def supers (P : Tags) := ((univ : Tags) \ P).image (fun i => insert i P)

theorem superSize {P : Tags} (sz : P.card = 2) : (supers P).card = 4 := by
  have inj : Set.InjOn (fun i => insert i P) (↑((univ : Tags) \ P) : Set (Fin 6)) := by
    intro x hx y _ e
    have ne := (mem_sdiff.mp hx).2
    change insert x P = insert y P at e
    have mem : x ∈ insert y P := by rw [← e];simp
    exact (mem_insert.mp mem).resolve_right ne
  rw [supers,card_image_of_injOn inj,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,sz]

theorem superLabel {P t : Tags} (sz : P.card = 2) (h : t ∈ supers P) :
    P ⊆ t ∧ t ∈ universe3 := by
  obtain ⟨i,u,rfl⟩ := mem_image.mp h
  exact ⟨subset_insert _ _,mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_insert_of_notMem (mem_sdiff.mp u).2,sz]⟩⟩

theorem thirteen {P Q : Tags} {D : Finset Tags}
    (cp : P.card = 2) (cq : Q.card = 2) (dis : Disjoint P Q)
    (tr : D ⊆ universe3) (many : 13 ≤ D.card) :
    ∃ t ∈ D, P ⊆ t ∨ Q ⊆ t := by
  by_contra! h
  have ds : Disjoint (supers P) (supers Q) := by
    refine disjoint_left.mpr ?_
    intro z zp zq
    have l := superLabel cp zp
    have r := superLabel cq zq
    have sub : P ∪ Q ⊆ z := union_subset l.1 r.1
    have u := card_le_card sub
    rw [card_union_of_disjoint dis,cp,cq,(mem_powersetCard.mp l.2).2] at u
    contradiction
  have dt : Disjoint D (supers P ∪ supers Q) := by
    refine disjoint_left.mpr ?_
    intro z zd zb
    rcases mem_union.mp zb with a|b
    · exact (h z zd).1 (superLabel cp a).1
    · exact (h z zd).2 (superLabel cq b).1
  have inc : D ∪ (supers P ∪ supers Q) ⊆ universe3 :=
    union_subset tr (union_subset (fun _ a => (superLabel cp a).2)
      (fun _ b => (superLabel cq b).2))
  have card : universe3.card = 20 := by
    rw [universe3,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  have t := card_le_card inc
  rw [card_union_of_disjoint dt,card_union_of_disjoint ds,
      superSize cp,superSize cq,card] at t
  omega

theorem coveredByThirteen (size : Fintype.card α = 2*k) (pos : 0 < k)
    (uniform : ∀ i, (R i).card = k) (ac : A.card = 4)
    (un : ∀ S ∈ H, S.card = k) (tags : ∀ x, (seen R x).card = 3)
    (triple : ∀ i j t, ∃ z, z ∈ R i ∧ z ∈ R j ∧ z ∈ R t)
    (rule : ∀ S ∈ H, anchor R S ∨ 13 ≤ (S.image (seen R)).card) :
    meets R H A := by
  apply neighbours size pos uniform ac un
  intro x y h cp S hs
  let P := A ∩ seen R x
  let Q := A ∩ seen R y
  have eq : P ∪ Q = A := by
    ext z
    simp only [P,Q,mem_union,mem_inter,seen_mem,h z]
    grind
  have dis : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro i ix iy
    exact (h i).mp (seen_mem.mp (mem_inter.mp ix).2) (seen_mem.mp (mem_inter.mp iy).2)
  have cq : Q.card = 2 := by
    have card := congrArg Finset.card eq
    rw [card_union_of_disjoint dis,ac] at card
    change P.card = 2 at cp
    omega
  have cy (z : α) (inc : P ⊆ seen R z) : covers R A y z := by
    intro i ia
    by_cases iy : y ∈ R i
    · exact .inl iy
    exact .inr (seen_mem.mp (inc (mem_inter.mpr ⟨ia,seen_mem.mpr ((h i).mpr iy)⟩)))
  have cx (z : α) (inc : Q ⊆ seen R z) : covers R A x z := by
    intro i ia
    by_cases iy : y ∈ R i
    · exact .inr (seen_mem.mp (inc (mem_inter.mpr ⟨ia,seen_mem.mpr iy⟩)))
    exact .inl ((h i).mpr iy)
  rcases rule S hs with ⟨t,rfl⟩|large
  · obtain ⟨a,b,_,ab⟩ := card_eq_two.mp (show P.card = 2 from cp)
    obtain ⟨z,u,v,w⟩ := triple t a b
    refine ⟨z,u,.inr (cy z ?_)⟩
    rw [ab]
    intro i hi
    rw [mem_insert,mem_singleton] at hi
    rw [seen_mem]
    rcases hi with rfl|rfl <;> assumption
  have sub : S.image (seen R) ⊆ universe3 := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,tags z⟩
  obtain ⟨t,mt,inc⟩ := thirteen cp cq dis sub large
  obtain ⟨z,u,rfl⟩ := mem_image.mp mt
  exact ⟨z,u,inc.elim (fun p => .inr (cy z p)) (fun q => .inl (cx z q))⟩

theorem weightedProtection (size : Fintype.card α = 2*k) (pos : 0 < k)
    (uniform : ∀ i, (R i).card = k) (ac : A.card = 4)
    (un : ∀ S ∈ H, S.card = k) (tags : ∀ x, (seen R x).card = 3)
    (triple : ∀ i j t, ∃ z, z ∈ R i ∧ z ∈ R j ∧ z ∈ R t)
    (mate : Equiv.Perm α) (opp : ∀ x, opposite R x (mate x))
    (mark : α → α) (c : α → ℤ) (same : ∀ x, seen R x = seen R (mark x))
    (rule : ∀ S ∈ H, anchor R S ∨ 13 ≤ (S.image (seen R)).card)
    (sgn : ∀ S ∈ H, 0 ≤ score mark c S ∧ (score mark c S = 0 → anchor R S))
    (rows : ∀ i, F i ∈ H) :
    ∃ x y, covers R A x y ∧ ∀ j, x ∈ F j ∨ y ∈ F j :=
  protection size pos (fun i => un _ (rows i)) mate opp
    (coveredByThirteen size pos uniform ac un tags triple rule) rows
    (linearSeparation mark c same sgn 3)

#print axioms superSize
#print axioms superLabel
#print axioms thirteen
#print axioms coveredByThirteen
#print axioms weightedProtection

def oldRule (R : Fin 6 → Finset α) (H : Set (Finset α)) (A : Finset (Fin 6)) :=
  ∀ P ⊆ A, P.card = 2 → ∀ S ∈ H, ∃ z ∈ S, (A ∩ seen R z).card = 3 ∨
    A ∩ seen R z = P ∨ A ∩ seen R z = A \ P

theorem oldNeighbours (size : Fintype.card α = 2*k) (pos : 0 < k)
    (uniform : ∀ i, (R i).card = k) (ac : A.card = 4) (un : ∀ S ∈ H, S.card = k)
    (rule : oldRule R H A) : meets R H A := by
  apply neighbours size pos uniform ac un
  intro x y opp cp S hs
  obtain ⟨z,zs,h⟩ := rule (A ∩ seen R x) inter_subset_left cp _ hs
  refine ⟨z,zs,?_⟩
  rcases h with c|p|q
  · have card := card_sdiff_add_card_inter A (seen R z)
    obtain ⟨j,eq⟩ := card_eq_one.mp (show (A \ seen R z).card = 1 by omega)
    have complete (u : α) (uj : u ∈ R j) : covers R A u z := by
      intro i ia
      by_cases iz : z ∈ R i
      · exact .inr iz
      have m : i ∈ A \ seen R z := mem_sdiff.mpr ⟨ia,fun w => iz (seen_mem.mp w)⟩
      rw [eq,mem_singleton] at m
      exact .inl (m.symm ▸ uj)
    by_cases jy : y ∈ R j
    · exact .inr (complete y jy)
    exact .inl (complete x ((opp j).mpr jy))
  · right
    intro i ia
    by_cases h : y ∈ R i
    · exact .inl h
    have iz : i ∈ A ∩ seen R z := by
      rw [p]; exact mem_inter.mpr ⟨ia,seen_mem.mpr ((opp i).mpr h)⟩
    exact .inr (seen_mem.mp (mem_inter.mp iz).2)
  · left
    intro i ia
    by_cases h : x ∈ R i
    · exact .inl h
    have iz : i ∈ A ∩ seen R z := by
      rw [q]; exact mem_sdiff.mpr ⟨ia,fun b => h (seen_mem.mp (mem_inter.mp b).2)⟩
    exact .inr (seen_mem.mp (mem_inter.mp iz).2)

theorem originalProtection (size : Fintype.card α = 2*k) (pos : 0 < k)
    (uniform : ∀ i, (R i).card = k) (ac : A.card = 4)
    (un : ∀ S ∈ H, S.card = k) (rule : oldRule R H A)
    (mate : Equiv.Perm α) (opp : ∀ x, opposite R x (mate x))
    (M : Finset α) (block : ∀ t, 7 ∣ (M.filter fun z => seen R z = t).card)
    (mod7 : ∀ S ∈ H, (M ∩ S).card % 7 ≤ 1 ∧ ((M ∩ S).card % 7 = 0 → anchor R S))
    (rows : ∀ i, F i ∈ H) :
    ∃ x y, covers R A x y ∧ ∀ j, x ∈ F j ∨ y ∈ F j :=
  protection size pos (fun i => un _ (rows i)) mate opp
    (oldNeighbours size pos uniform ac un rule) rows (modularSeparation M block mod7 3 (by decide))

#print axioms oldNeighbours
#print axioms originalProtection
end Anchors
