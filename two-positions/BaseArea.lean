import TrimArea

/-!
Two base rows whose union is the full base cannot serve together
in a failure. The omitted rectangles are charged for each missing
point of the common part. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ} (M : Data α m)
variable {P Q R F G H T : Finset α} {J : Finset (Finset α)}

private theorem separate (join : F ∪ G = M.U) (E : Finset α) :
    ((M.U \ F) \ E).card + ((M.U \ G) \ E).card + ((F ∩ G) \ E).card =
      (M.U \ E).card := by
  have pq : Disjoint ((M.U \ F) \ E) ((M.U \ G) \ E) := by
    refine disjoint_left.mpr ?_
    intro x h g
    obtain ⟨xu,nf⟩ := mem_sdiff.mp (mem_sdiff.mp h).1
    have ng := (mem_sdiff.mp (mem_sdiff.mp g).1).2
    rw [← join] at xu
    exact (mem_union.mp xu).elim nf ng
  have rest : Disjoint (((M.U \ F) \ E) ∪ ((M.U \ G) \ E)) ((F ∩ G) \ E) := by
    refine disjoint_left.mpr ?_
    intro x h q
    obtain ⟨xf,xg⟩ := mem_inter.mp (mem_sdiff.mp q).1
    rcases mem_union.mp h with l|r
    · exact (mem_sdiff.mp (mem_sdiff.mp l).1).2 xf
    exact (mem_sdiff.mp (mem_sdiff.mp r).1).2 xg
  rw [← card_union_of_disjoint pq,← card_union_of_disjoint rest]
  congr 1
  ext x
  rw [← join]
  simp only [mem_sdiff,mem_union,mem_inter]
  tauto

private theorem area_numeric {a b c : ℕ} (size : a+b+c=8*m) (small : c≤2*m) :
    4*(a*b)+14*m*c ≤ 64*m*m := by
  have sq : (a+b+c)*(a+b+c) = (8*m)*(8*m) := by rw [size]
  have add := congrArg (fun z => z*c) size
  have sub := Nat.mul_le_mul_right c small
  nlinarith [sq_nonneg ((a:ℤ)-b)]

private theorem area_one (join : F ∪ G = M.U) (sz : (F ∩ G).card=2*m) (h : M.Base H) :
    4*(((M.U \ F) \ H) ×ˢ ((M.U \ G) \ H)).card + 14*m*((F ∩ G) \ H).card ≤
      64*m*m := by
  rw [card_product]
  have split := M.separate join H
  rw [M.omitted h] at split
  exact area_numeric split ((card_le_card sdiff_subset).trans sz.le)

/-- Double counting the points of the chosen block omitted by each row. -/
private theorem missing_total (J : Finset (Finset α)) (R : Finset α) :
    (∑ x ∈ R, (index J x).card) = ∑ H ∈ J, (R \ H).card := by
  unfold index
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro H _
  rw [← card_filter]
  have e : R.filter (fun x => x ∉ H) = R \ H := by ext; simp
  rw [e]

/-- Every point of the common part needs at least two further omissions.
On T it needs three, since each point of U is then a candidate partner. -/
private theorem total_lower (rows : ∀ H ∈ J, M.Base H) (tu : T ⊆ M.U)
    (wide : 8*m < T.card)
    (miss : ∀ x∈R, ∀ y∈M.U, x∈T ∨ y∈T → ∃ H∈J, x∉H ∧ y∉H) :
    2*R.card+(R ∩ T).card ≤ ∑ H ∈ J, (R \ H).card := by
  have require (x : α) (xr : x∈R) (V : Finset α) (vu : V ⊆ M.U)
      (good : ∀ y ∈ V, x∈T ∨ y∈T) : V.card ≤ (index J x).card * (8*m) := by
    have sub : V ⊆ (index J x).biUnion (fun H => M.U \ H) := by
      intro y h
      obtain ⟨H,j,nx,ny⟩ := miss x xr y (vu h) (good y h)
      exact mem_biUnion.mpr ⟨H,mem_filter.mpr ⟨j,nx⟩,mem_sdiff.mpr ⟨vu h,ny⟩⟩
    have all := (card_le_card sub).trans card_biUnion_le
    have eq := sum_const_nat (s:=index J x) (m:=8*m) (f:=fun H => (M.U \ H).card)
      (fun H h => M.omitted (rows H (mem_filter.mp h).1))
    exact all.trans eq.le
  have each (x : α) (h : x ∈ R) :
      2+(if x∈T then 1 else 0) ≤ (index J x).card := by
    by_cases xt : x ∈ T
    · have l := require x h M.U (Subset.refl _) (fun _ _ => .inl xt)
      rw [M.cu] at l
      rw [ite_eq_left xt]
      by_contra! no
      have := l.trans (Nat.mul_le_mul_right _ (show (index J x).card≤2 by omega))
      have := M.pos
      omega
    have l := require x h T tu (fun _ p => .inr p)
    rw [ite_eq_right xt]
    by_contra! no
    have := l.trans (Nat.mul_le_mul_right _ (show (index J x).card≤1 by omega))
    omega
  have le := sum_le_sum (s:=R) each
  have eq : R.filter (fun x => x∈T) = R ∩ T := by ext; simp
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,← card_filter,eq,missing_total] at le
  omega

private theorem area_end {a b r d l : ℕ} (pos : 0<m) (small : r≤2*m)
    (choice : (a+b=0 ∧ r=2*m ∧ l≤5) ∨ (a+b=7*m+r ∧ l≤4))
    (market : 64*m*m ≤ a*b+d)
    (charge : 4*d + 14*m*(4*m+r) ≤ l*(64*m*m)) : False := by
  have mp := Nat.mul_pos pos pos
  rcases choice with ⟨empty,e,lim⟩ | ⟨sz,lim⟩
  · have := charge.trans (Nat.mul_le_mul_right _ lim)
    rw [show a=0 by omega,zero_mul,zero_add] at market
    rw [e] at this
    nlinarith
  have := charge.trans (Nat.mul_le_mul_right _ lim)
  have sq : (a+b)*(a+b) = (7*m+r)*(7*m+r) := by rw [sz]
  have cap := Nat.mul_le_mul small small
  nlinarith [sq_nonneg ((a:ℤ)-b)]


/-- With five extra base rows we need no anchor. With four we can
require one endpoint in any prescribed nine-tenths of a rank in U. -/
theorem complementary_cover (f : M.Base F) (g : M.Base G) (join : F ∪ G = M.U)
    (rows : ∀ H ∈ J, M.Base H) (tu : T ⊆ M.U)
    (choice : (T=M.U ∧ J.card≤5) ∨ (T.card=9*m ∧ J.card≤4)) :
    ∃ x y, (x∈T ∨ y∈T) ∧ (x∈F ∨ y∈F) ∧ (x∈G ∨ y∈G) ∧
      ∀ H∈J, x∈H ∨ y∈H := by
  let P := M.U \ F
  let Q := M.U \ G
  let R := F ∩ G
  let rect := fun H : Finset α => (P \ H) ×ˢ (Q \ H)
  have cp : P.card=8*m := M.omitted f
  have cq : Q.card=8*m := M.omitted g
  have cr : R.card=2*m := by
    have := card_union_add_card_inter F G
    rw [join,M.cu,f.2,g.2] at this
    unfold R
    omega
  have pos := M.pos
  have wide : 8*m < T.card := by
    rcases choice with ⟨eq,_⟩|⟨size,_⟩
    · rw [eq,M.cu]
      omega
    omega
  by_contra no
  have miss (x y : α) (t : x∈T ∨ y∈T) (p : x∈F ∨ y∈F) (q : x∈G ∨ y∈G) :
      ∃ H ∈ J, x∉H ∧ y∉H := by
    have bad : ¬ ∀ H∈J, x∈H ∨ y∈H := fun h => no ⟨x,y,t,p,q,h⟩
    push Not at bad
    exact bad
  have need := M.total_lower (R:=R) rows tu wide (fun x xr y _ t =>
    miss x y t (.inl (mem_inter.mp xr).1) (.inl (mem_inter.mp xr).2))
  rw [cr,show 2*(2*m)=4*m by omega] at need
  have capacity (H : Finset α) (h : H∈J) :
      4*(rect H).card + 14*m*(R \ H).card ≤ 64*m*m :=
    M.area_one join cr (rows H h)
  have costs := sum_le_sum (s:=J) capacity
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,Nat.nsmul_eq_mul] at costs
  have charge : 4*(∑ H ∈ J, (rect H).card) + 14*m*(4*m+(R ∩ T).card) ≤
      J.card*(64*m*m) :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ need) _).trans costs
  have covers : P ×ˢ Q ⊆ rect T ∪ J.biUnion rect := by
    rintro ⟨x,y⟩ h
    obtain ⟨xp,yq⟩ := mem_product.mp h
    by_cases xy : x∈T ∨ y∈T
    · have xg := (mem_union.mp (show x∈F ∪ G by rw [join]; exact (mem_sdiff.mp xp).1)).resolve_left
        (mem_sdiff.mp xp).2
      have yf := (mem_union.mp (show y∈F ∪ G by rw [join]; exact (mem_sdiff.mp yq).1)).resolve_right
        (mem_sdiff.mp yq).2
      obtain ⟨H,j,nx,ny⟩ := miss x y xy (.inr yf) (.inl xg)
      exact mem_union_right _ (mem_biUnion.mpr ⟨H,j,mem_product.mpr
        ⟨mem_sdiff.mpr ⟨xp,nx⟩,mem_sdiff.mpr ⟨yq,ny⟩⟩⟩)
    exact mem_union_left _ (mem_product.mpr
      ⟨mem_sdiff.mpr ⟨xp,fun p => xy (.inl p)⟩,mem_sdiff.mpr ⟨yq,fun q => xy (.inr q)⟩⟩)
  have union : (J.biUnion rect).card ≤ ∑ H ∈ J, (rect H).card := card_biUnion_le
  have count := ((card_le_card covers).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left union _)
  rw [card_product,cp,cq] at count
  have whole : 8*m*(8*m)=64*m*m := by nlinarith
  have rt : (rect T).card=(P \ T).card*(Q \ T).card := card_product _ _
  rw [whole,rt] at count
  have maxr := (card_le_card (show R ∩ T ⊆ R from inter_subset_left)).trans cr.le
  refine area_end pos maxr ?_ count charge
  have sep : (P \ T).card+(Q \ T).card+(R \ T).card=(M.U \ T).card := M.separate join T
  have rest := card_sdiff_add_card_inter R T
  rw [card_sdiff_of_subset tu,M.cu] at sep
  rcases choice with ⟨eq,lim⟩|⟨size,lim⟩
  · have size : T.card=18*m := by rw [eq,M.cu]
    exact .inl ⟨by omega,by omega,lim⟩
  exact .inr ⟨by omega,lim⟩

#print axioms complementary_cover
end PairBarrier.Data
