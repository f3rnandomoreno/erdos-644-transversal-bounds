import DualNear

/-!
A finite rational linear minimum for systems of subset-sum constraints.
The boundary induction is adapted from the quadratic proof in DualMinimum.
-/
open Finset
namespace FractionalDual.TraceLP
variable {ι : Type*} [Fintype ι]

abbrev Row (ι : Type*) := Finset ι × ℚ

def val (A : Finset ι) (x : Vec ι) := ∑ i ∈ A, x i
def eqs (E : Finset (Row ι)) (x : Vec ι) := ∀ j ∈ E, val j.1 x = j.2
def ok (I : Finset (Row ι)) (x : Vec ι) := ∀ j ∈ I, j.2 ≤ val j.1 x

omit [Fintype ι] in
theorem right (A : Finset ι) (x y : Vec ι) (t : ℚ) :
    val A (step x t y) = val A x - t * val A y := by
  unfold val step
  rw [sum_sub_distrib,mul_sum]

private theorem boundary {E I : Finset (Row ι)} {p z : Vec ι}
    (pe : eqs E p) (bad : ¬ ok I p) (ze : eqs E z) (zi : ok I z)
    (better : val univ p ≤ val univ z) :
    ∃ j ∈ I, ∃ y : Vec ι, eqs E y ∧ ok I y ∧ val j.1 y = j.2 ∧
      val univ y ≤ val univ z := by
  classical
  let B := I.filter (fun j => val j.1 p < j.2)
  have ex : B.Nonempty := by
    unfold ok at bad
    push Not at bad
    obtain ⟨j,hj,h⟩ := bad
    exact ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
  let gap := fun j : Row ι => (val j.1 z - j.2) / (val j.1 z - val j.1 p)
  obtain ⟨j,mj,small⟩ := exists_min_image B gap ex
  obtain ⟨ji, jp⟩ := mem_filter.mp mj
  have pos : 0 < val j.1 z - val j.1 p := by linarith only [jp,zi j ji]
  let r := gap j
  have rz : r * (val j.1 z - val j.1 p) = val j.1 z - j.2 :=
    div_mul_cancel₀ _ pos.ne'
  have r0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (zi j ji)) pos.le
  have r1 : r ≤ 1 := (div_le_iff₀ pos).mpr (by linarith only [jp])
  let y := step z r (step z 1 p)
  have interp : ∀ a, val a y = val a z - r * (val a z - val a p) := by
    intro a
    unfold y
    rw [right, right, one_mul]
  refine ⟨j,ji,y,?_,?_,?_,?_⟩
  · intro a ha
    rw [interp, ze a ha, pe a ha, sub_self, mul_zero, sub_zero]
  · intro a ha
    rw [interp]
    rcases le_or_gt a.2 (val a.1 p) with h | h
    · have h1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr (zi a ha))
      have h2 := mul_nonneg r0 (sub_nonneg.mpr h)
      linarith only [h1,h2]
    have h1 : 0 < val a.1 z - val a.1 p := by linarith only [h,zi a ha]
    have m : r * (val a.1 z - val a.1 p) ≤ val a.1 z - a.2 :=
      (le_div_iff₀ h1).mp (small a (mem_filter.mpr ⟨ha,h⟩))
    linarith only [m]
  · rw [interp, rz]
    ring
  have h1 := mul_nonneg r0 (sub_nonneg.mpr better)
  rw [interp]
  linarith only [h1]

/-- Minimize a nonnegative linear sum on a nonempty rational feasible set. -/
theorem minimize (E I : Finset (Row ι)) (x : Vec ι) (xe : eqs E x) (xi : ok I x)
    (bound : ∀ z, eqs E z → ok I z → 0 ≤ val univ z) :
    ∃ p : Vec ι, eqs E p ∧ ok I p ∧
      ∀ z, eqs E z → ok I z → val univ p ≤ val univ z := by
  classical
  induction I using Finset.strongInductionOn generalizing E x with
  | _ I ih =>
    by_cases minx : ∀ y, eqs E y → ok I y → val univ x ≤ val univ y
    · exact ⟨x,xe,xi,minx⟩
    push Not at minx
    obtain ⟨v,ve,_,vx⟩ := minx
    let r := (val univ x+1)/(val univ x-val univ v)
    let p := step x r (step x 1 v)
    have pe : eqs E p := by
      intro a ha
      unfold p
      rw [right,right,one_mul,xe a ha,ve a ha,sub_self,mul_zero,sub_zero]
    have neg : val univ p = -1 := by
      have q : r * (val univ x-val univ v) = val univ x+1 :=
        div_mul_cancel₀ _ (sub_pos.mpr vx).ne'
      unfold p
      rw [right,right,one_mul,q]
      ring
    have pi : ¬ ok I p := fun h => by linarith only [neg,bound p pe h]
    have low : ∀ z, eqs E z → ok I z → val univ p ≤ val univ z :=
      fun z ze zi => by linarith only [neg,bound z ze zi]
    let B := I.filter (fun j => ∃ y, eqs E y ∧ ok I y ∧ val j.1 y = j.2)
    have ex : B.Nonempty := by
      obtain ⟨j,ji,y,ye,yi,yj,_⟩ := boundary pe pi xe xi (low x xe xi)
      exact ⟨j,mem_filter.mpr ⟨ji,y,ye,yi,yj⟩⟩
    have sol : ∀ j ∈ B, ∃ w, eqs E w ∧ ok I w ∧
        ∀ y, eqs E y → ok I y → val j.1 y = j.2 → val univ w ≤ val univ y := by
      intro j jb
      obtain ⟨ji,y,ye,yi,yj⟩ := mem_filter.mp jb
      have ep : eqs (insert j E) y := by
        intro a ha
        rcases mem_insert.mp ha with rfl | m
        · exact yj
        exact ye a m
      have ip : ok (I.erase j) y := fun a ha => yi a (mem_of_mem_erase ha)
      have newBound : ∀ z, eqs (insert j E) z → ok (I.erase j) z → 0 ≤ val univ z := by
        intro z ze zi
        apply bound z (fun a ha => ze a (mem_insert_of_mem ha))
        intro a ha
        by_cases h : a = j
        · subst a
          exact (ze j (mem_insert_self ..)).ge
        exact zi a (mem_erase.mpr ⟨h,ha⟩)
      obtain ⟨w,we,wi,minw⟩ := ih (I.erase j) (erase_ssubset ji) (insert j E) y ep ip newBound
      refine ⟨w, fun a ha => we a (mem_insert_of_mem ha), ?_, ?_⟩
      · intro a ha
        by_cases h : a = j
        · subst a
          exact (we j (mem_insert_self ..)).ge
        exact wi a (mem_erase.mpr ⟨h,ha⟩)
      intro z ze zi zj
      apply minw z _ (fun a ha => zi a (mem_of_mem_erase ha))
      intro a ha
      rcases mem_insert.mp ha with rfl | m
      · exact zj
      exact ze a m
    let w : Row ι → Vec ι := fun j => if h : j ∈ B then (sol j h).choose else x
    have spec : ∀ j ∈ B, eqs E (w j) ∧ ok I (w j) ∧
        ∀ y, eqs E y → ok I y → val j.1 y = j.2 → val univ (w j) ≤ val univ y := by
      intro j hj
      unfold w
      rw [dite_eq_left hj]
      exact (sol j hj).choose_spec
    obtain ⟨j,jb,jm⟩ := exists_min_image B (fun a => val univ (w a)) ex
    refine ⟨w j, (spec j jb).1, (spec j jb).2.1, ?_⟩
    intro z ze zi
    obtain ⟨a,ai,y,ye,yi,ya,bnd⟩ := boundary pe pi ze zi (low z ze zi)
    have ab : a ∈ B := mem_filter.mpr ⟨ai,y,ye,yi,ya⟩
    exact (jm a ab).trans (((spec a ab).2.2 y ye yi ya).trans bnd)


def covers (T : Finset (Finset ι)) (x : Vec ι) :=
  (∀ i, 0 ≤ x i) ∧ ∀ A ∈ T, 1 ≤ val A x

theorem least (T : Finset (Finset ι)) (x : Vec ι) (cov : covers T x) :
    ∃ y : Vec ι, covers T y ∧ ∀ z, covers T z → val univ y ≤ val univ z := by
  classical
  let I : Finset (Row ι) := (univ.image fun i : ι => ({i},(0:ℚ))) ∪
    (T.image fun a => (a,(1:ℚ)))
  have iff (y : Vec ι) : ok I y ↔ covers T y := by
    constructor
    · intro h
      constructor
      · intro i
        have a : (({i}:Finset ι),(0:ℚ)) ∈ I :=
          mem_union_left _ (mem_image_of_mem _ (mem_univ i))
        simpa [val] using h _ a
      intro A ha
      exact h (A,1) (mem_union_right _ (mem_image_of_mem _ ha))
    intro h j hj
    rcases mem_union.mp hj with a|a
    · obtain ⟨i,_,rfl⟩ := mem_image.mp a
      simpa [val] using h.1 i
    obtain ⟨A,hA,rfl⟩ := mem_image.mp a
    exact h.2 A hA
  have empty (z : Vec ι) : eqs ∅ z := by simp [eqs]
  have bd : ∀ z, eqs ∅ z → ok I z → 0 ≤ val univ z :=
    fun z _ h => sum_nonneg (fun i _ => ((iff z).mp h).1 i)
  obtain ⟨y,_,good,small⟩ := minimize ∅ I x (empty x) ((iff x).mpr cov) bd
  exact ⟨y,(iff y).mp good, fun z h => small z (empty z) ((iff z).mpr h)⟩

#print axioms minimize
#print axioms least
end FractionalDual.TraceLP
