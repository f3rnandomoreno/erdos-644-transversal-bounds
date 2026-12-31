import DualProjection

open Finset
namespace FractionalDual.Law
variable {ι : Type*} [Fintype ι] (M : Law ι)

private theorem boundary {E I : Finset (Cut ι)} {p z : Vec ι}
    (pe : M.eqs E p) (bad : ¬ M.ok I p) (ze : M.eqs E z) (zi : M.ok I z)
    (better : M.dot p p ≤ M.dot z z) :
    ∃ j ∈ I, ∃ y : Vec ι, M.eqs E y ∧ M.ok I y ∧ M.dot j.1 y = j.2 ∧
      M.dot y y ≤ M.dot z z := by
  classical
  let B := I.filter (fun j => M.dot j.1 p < j.2)
  have ex : B.Nonempty := by
    unfold ok at bad
    push Not at bad
    obtain ⟨j,hj,h⟩ := bad
    exact ⟨j,mem_filter.mpr ⟨hj,h⟩⟩
  let gap := fun j : Cut ι => (M.dot j.1 z - j.2) / (M.dot j.1 z - M.dot j.1 p)
  obtain ⟨j,mj,small⟩ := exists_min_image B gap ex
  obtain ⟨ji, jp⟩ := mem_filter.mp mj
  have pos : 0 < M.dot j.1 z - M.dot j.1 p := by linarith only [jp,zi j ji]
  let r := gap j
  have rz : r * (M.dot j.1 z - M.dot j.1 p) = M.dot j.1 z - j.2 :=
    div_mul_cancel₀ _ pos.ne'
  have r0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr (zi j ji)) pos.le
  have r1 : r ≤ 1 := (div_le_iff₀ pos).mpr (by linarith only [jp])
  let y := step z r (step z 1 p)
  have interp : ∀ a, M.dot a y = M.dot a z - r * (M.dot a z - M.dot a p) := by
    intro a
    unfold y
    rw [M.right, M.right, one_mul]
  refine ⟨j,ji,y,?_,?_,?_,?_⟩
  · intro a ha
    rw [interp, ze a ha, pe a ha, sub_self, mul_zero, sub_zero]
  · intro a ha
    rw [interp]
    rcases le_or_gt a.2 (M.dot a.1 p) with h | h
    · have h1 := mul_nonneg (sub_nonneg.mpr r1) (sub_nonneg.mpr (zi a ha))
      have h2 := mul_nonneg r0 (sub_nonneg.mpr h)
      linarith only [h1,h2]
    have h1 : 0 < M.dot a.1 z - M.dot a.1 p := by linarith only [h,zi a ha]
    have m : r * (M.dot a.1 z - M.dot a.1 p) ≤ M.dot a.1 z - a.2 :=
      (le_div_iff₀ h1).mp (small a (mem_filter.mpr ⟨ha,h⟩))
    linarith only [m]
  · rw [interp, rz]
    ring
  have h1 := mul_nonneg r0 (sub_nonneg.mpr better)
  have h2 := mul_nonneg (mul_nonneg r0 (sub_nonneg.mpr r1)) (M.nn (step z 1 p))
  unfold y
  rw [M.square, M.right z z p, M.square]
  rw [M.square] at h2
  linarith only [h1,h2]

/-- Minimize a weighted square over finitely many rational equalities and
inequalities. If the affine projection fails a halfspace, a first boundary
point on any segment toward it is no worse than the starting point. -/
theorem minimize (E I : Finset (Cut ι)) (x : Vec ι) (xe : M.eqs E x) (xi : M.ok I x) :
    ∃ p : Vec ι, M.eqs E p ∧ M.ok I p ∧
      ∀ z, M.eqs E z → M.ok I z → M.dot p p ≤ M.dot z z := by
  classical
  induction I using Finset.strongInductionOn generalizing E x with
  | _ I ih =>
    obtain ⟨p,pe,low⟩ := M.affine E x xe
    by_cases pi : M.ok I p
    · exact ⟨p, pe, pi, fun z ze _ => low z ze⟩
    let B := I.filter (fun j => ∃ y, M.eqs E y ∧ M.ok I y ∧ M.dot j.1 y = j.2)
    have ex : B.Nonempty := by
      obtain ⟨j,ji,y,ye,yi,yj,_⟩ := M.boundary pe pi xe xi (low x xe)
      exact ⟨j,mem_filter.mpr ⟨ji,y,ye,yi,yj⟩⟩
    have sol : ∀ j ∈ B, ∃ w, M.eqs E w ∧ M.ok I w ∧
        ∀ y, M.eqs E y → M.ok I y → M.dot j.1 y = j.2 → M.dot w w ≤ M.dot y y := by
      intro j jb
      obtain ⟨ji,y,ye,yi,yj⟩ := mem_filter.mp jb
      have ep : M.eqs (insert j E) y := by
        intro a ha
        rcases mem_insert.mp ha with rfl | m
        · exact yj
        exact ye a m
      have ip : M.ok (I.erase j) y := fun a ha => yi a (mem_of_mem_erase ha)
      obtain ⟨w,we,wi,minw⟩ := ih (I.erase j) (erase_ssubset ji) (insert j E) y ep ip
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
    let w : Cut ι → Vec ι := fun j => if h : j ∈ B then (sol j h).choose else x
    have spec : ∀ j ∈ B, M.eqs E (w j) ∧ M.ok I (w j) ∧
        ∀ y, M.eqs E y → M.ok I y → M.dot j.1 y = j.2 → M.dot (w j) (w j) ≤ M.dot y y := by
      intro j hj
      unfold w
      rw [dite_eq_left hj]
      exact (sol j hj).choose_spec
    obtain ⟨j,jb,jm⟩ := exists_min_image B (fun a => M.dot (w a) (w a)) ex
    refine ⟨w j, (spec j jb).1, (spec j jb).2.1, ?_⟩
    intro z ze zi
    obtain ⟨a,ai,y,ye,yi,ya,bnd⟩ := M.boundary pe pi ze zi (low z ze)
    have ab : a ∈ B := mem_filter.mpr ⟨ai,y,ye,yi,ya⟩
    exact (jm a ab).trans (((spec a ab).2.2 y ye yi ya).trans bnd)

#print axioms minimize
end FractionalDual.Law
