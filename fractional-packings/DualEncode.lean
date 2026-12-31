import DualLinear
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.EquivFin

/-!
Only finitely many systems of traces are possible on a bounded number
of coordinates. Minimize over those admitting a lift back to H.
-/
open Finset
namespace FractionalDual.TraceLP
variable {α ι : Type*} [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {H : Set (Finset α)}

def supported (H : Set (Finset α)) (c : ℚ) : Prop :=
  ∃ (Y : Finset α) (w : α → ℚ), (∀ a, 0 ≤ w a) ∧ (∀ a ∉ Y, w a = 0) ∧
    (∀ A ∈ H, 1 ≤ ∑ a ∈ A, w a) ∧ (∑ a ∈ Y, w a) ≤ c

def lifts (H : Set (Finset α)) (T : Finset (Finset ι)) : Prop :=
  ∀ y, covers T y → supported H (val univ y)

theorem encode (S : Finset α) (w : α → ℚ) (e : S ↪ ι) (dummy : ι)
    (nn : ∀ a, 0 ≤ w a) (off : ∀ a ∉ S, w a = 0)
    (hit : ∀ A ∈ H, 1 ≤ ∑ a ∈ A, w a) :
    ∃ (T : Finset (Finset ι)) (x : Vec ι), lifts H T ∧ covers T x ∧
      val univ x = ∑ a ∈ S, w a := by
  classical
  let f : α → ι := fun a => if h : a ∈ S then e ⟨a,h⟩ else dummy
  have inj : Set.InjOn f ↑S := by
    intro a ha b hb eq
    change a ∈ S at ha
    change b ∈ S at hb
    unfold f at eq
    rw [dite_eq_left ha,dite_eq_left hb] at eq
    exact congrArg Subtype.val (e.injective eq)
  let row : Finset α → Finset ι := fun A => (A ∩ S).image f
  let T := univ.filter (fun B : Finset ι => ∃ A ∈ H, row A = B)
  have readRow (A : Finset α) (y : Vec ι) :
      val (row A) y = ∑ a ∈ A ∩ S, y (f a) := by
    unfold val row
    exact sum_image (fun _ ha _ hb => inj (mem_inter.mp ha).2 (mem_inter.mp hb).2)
  let x : Vec ι := Function.extend e (fun a => w a.val) (fun _ => 0)
  have evalOn (a : α) (ha : a ∈ S) : x (f a) = w a := by
    unfold f x
    rw [dite_eq_left ha,e.injective.extend_apply]
  have evalOff (i : ι) (hi : i ∉ S.image f) : x i = 0 := by
    apply Function.extend_apply'
    rintro ⟨a,rfl⟩
    apply hi
    refine mem_image.mpr ⟨a.val,a.property,?_⟩
    unfold f
    rw [dite_eq_left a.property]
  refine ⟨T,x,?_,⟨?_,?_⟩,?_⟩
  · intro y good
    let u : α → ℚ := fun a => if a ∈ S then y (f a) else 0
    refine ⟨S,u,fun a => by unfold u; split <;> first | exact good.1 _ | exact le_rfl,
      fun a ha => ite_eq_right ha,?_,?_⟩
    · intro A ha
      have j : row A ∈ T := mem_filter.mpr ⟨mem_univ _,A,ha,rfl⟩
      have g := good.2 _ j
      rw [readRow] at g
      apply g.trans
      have eq : (∑ a ∈ A ∩ S, y (f a)) = ∑ a ∈ A ∩ S, u a :=
        sum_congr rfl (fun a h => (ite_eq_left (mem_inter.mp h).2).symm)
      rw [eq]
      exact le_of_eq (sum_subset inter_subset_left (fun a ha h =>
        ite_eq_right (fun s => h (mem_inter.mpr ⟨ha,s⟩))))
    have eq : (∑ a ∈ S, u a) = ∑ i ∈ S.image f, y i := by
      rw [sum_image inj]
      exact sum_congr rfl (fun _ h => ite_eq_left h)
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => good.1 i)
  · intro i
    by_cases h : i ∈ S.image f
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      rw [evalOn a ha]
      exact nn a
    rw [evalOff i h]
  · intro B hb
    obtain ⟨A,ha,rfl⟩ := (mem_filter.mp hb).2
    rw [readRow]
    have eq : (∑ a ∈ A ∩ S, x (f a)) = ∑ a ∈ A ∩ S, w a :=
      sum_congr rfl (fun a h => evalOn a (mem_inter.mp h).2)
    rw [eq,sum_subset inter_subset_left (fun a ha h =>
      off a (fun s => h (mem_inter.mpr ⟨ha,s⟩)))]
    exact hit A ha
  have eq : (∑ i ∈ S.image f, x i) = val univ x :=
    sum_subset (subset_univ _) (fun i _ hi => evalOff i hi)
  rw [← eq, sum_image inj]
  exact sum_congr rfl evalOn

omit [DecidableEq α] in
/-- The nonempty collection of liftable finite systems has a least
cost, with a cover of H of at most this cost. -/
theorem finiteMinimum (first : ∃ (T : Finset (Finset ι)) (x : Vec ι), lifts H T ∧ covers T x) :
    ∃ c : ℚ, supported H c ∧
      ∀ (T : Finset (Finset ι)) (x : Vec ι), lifts H T → covers T x → c ≤ val univ x := by
  classical
  let B := univ.filter (fun T : Finset (Finset ι) => lifts H T ∧ ∃ x, covers T x)
  obtain ⟨T0,x0,lt0,h0⟩ := first
  have ex : B.Nonempty := ⟨T0,mem_filter.mpr ⟨mem_univ _,lt0,x0,h0⟩⟩
  have sol : ∀ T ∈ B, ∃ y, covers T y ∧
      ∀ z, covers T z → val univ y ≤ val univ z := by
    intro T ht
    obtain ⟨x,hx⟩ := (mem_filter.mp ht).2.2
    exact least T x hx
  let p := fun T => if h : T ∈ B then (sol T h).choose else x0
  have spec : ∀ T ∈ B, covers T (p T) ∧ ∀ z, covers T z → val univ (p T) ≤ val univ z := by
    intro T ht
    unfold p
    rw [dite_eq_left ht]
    exact (sol T ht).choose_spec
  obtain ⟨T,ht,low⟩ := exists_min_image B (fun U => val univ (p U)) ex
  refine ⟨val univ (p T),(mem_filter.mp ht).2.1 _ (spec T ht).1,?_⟩
  intro U x lu hx
  have hu : U ∈ B := mem_filter.mpr ⟨mem_univ _,lu,x,hx⟩
  exact (low U hu).trans ((spec U hu).2 x hx)

#print axioms encode
#print axioms finiteMinimum
end FractionalDual.TraceLP
