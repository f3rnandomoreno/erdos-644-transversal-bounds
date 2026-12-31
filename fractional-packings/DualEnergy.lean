import DualEmpirical

/-!
Quantitative approximation and the exact energy bound for any finite
rational law. The empirical comparison uses a single list for all laws
and needs no optimization or compactness on a real simplex.
-/
open Finset Cobertura
namespace FractionalDual.Lists
variable {ι α : Type*} [Fintype ι] [DecidableEq α] {m k N : ℕ} {H : Set (Finset α)}
variable {F : Fin N → Finset α}

theorem stability (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m) (hn : 0 < N) :
    ∃ F : Fin N → Finset α, (∀ i, F i ∈ H) ∧
      ∀ (M : Law ι) (G : ι → Finset α), (∀ i, G i ∈ H) →
      ∀ S : Finset α, (∀ i, G i ⊆ S) → (∀ j, F j ⊆ S) →
      (∑ a ∈ S, (M.prob G a - (simpleLaw hn).prob F a)^2) + (250*(m:ℚ)+1)/248 ≤
        M.energy G + 2*k/N := by
  obtain ⟨F,mem,h⟩ := localMinimum hp hr hm size rank hn
  refine ⟨F,mem,?_⟩
  intro M G g S sg sf
  have lower := M.avg_lb (fun i => (h (G i) (g i)).1)
  have upper := M.avg_lb (fun i => (h (G i) (g i)).2)
  rw [M.avg_add, M.avg_const] at lower upper
  rw [M.distance (simpleLaw hn) G F S sg sf]
  rw [mul_div_assoc]
  linarith only [lower,upper]

theorem energyBound (hp : P7 H) (hr : Resiste H (3*m+1))
    (hm : 0 < m) (size : ∀ F ∈ H, F.card ≤ k) (rank : k ≤ 4*m)
    (M : Law ι) (G : ι → Finset α) (g : ∀ i, G i ∈ H) :
    250*(m:ℚ)+1 ≤ 248*M.energy G := by
  by_contra! p
  let d := (250*(m:ℚ)+1)/248 - M.energy G
  have pos : 0 < d := by unfold d; linarith only [p]
  have low : (1:ℚ) ≤ d.num := by
    exact_mod_cast (show 1 ≤ d.num from Rat.num_pos.mpr pos)
  let N := (2*k+1)*d.den
  have hn : 0 < N := Nat.mul_pos (Nat.succ_pos _) d.den_pos
  obtain ⟨F,_,h⟩ := stability (ι:=ι) hp hr hm size rank hn
  let S := (univ.biUnion G) ∪ (univ.biUnion F)
  have lower := h M G g S
    (fun i => (subset_biUnion_of_mem G (mem_univ i)).trans subset_union_left)
    (fun j => (subset_biUnion_of_mem F (mem_univ j)).trans subset_union_right)
  have sq : 0 ≤ ∑ a ∈ S, (M.prob G a - (simpleLaw hn).prob F a)^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  have le : d ≤ (2:ℚ)*k/N := by unfold d; linarith only [lower,sq]
  have mul := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp le
  have eq : d*(N:ℚ) = (2*(k:ℚ)+1)*d.num := by
    unfold N
    push_cast
    rw [mul_left_comm, d.mul_den_eq_num]
  have k0 : 0 ≤ (k:ℚ) := Nat.cast_nonneg k
  linarith only [mul,eq,low,mul_le_mul_of_nonneg_left low k0]

#print axioms stability
#print axioms energyBound
end FractionalDual.Lists
