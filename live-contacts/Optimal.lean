import Cluster

/-!
A veto chosen as a function of T for the two classes in Cluster.
The six-row bounds apply to every list in the selected class. The
existence of a list of maximum degree four in it is not asserted.
Research directed by Fernando Moreno Ruiz.
-/
namespace Contact.Cluster
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {R : Lista α} {A X : Finset α}
variable {k T : ℕ} {H K : Set (Finset α)}

/-- Split after any veto in the distinguished row leaving b points
with 27b ≤ 10T. The contact threshold then holds in both alternatives. -/
theorem narrow (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (ra : A ∈ H) (xa : X ⊆ A)
    (cost : X.card ≤ T) (width : 27*(k-X.card) ≤ 10*T) :
    ∃ K ⊆ avoiding H X, Resiste K ((T-X.card)/2+1) ∧
      ∀ B ∈ K, ∀ C ∈ K, 5*T < 9*(B ∩ C).card := by
  obtain ⟨K,sub,res,pairwise⟩ := partition hp hr un rank ra xa cost (by omega)
  refine ⟨K,sub,res,?_⟩
  intro B b C c
  have := pairwise B b C c
  omega

/-- Keep the integral rounding in each of the five contacts before
summing. This also applies when positions of the list coincide. -/
theorem each_position (un : ∀ i, (R i).card = k)
    (edges : ∀ B ∈ K, ∀ C ∈ K, 5*T < 9*(B ∩ C).card) (rows : ∀ i, R i ∈ K)
    (i : Idx) :
    5*(5*T/9+1) ≤ 2*k+excess R i ∧ 25*T < 18*k+9*excess R i := by
  have sum := local_row un i
  rw [← add_sum_erase _ (ct R i) (mem_univ i)] at sum
  have self : ct R i i = k := by simp [ct,un]
  have size : ((univ : Finset Idx).erase i).card = 5 := by
    rw [card_erase_of_mem (mem_univ i)]
    decide
  have charge := sum_le_sum (s:=univ.erase i) (f:=fun _ => 5*T/9+1)
    (g:=fun j => ct R i j) (fun j _ => by
      have := edges _ (rows i) _ (rows j)
      unfold ct
      omega)
  rw [sum_const,Nat.nsmul_eq_mul,size] at charge
  omega

/-- The factor 4 below comes from the actual degree cap. No global
minimum enters this bound on the number of degree-four points. -/
theorem capped_list (un : ∀ i, (R i).card = k)
    (edges : ∀ B ∈ K, ∀ C ∈ K, 5*T < 9*(B ∩ C).card) (rows : ∀ i, R i ∈ K)
    (cap : ∀ x, (occ R x).card ≤ 4) :
    15*(5*T/9+1) ≤ 6*k+2*(quad R).card ∧ 25*T < 18*k+6*(quad R).card := by
  have total := sum_le_sum (s:=univ) (f:=fun _ : Idx => 5*(5*T/9+1))
    (g:=fun i => 2*k+excess R i) (fun i _ => (each_position un edges rows i).1)
  rw [sum_const,Nat.nsmul_eq_mul,seis,sum_add_distrib,sum_const,Nat.nsmul_eq_mul,seis] at total
  have capeq := AllRows.load_quad cap
  unfold AllRows.load at capeq
  omega

/-- In particular, resistance exceeds (37T-27k)/54. The threshold
holds at every A and for every prescribed veto of the indicated size. -/
theorem optimal_at (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (ra : A ∈ H) (xa : X ⊆ A)
    (size : X.card = k-10*T/27) :
    ∃ K ⊆ avoiding H X, Resiste K ((37*T-27*k)/54+1) ∧
      (∀ B ∈ K, ∀ C ∈ K, 5*T < 9*(B ∩ C).card) ∧
      ∀ R : Lista α, (∀ i, R i ∈ K) →
        (∀ i, 25*T < 18*k+9*excess R i) ∧
        ((∀ x, (occ R x).card ≤ 4) → 25*T < 18*k+6*(quad R).card) := by
  obtain ⟨K,sub,res,contacts⟩ := narrow hp hr un rank ra xa (by omega) (by omega)
  refine ⟨K,sub,fun Y h => res Y (by omega),contacts,?_⟩
  intro R rows
  have rk (i : Idx) := un _ (sub (rows i)).1
  exact ⟨fun i => (each_position rk contacts rows i).2,
    fun cap => (capped_list rk contacts rows cap).2⟩

theorem optimal (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (ra : A ∈ H) :
    ∃ X ⊆ A, X.card = k-10*T/27 ∧
      ∃ K ⊆ avoiding H X, Resiste K ((37*T-27*k)/54+1) ∧
        (∀ B ∈ K, ∀ C ∈ K, 5*T < 9*(B ∩ C).card) ∧
        ∀ R : Lista α, (∀ i, R i ∈ K) →
          (∀ i, 25*T < 18*k+9*excess R i) ∧
          ((∀ x, (occ R x).card ≤ 4) → 25*T < 18*k+6*(quad R).card) := by
  obtain ⟨X,xa,cx⟩ := exists_subset_card_eq (s:=A) (n:=k-10*T/27)
    (by rw [un _ ra]; omega)
  exact ⟨X,xa,cx,optimal_at hp hr un rank tk ra xa cx⟩

#print axioms narrow
#print axioms each_position
#print axioms capped_list
#print axioms optimal_at
#print axioms optimal
end Contact.Cluster
