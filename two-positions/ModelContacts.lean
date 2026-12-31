import BarrierReader
import CommonBridge

/-!
Contacts on a universe of at most twice the rank. Every pair of
replies to the common veto intersects in at least its size. At a
three-quarter veto the entire class has large load and no six-list
can have maximum degree four. No seven-row assumption is used.
Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier
open Cobertura Seis Finset
open Contact (avoiding excess)
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {W D S : Finset α} {k T s : ℕ} {R : Lista α}

theorem large_excess (bound : W.card ≤ 2*k) (un : ∀ F ∈ H, F.card=k)
    (within : ∀ F ∈ H, F ⊆ W) (sw : S⊆W)
    (rows : ∀ i, R i ∈ avoiding H S) (i : Idx) :
    5*S.card ≤ 2*k+excess R i := by
  have rank (j : Idx) := un (R j) (rows j).1
  have sum := Contact.local_row rank i
  rw [← add_sum_erase _ (Contact.ct R i) (mem_univ i)] at sum
  have same : Contact.ct R i i=k := by simp [Contact.ct,rank]
  have low := sum_le_sum (s:=univ.erase i) (f:=fun _ => S.card)
    (g:=fun j => Contact.ct R i j) (fun j _ =>
      (charges bound un within (rows i).1 (rows j).1 sw (F:=R i) (G:=R j)
        (rows i) (rows j)).1)
  rw [sum_const,Nat.nsmul_eq_mul,card_erase_of_mem (mem_univ i),seis] at low
  omega

theorem uncapped (bound : W.card ≤ 2*k) (un : ∀ F ∈ H, F.card=k)
    (within : ∀ F ∈ H, F ⊆ W) (sw : S⊆W)
    (wide : 3*k < 5*S.card) (rows : ∀ i, R i ∈ avoiding H S) :
    ∃ x, 4 < (occ R x).card := by
  by_contra! h
  have p := large_excess bound un within sw rows 0
  have lo := sum_le_sum (s:=R 0) (f:=fun x => (occ R x).card-3)
    (g:=fun _ => 1) (fun x _ => by have := h x; omega)
  rw [sum_const,Nat.nsmul_eq_mul,un _ (rows 0).1] at lo
  unfold excess at p
  omega

theorem support_contacts (bound : W.card ≤ 2*k) (un : ∀ F ∈ H, F.card=k)
    (within : ∀ F ∈ H, F ⊆ W) (hr : Resiste H (T+1)) (pos : 0<k)
    (budget : 3*k≤4*T) (high : T≤k) (sw : S⊆W) (size : S.card=(3*k+3)/4) :
    CommonBridge.Contacts H S k T ((4*T-3*k)/4) ∧
    ∀ R : Lista α, (∀ i, R i ∈ avoiding H S) → k < 5*Contact.AllRows.load R := by
  have edges (F : Finset α) (f : F ∈ avoiding H S) (G : Finset α)
      (g : G ∈ avoiding H S) : 5*T < 9*(F ∩ G).card := by
    have := (charges bound un within f.1 g.1 sw (F:=F) (G:=G) f g).1
    omega
  constructor
  · refine ⟨avoiding H S,fun _ p => p,?_,edges,?_⟩
    · exact residual hr (by omega)
    intro R rows
    constructor
    · intro i
      have := large_excess bound un within sw rows i
      omega
    intro cap
    obtain ⟨x,hx⟩ := uncapped bound un within sw (by omega) rows
    exact (not_lt_of_ge (cap x) hx).elim
  intro R rows
  have p := large_excess bound un within sw rows 0
  have h : excess R 0 ≤ Contact.AllRows.load R :=
    single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ 0)
  omega

namespace Data
variable (M : Data α s)

theorem contacts (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (d : D∈M.family) (sd : S⊆D) (size : S.card = (3*(10*s)+3)/4) :
    CommonBridge.Contacts M.family S (10*s) T ((4*T-3*(10*s))/4) ∧
    ∀ R : Lista α, (∀ i, R i ∈ Contact.avoiding M.family S) →
      10*s < 5*Contact.AllRows.load R := by
  have := M.pos
  exact support_contacts (W:=M.W) (by rw [M.cw]; omega) (fun _ f => M.uniform f)
    (fun _ f => M.within f) (fun _ h => M.resistant _ (by omega))
    (by omega) (by omega) (by omega) (sd.trans (M.within d)) size

#print axioms contacts
end Data
#print axioms large_excess
#print axioms uncapped
#print axioms support_contacts
end PairBarrier
