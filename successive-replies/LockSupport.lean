import LockDensity
import Partners
import Triangle

/-!
The live side has bounded size and each reply pays for a large
trace there. Retain the joint dependence on the size of the cut.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Escape CrossTraces FocusBridge
variable {α : Type*} [DecidableEq α] {H M : Set (Finset α)}
variable {r s t n j b k T w : ℕ} {W F : Finset α} {K : Frame α}

theorem charge_eq (s t n : ℕ) : charge s t n = n*s+charge 0 1 n*t := by
  induction n with
  | zero => simp [charge]
  | succ n ih =>
    rw [charge,charge,ih,Nat.succ_mul,Nat.add_mul]
    simp only [Nat.add_zero,Nat.mul_one]
    omega

theorem loss_eq (b n : ℕ) : loss b n=loss 1 n*b := by
  induction n with
  | zero => simp [loss]
  | succ n ih =>
    rw [loss,loss,ih,charge_eq 0 b n,Nat.add_mul]
    simp

theorem supportBound (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : K.In H) (et : EmptyTriple K) :
    9*(live K).card + 5*T < 27*k := by
  obtain ⟨a,b,c,_⟩ := rows
  have tri := Contact.triangle hp hr un rank (le_refl (125*T)) a b c
  have ac : Disjoint (K.a ∩ K.c) (K.b ∩ K.c) := by
    apply disjoint_left.mpr
    intro x h g
    have e : x ∈ K.a ∩ K.b ∩ K.c := by simp only [mem_inter] at h g ⊢; tauto
    rw [show K.a ∩ K.b ∩ K.c = ∅ from et] at e
    exact notMem_empty x e
  have eq : (K.a ∪ K.b) ∩ K.c = K.a ∩ K.c ∪ K.b ∩ K.c := by
    ext x
    simp only [mem_inter,mem_union]
    tauto
  have h1 := card_union_add_card_inter K.a K.b
  have h2 := card_union_add_card_inter (K.a ∪ K.b) K.c
  rw [eq,card_union_of_disjoint ac] at h2
  have sub : live K ⊆ K.a ∪ K.b ∪ K.c := fun _ h => (live_mem.mp h).1
  have le := card_le_card sub
  have ka := un _ a
  have kb := un _ b
  have kc := un _ c
  dsimp only at tri
  rcases tri with h|h <;> omega

theorem pay (hp : P7 H) (hr : Resiste H (T+1))
    (rows : K.In H) (et : EmptyTriple K)
    (f : F ∈ H) (fz : Disjoint F (cut K K.d)) :
    2*T < 2*(F ∩ side K K.d).card + (cut K K.d).card := by
  have orig := (Partners.two_sided hp hr rows et (fourth K) f fz).1
  have := card_le_card (Partners.sub K K.d (F ∩ side K K.d))
  omega

theorem dense (hp : P7 H) (hr : Resiste H (T+1)) (rows : K.In H)
    (et : EmptyTriple K) (sub : M ⊆ H) (free : ∀ F ∈ M, Disjoint F (cut K K.d))
    (res : Resiste M (j+1)) (budget : r+charge s t n ≤ j)
    (mass : 2*(side K K.d \ W).card + loss b (n+1) <
      (n+1)*((2*T+2-(cut K K.d).card)/2-(side K K.d ∩ W).card)) :
    Game M (Heavy (side K K.d \ W) b) r s t := by
  apply density res _ budget mass
  intro F f
  have h := pay hp hr rows et (sub f) (free F f)
  have cut := card_sdiff_add_card_inter (F ∩ side K K.d) W
  have incl : F ∩ side K K.d ∩ W ⊆ side K K.d ∩ W :=
    inter_subset_inter inter_subset_right (Subset.refl _)
  have le := card_le_card incl
  have eq : (F ∩ side K K.d) \ W = F ∩ (side K K.d \ W) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [eq] at cut
  omega

theorem thirtyTwo (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : K.In H) (et : EmptyTriple K)
    (sub : M ⊆ H) (free : ∀ F ∈ M, Disjoint F (cut K K.d)) (res : Resiste M (j+1))
    (budget : r+31*s+465*t ≤ j)
    (space : 54*k + 126*(cut K K.d).card + 270*(side K K.d ∩ W).card + 44640*b ≤ 298*T) :
    Game M (Heavy (side K K.d \ W) b) r s t := by
  apply dense hp hr rows et sub free res (n:=31)
  · rw [charge_eq,show charge 0 1 31=465 by decide]
    omega
  have sup := supportBound hp hr un rank rows et
  have eq : (side K K.d).card + (cut K K.d).card=(live K).card :=
    card_sdiff_add_card_inter (live K) K.d
  have rest := card_sdiff_add_card_inter (side K K.d) W
  rw [loss_eq,show loss 1 (31+1)=4960 by decide]
  omega

theorem liveGame (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : K.In H) (et : EmptyTriple K)
    (small : (cut K K.d).card ≤ T)
    (sub : M ⊆ H) (free : ∀ F ∈ M, Disjoint F (cut K K.d)) (res : Resiste M (j+1))
    (budget : r+31*s+465*t ≤ j) (size : 4*W.card ≤ k) :
    Game M (Heavy (side K K.d \ W) (k/6000)) r s t := by
  have le : (side K K.d ∩ W).card ≤ W.card := card_le_card inter_subset_right
  exact thirtyTwo hp hr un rank rows et sub free res budget (by omega)

/-- The deletion W may be chosen after F. It only pays for the points
of the actual first live trace. All three rows remain in M. -/
def Flexible (M : Set (Finset α)) (L : Finset α) (w b s t : ℕ) :=
  {F | F ∈ M ∧ ∀ W : Finset α, (F ∩ L ∩ W).card ≤ w → Next M (Heavy (L \ W) b) s t F}

theorem adaptive (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : K.In H) (et : EmptyTriple K)
    (sub : M ⊆ H) (free : ∀ F ∈ M, Disjoint F (cut K K.d)) (res : Resiste M (j+1))
    (budget : r+31*s+465*t ≤ j)
    (space : 54*k + 126*(cut K K.d).card + 288*w + 44640*b ≤ 298*T) :
    Resiste (Flexible M (side K K.d) w b s t) (r+1) := by
  let L := side K K.d
  let h := (2*T+2-(cut K K.d).card)/2-w
  have room : r+charge s t 31 ≤ j := by
    rw [charge_eq,show charge 0 1 31=465 by decide]
    omega
  have mass : 2*L.card+loss b (31+1) < (31+1)*h := by
    have sup := supportBound hp hr un rank rows et
    have eq : L.card + (cut K K.d).card=(live K).card :=
      card_sdiff_add_card_inter (live K) K.d
    rw [loss_eq,show loss 1 (31+1)=4960 by decide]
    unfold h
    omega
  intro X x
  obtain ⟨F,⟨f,n⟩,d⟩ := capable res room mass X x
  refine ⟨F,⟨f,?_⟩,d⟩
  intro W small
  apply n (L \ W) sdiff_subset
  have h1 : 2*T < 2*(F ∩ L).card + (cut K K.d).card :=
    pay hp hr rows et (sub f) (free _ f)
  have cut := card_sdiff_add_card_inter (F ∩ L) W
  have eq : (F ∩ L) \ W = F ∩ (L \ W) := by
    ext x
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [eq] at cut
  change (F ∩ L ∩ W).card ≤ w at small
  unfold h
  omega

theorem locked (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (rows : K.In H) (et : EmptyTriple K)
    (small : (cut K K.d).card ≤ T)
    (sub : M ⊆ H) (free : ∀ F ∈ M, Disjoint F (cut K K.d)) (res : Resiste M (j+1))
    (budget : r+31*s+465*t ≤ j) :
    Resiste (Flexible M (side K K.d) (k/4) (k/15000) s t) (r+1) := by
  exact adaptive hp hr un rank rows et sub free res budget (by omega)

#print axioms supportBound
#print axioms dense
#print axioms liveGame
#print axioms adaptive
#print axioms locked
end Lock
