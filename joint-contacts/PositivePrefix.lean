import PositiveFamily

/-!
Prescribe a set Z to miss the degree-three points of a five-row prefix.
Only the points of Z already in the first three rows are charged.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E X K P Z : Finset α} {k T r : ℕ}

def extension (H : Set (Finset α)) (A B C D L : Finset α) : Prop :=
  ∃ E ∈ H, (∀ x, five A B C D E x ≤ 3) ∧ (∀ x, x ∈ L ↔ five A B C D E x = 3)

private theorem first (hr : Resiste H (T+1)) (px : P ⊆ X) (kp : K ⊆ P)
    (budget : K.card+(P ∩ Z).card ≤ T)
    (room : K.card+P.card+(Z ∩ X).card ≤ 2*T) :
    ∃ D ∈ H, Disjoint D K ∧ Disjoint D (P ∩ Z) ∧
      ((K ∪ (P ∩ D)) ∪ ((P ∪ (D ∩ X)) ∩ Z)).card ≤ T := by
  let U := K ∪ (P ∩ Z)
  let V := P ∪ (Z ∩ X)
  have incl : U ⊆ V := union_subset (kp.trans subset_union_left)
    (inter_subset_left.trans subset_union_left)
  obtain ⟨D,hd,dv,du⟩ := prioridad hr incl
  have us : U.card ≤ T := (card_union_le ..).trans budget
  have ud : Disjoint U D := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨dk,dz⟩ := disjoint_union_right.mp ud.symm
  have sub : (K ∪ (P ∩ D)) ∪ ((P ∪ (D ∩ X)) ∩ Z) ⊆ U ∪ (V ∩ D) := by
    intro x h
    simp only [U,V,mem_union,mem_inter] at h ⊢
    tauto
  have ix : P ∩ (Z ∩ X) = P ∩ Z := by
    ext x
    have := @px x
    simp only [mem_inter]
    tauto
  have pay := card_union_add_card_inter P (Z ∩ X)
  rw [ix] at pay
  have cap := card_union_le K (P ∩ Z)
  refine ⟨D,hd,dk,dz,(card_le_card sub).trans ((card_union_le ..).trans ?_)⟩
  unfold U V at *
  omega

set_option maxHeartbeats 1300000 in
private theorem finalPrefix (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (hd : D ∈ H) (he : E ∈ H)
    (kx : K = A ∩ B ∩ C) (px : P = doubles A B C) (xx : X = A ∪ B ∪ C)
    (kz : Disjoint K Z) (dk : Disjoint D K) (dz : Disjoint D (P ∩ Z))
    (avoid : Disjoint E ((K ∪ (P ∩ D)) ∪ ((P ∪ (D ∩ X)) ∩ Z))) :
    let L := (K ∪ (P ∩ D)) ∪ ((P ∪ (D ∩ X)) ∩ E)
    L ∈ centres H ∧ extension H A B C D L ∧ Disjoint L Z := by
  have data (x : α) : five A B C D E x ≤ 3 ∧
      (x ∈ (K ∪ (P ∩ D)) ∪ ((P ∪ (D ∩ X)) ∩ E) ↔ five A B C D E x = 3) := by
    have no := (disjoint_left.mp dk) (a:=x)
    have esc := (disjoint_left.mp avoid) (a:=x)
    simp only [kx,px,xx,doubles,five,grado,ind,mem_union,mem_inter] at no esc ⊢
    clear * - no esc
    split_ifs <;> grind
  refine ⟨⟨A,ha,B,hb,C,hc,D,hd,E,he,fun x => (data x).1,fun x => (data x).2⟩,
    ⟨E,he,fun x => (data x).1,fun x => (data x).2⟩,?_⟩
  apply disjoint_left.mpr
  intro x hx hz
  have de := (disjoint_left.mp avoid) (a:=x)
  have kd := (disjoint_left.mp kz) (a:=x)
  have dd := (disjoint_left.mp dz) (a:=x)
  simp only [mem_union,mem_inter] at de dd hx
  tauto

/-- Two more replies give a short member of the second family disjoint
from the request. The size of the union with the fourth reply is retained. -/
theorem buildPrefix (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card = k)
    (ha : A ∈ H) (hb : B ∈ H) (hc : C ∈ H)
    (kz : Disjoint (A ∩ B ∩ C) Z)
    (budget : (A ∩ B ∩ C).card + (doubles A B C ∩ Z).card ≤ T)
    (room : 3*k+(Z ∩ (A ∪ B ∪ C)).card ≤ 2*T+(A ∪ B ∪ C).card) :
    ∃ D ∈ H, ∃ L ∈ centres H, extension H A B C D L ∧ Disjoint L Z ∧
      (L.card ≤ T ∨ L.card+T+(A ∪ B ∪ C ∪ D).card ≤ 4*k) := by
  let K := A ∩ B ∩ C
  let P := doubles A B C
  let X := A ∪ B ∪ C
  have kp : K ⊆ P := inter_subset_left.trans subset_union_left
  have px : P ⊆ X := union_subset (inter_subset_left.trans (subset_union_left.trans subset_union_left))
    (inter_subset_right.trans subset_union_right)
  have cnt : P.card + X.card + K.card = 3*k := mass (un _ ha) (un _ hb) (un _ hc) rfl
  change 3*k + (Z ∩ X).card ≤ 2*T+X.card at room
  obtain ⟨D,hd,dk,dz,cap⟩ := first hr px kp budget (by omega)
  let N := K ∪ (P ∩ D)
  let M := P ∪ (D ∩ X)
  let W := N ∪ (M ∩ Z)
  have nm : N ⊆ M := union_subset (kp.trans subset_union_left) (inter_subset_left.trans subset_union_left)
  have wm : W ⊆ M := union_subset nm inter_subset_left
  obtain ⟨E,he,em,ew⟩ := prioridad hr wm
  change W.card ≤ T at cap
  have avoid : Disjoint E W := (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega : (W ∩ E).card = 0))).symm
  let L := N ∪ (M ∩ E)
  have pass : L ∈ centres H ∧ extension H A B C D L ∧ Disjoint L Z :=
    finalPrefix ha hb hc hd he rfl rfl rfl kz dk dz avoid
  refine ⟨D,hd,L,pass.1,pass.2.1,pass.2.2,?_⟩
  have ncap : N.card ≤ W.card := card_le_card subset_union_left
  have count : N.card + M.card + (X ∪ D).card ≤ 4*k := by
    have ix : P ∩ (D ∩ X) = P ∩ D := by
      ext x
      have := @px x
      simp only [mem_inter]
      tauto
    have me := card_union_add_card_inter P (D ∩ X)
    rw [ix] at me
    have extc := card_union_add_card_inter X D
    rw [inter_comm X D,un _ hd] at extc
    have nc := card_union_le K (P ∩ D)
    unfold N M
    omega
  have lc : L.card ≤ N.card+(M ∩ E).card := card_union_le ..
  change L.card ≤ T ∨ L.card+T+(X ∪ D).card ≤ 4*k
  omega

#print axioms buildPrefix
end Positive
