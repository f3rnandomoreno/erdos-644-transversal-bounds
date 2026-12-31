import Pressure
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
The fixed-pair construction of Plasma AI, with their parameter denoted by m.
This module checks its basic set and transversal data. The fixed-pair
argument is in BarrierSix. The later consequences are proved separately.
-/
namespace PairBarrier
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {m : ℕ}

structure Data (α : Type*) [DecidableEq α] (m : ℕ) where
  pos : 0 < m
  X : Finset α
  Y : Finset α
  P : Finset α
  Q : Finset α
  xy : Disjoint X Y
  pq : Disjoint P Q
  sides : Disjoint (X ∪ Y) (P ∪ Q)
  cx : X.card = 9*m
  cy : Y.card = 9*m
  cp : P.card = m
  cq : Q.card = m

theorem data_exists (hm : 0 < m) : Nonempty (Data (Fin (20*m)) m) := by
  let W := (univ : Finset (Fin (20*m)))
  have wc : W.card = 20*m := by simp [W]
  obtain ⟨U,uw,cu⟩ := exists_subset_card_eq (s:=W) (n:=18*m) (by omega)
  obtain ⟨X,xu,cx⟩ := exists_subset_card_eq (s:=U) (n:=9*m) (by omega)
  have := card_sdiff_of_subset uw
  obtain ⟨P,pu,cp⟩ := exists_subset_card_eq (s:=W \ U) (n:=m) (by omega)
  have := card_sdiff_of_subset xu
  have := card_sdiff_of_subset pu
  refine ⟨⟨hm,X,U \ X,P,(W \ U) \ P,sdiff_disjoint.symm,sdiff_disjoint.symm,?_,
    cx,by omega,cp,by omega⟩⟩
  rw [union_sdiff_of_subset xu,union_sdiff_of_subset pu]
  exact sdiff_disjoint.symm

namespace Data
variable (M : Data α m) {F G Z : Finset α}

def swap : Data α m :=
  ⟨M.pos,M.Y,M.X,M.Q,M.P,M.xy.symm,M.pq.symm,by
    rw [union_comm M.Y M.X,union_comm M.Q M.P]
    exact M.sides,M.cy,M.cx,M.cq,M.cp⟩

def U := M.X ∪ M.Y
def A := M.X ∪ M.P
def B := M.Y ∪ M.Q
def W := M.A ∪ M.B
def Base (F : Finset α) := F ⊆ M.U ∧ F.card = 10*m
def family : Set (Finset α) := {F | F=M.A ∨ F=M.B ∨ M.Base F}

@[simp] theorem swap_A : M.swap.A = M.B := rfl
@[simp] theorem swap_B : M.swap.B = M.A := rfl
@[simp] theorem swap_U : M.swap.U = M.U := union_comm _ _
@[simp] theorem swap_base : M.swap.Base F ↔ M.Base F := by simp [Base]
@[simp] theorem swap_family : M.swap.family = M.family := by
  ext F
  simp only [family,Set.mem_ofPred_eq,swap_A,swap_B,swap_base]
  tauto

theorem cxp : Disjoint M.X M.P :=
  (M.sides.mono_left subset_union_left).mono_right subset_union_left

theorem cyq : Disjoint M.Y M.Q :=
  (M.sides.mono_left subset_union_right).mono_right subset_union_right

theorem sep : Disjoint M.A M.B := by
  unfold A B
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨M.xy,(M.sides.mono_left subset_union_left).mono_right subset_union_right⟩,
     disjoint_union_right.mpr ⟨((M.sides.mono_left subset_union_right).mono_right subset_union_left).symm,
       M.pq⟩⟩

@[simp] theorem ca : M.A.card = 10*m := by
  rw [A,card_union_of_disjoint M.cxp,M.cx,M.cp]
  omega

@[simp] theorem cb : M.B.card = 10*m := by
  rw [B,card_union_of_disjoint M.cyq,M.cy,M.cq]
  omega

@[simp] theorem cu : M.U.card = 18*m := by
  rw [U,card_union_of_disjoint M.xy,M.cx,M.cy]
  omega

@[simp] theorem cw : M.W.card = 20*m := by
  rw [W,card_union_of_disjoint M.sep,M.ca,M.cb]
  omega

theorem ap : M.A.Nonempty := card_pos.mp (by rw [M.ca]; have := M.pos; omega)
theorem bp : M.B.Nonempty := card_pos.mp (by rw [M.cb]; have := M.pos; omega)

theorem ne : M.A ≠ M.B := by
  intro h
  obtain ⟨x,p⟩ := M.ap
  exact disjoint_left.mp M.sep p (h ▸ p)

theorem au : M.U ∩ M.A = M.X := by
  have h : Disjoint M.U M.P := M.sides.mono_right subset_union_left
  rw [A,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp h,union_empty]
  exact inter_eq_right.mpr subset_union_left

theorem bu : M.U ∩ M.B = M.Y := by
  have h := M.swap.au
  rw [swap_U,swap_A] at h
  exact h

theorem memA : M.A ∈ M.family := Or.inl rfl
theorem memB : M.B ∈ M.family := Or.inr (Or.inl rfl)

theorem uniform (f : F ∈ M.family) : F.card = 10*m := by
  rcases f with rfl|rfl|p
  · exact M.ca
  · exact M.cb
  · exact p.2

theorem within (f : F ∈ M.family) : F ⊆ M.W := by
  rcases f with rfl|rfl|p
  · exact subset_union_left
  · exact subset_union_right
  · exact p.1.trans (union_subset_union subset_union_left subset_union_left)

theorem base_of (f : F ∈ M.family) (a : F ≠ M.A) (b : F ≠ M.B) : M.Base F :=
  (f.resolve_left a).resolve_left b

theorem big (f : F ∈ M.family) : 9*m ≤ (M.U ∩ F).card := by
  rcases f with rfl|rfl|p
  · rw [M.au,M.cx]
  · rw [M.bu,M.cy]
  · rw [inter_eq_right.mpr p.1,p.2]
    omega

theorem meet (f : M.Base F) (g : G ∈ M.family) : (F ∩ G).Nonempty := by
  have h := M.big g
  have p := card_union_add_card_inter F (M.U ∩ G)
  have q := card_le_card (show F ∪ (M.U ∩ G) ⊆ M.U from union_subset f.1 inter_subset_left)
  rw [M.cu] at q
  have := f.2
  have := M.pos
  have t := card_pos.mp (show 0 < (F ∩ (M.U ∩ G)).card by omega)
  exact t.mono (inter_subset_inter (Subset.refl _) inter_subset_right)

theorem choose (small : Z.card ≤ 8*m) : ∃ F, M.Base F ∧ Disjoint F Z := by
  have n := card_sdiff_add_card_inter M.U Z
  have e := card_le_card (show M.U ∩ Z ⊆ Z from inter_subset_right)
  rw [M.cu] at n
  obtain ⟨F,sub,c⟩ := exists_subset_card_eq (s:=M.U \ Z) (n:=10*m) (by omega)
  exact ⟨F,⟨sub.trans sdiff_subset,c⟩,sdiff_disjoint.mono_left sub⟩

theorem resistant : Resiste M.family (8*m+1) := by
  intro Z h
  obtain ⟨F,f,d⟩ := M.choose (Z:=Z) (by omega)
  exact ⟨F,Or.inr (Or.inr f),d⟩

theorem cover : ∃ Z : Finset α, Z.card = 8*m+1 ∧ ∀ F ∈ M.family, (F ∩ Z).Nonempty := by
  have := M.pos
  obtain ⟨S,sx,cs⟩ := exists_subset_card_eq (s:=M.X) (n:=4*m) (by rw [M.cx]; omega)
  obtain ⟨T,ty,ct⟩ := exists_subset_card_eq (s:=M.Y) (n:=4*m+1) (by rw [M.cy]; omega)
  have c : (S ∪ T).card = 8*m+1 := by
    rw [card_union_of_disjoint ((M.xy.mono_left sx).mono_right ty)]
    omega
  refine ⟨S ∪ T,c,?_⟩
  intro F f
  rcases f with rfl|rfl|p
  · obtain ⟨x,h⟩ := card_pos.mp (show S.card > 0 by omega)
    exact ⟨x,mem_inter.mpr ⟨mem_union_left _ (sx h),mem_union_left _ h⟩⟩
  · obtain ⟨x,h⟩ := card_pos.mp (show T.card > 0 by omega)
    exact ⟨x,mem_inter.mpr ⟨mem_union_left _ (ty h),mem_union_right _ h⟩⟩
  · have sub : F ∪ (S ∪ T) ⊆ M.U := union_subset p.1 (union_subset_union sx ty)
    have ld := card_le_card sub
    rw [M.cu] at ld
    have := card_union_add_card_inter F (S ∪ T)
    have := p.2
    exact card_pos.mp (by omega)

#print axioms resistant
#print axioms cover
end Data
#print axioms data_exists
end PairBarrier
