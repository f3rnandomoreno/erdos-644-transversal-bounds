import PriceGuard

/-!
Select the first generator before the extra veto. Choose its companion
with both cost estimates preserved for later tests. The estimates
hold for all subsequent opposite pairs and for all centre masks.
Research directed by Fernando Moreno Ruiz.
-/
namespace ContactPrice
open Finset Cobertura Seis Amplitud TripleCharge Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z : Finset α} {k T a b t d m e z r : ℕ} {R : Lista α}

variable {X Y : Finset α}

def Room (A I Z B : Finset α) (T a : ℕ) :=
  (guard A I Z).card+(A ∩ B).card+(extra A B Z).card+a ≤ T

def Row (H : Set (Finset α)) (A I Z B : Finset α) (T a : ℕ) :=
  B ∈ H ∧ Disjoint B (guard A I Z) ∧ Room A I Z B T a

theorem sufficient (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ha : A ∈ H) (tk : T ≤ k) (ia : I ⊆ A) (price : k+I.card+Z.card+a ≤ 2*T) :
    ∃ B, Row H A I Z B T a ∧ (A ∩ B).card ≤ k-T := by
  have inside : guard A I Z ⊆ A := union_subset ia inter_subset_left
  have cap := singleCap A A I Z
  obtain ⟨B,hb,bi,f⟩ := first hr inside (by omega)
  rw [un _ ha] at f
  have small := singleCap A B I Z
  exact ⟨B,⟨hb,bi,by unfold Room; omega⟩,f⟩

theorem nextRow (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ha : A ∈ H) (tk : T ≤ k) (ia : I ⊆ A) (price : k+I.card+Z.card+a ≤ 2*T)
    (row : Row H A I Z B T a) (x : (bill A B Z X).card ≤ a) :
    ∃ C, Safe H A I Z B C ∧ Disjoint (B ∩ C) X ∧
      (A ∩ C).card ≤ k-T+(extra A B Z).card+(bill A B Z X).card ∧
      Row H A I Z C T (a-(bill A B Z X).card) := by
  obtain ⟨hb,bi,room⟩ := row
  unfold Room at room
  have inside : guard A I Z ⊆ A := union_subset ia inter_subset_left
  have eq := billSum A B X Z
  unfold extra at eq
  have ee : ((B ∩ (Z ∪ X)) \ A).card = (extra A B Z).card+(bill A B Z X).card := eq
  obtain ⟨C,c,dz,small⟩ := companion (Z:=Z ∪ X) hr hb inside bi (by omega)
  obtain ⟨away,dx⟩ := disjoint_union_right.mp dz
  have sf : Safe H A I Z B C := ⟨c,away⟩
  have cap := safeCap sf
  rw [un _ ha] at small
  refine ⟨C,sf,dx,by omega,c.2.1,c.2.2.2.1,?_⟩
  unfold Room
  omega

theorem alternatives (hr : Resiste H (T+1)) (row : Row H A I Z B T a) :
    Resiste {C | Safe H A I Z B C} (a+1) := by
  obtain ⟨hb,bi,room⟩ := row
  unfold Room at room
  have res := fixFirst (A:=A) (t:=(extra A B Z).card+a) hr hb bi (by omega)
  intro X x
  obtain ⟨C,c,d⟩ := res (extra A B Z ∪ X) ((card_union_le ..).trans_lt (by omega))
  obtain ⟨away,cx⟩ := disjoint_union_right.mp d
  refine ⟨C,⟨c,?_⟩,cx⟩
  refine disjoint_left.mpr fun p hp pz => ?_
  obtain ⟨pb,pc⟩ := mem_inter.mp hp
  exact disjoint_left.mp away pc (mem_sdiff.mpr
    ⟨mem_inter.mpr ⟨pb,pz⟩,disjoint_left.mp c.2.2.2.2 hp⟩)

def Family (H : Set (Finset α)) (A I Z : Finset α) :=
  {P | ∃ B C, Safe H A I Z B C ∧ P = B ∩ C}

theorem supply (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ha : A ∈ H) (tk : T ≤ k) (ia : I ⊆ A) (price : k+I.card+Z.card+a ≤ 2*T) :
    Resiste (Family H A I Z) (a+1) := by
  obtain ⟨B,hb,_⟩ := sufficient hr un ha tk ia price
  intro X x
  obtain ⟨C,c,d⟩ := alternatives hr hb X x
  exact ⟨_,⟨B,C,c,rfl⟩,d.mono_left inter_subset_right⟩

#print axioms sufficient
#print axioms nextRow
#print axioms alternatives
#print axioms supply
end ContactPrice
