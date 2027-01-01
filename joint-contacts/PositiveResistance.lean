import PositivePrefix
import SharpPair

/-!
Resistance of short members of the second family. The third row is chosen
before the request. The two last rows can depend on the request.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D F Z L : Finset α} {k T r : ℕ} {R : Lista α}

def short (H : Set (Finset α)) (k T r : ℕ) : Set (Finset α) :=
  {L | L ∈ centres H ∧ L.card+r ≤ k+T}

def fixedFamily (H : Set (Finset α)) (k T r : ℕ) (A B C : Finset α) : Set (Finset α) :=
  {L | L ∈ short H k T r ∧ ∃ D ∈ H, extension H A B C D L ∧
    (L.card ≤ T ∨ L.card+T+(A ∪ B ∪ C ∪ D).card ≤ 4*k)}

theorem floorSize (hr : Resiste H (T+1)) (mn : Minima H R)
    (pos : 0 < (quad R).card) (hl : L ∈ centres H) : T+(quad R).card ≤ L.card := by
  obtain ⟨F,hf,lf,_⟩ := prioridad hr (Subset.refl L)
  have := cross mn hl hf
  omega

theorem fixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (s : 7*k+2*r+1 ≤ 10*T) (u : k+r ≤ 2*T)
    (ha : A∈H) (hb : B∈H) (far : (A ∩ B).card+T ≤ k) :
    ∃ C ∈ H, 3*k+r ≤ 2*T+(A ∪ B ∪ C).card ∧
       ∀ Z : Finset α, Disjoint (A ∩ B) Z → Z.card ≤ r →
         ∃ L ∈ fixedFamily H k T r A B C, Disjoint L Z := by
  obtain ⟨C,hc,width⟩ := SharpPair.wide hp hr un rank tk ha hb far
  have ab := card_union_add_card_inter A B
  have ka := un _ ha
  have kb := un _ hb
  have mass := card_sdiff_add_card C (A ∪ B)
  rw [union_comm C] at mass
  have wide : 3*k+r ≤ 2*T+(A ∪ B ∪ C).card := by omega
  refine ⟨C,hc,wide,?_⟩
  intro Z di zs
  have ub := card_le_card (inter_subset_left : A ∩ B ∩ C ⊆ A ∩ B)
  have ub' := card_le_card (inter_subset_right : doubles A B C ∩ Z ⊆ Z)
  have ub'' := card_le_card (inter_subset_left : Z ∩ (A ∪ B ∪ C) ⊆ Z)
  obtain ⟨D,hd,L,hl,ext,miss,size⟩ := buildPrefix hr un ha hb hc
    (di.mono_left inter_subset_left) (by omega) (by omega)
  have sub := card_le_card (subset_union_left : A ∪ B ∪ C ⊆ A ∪ B ∪ C ∪ D)
  refine ⟨L,⟨⟨hl,?_⟩,D,hd,ext,size⟩,miss⟩
  omega

theorem resistance (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (s : 7*k+2*r+1 ≤ 10*T) (u : k+r ≤ 2*T) :
    Resiste (short H k T r) (r+1) := by
  intro Z zs
  obtain ⟨A,ha,az⟩ := hr Z (by omega)
  obtain ⟨B,hb,ab,_⟩ := prioridad hr (Subset.refl A)
  rw [un _ ha] at ab
  obtain ⟨C,_,_,ready⟩ := fixed hp hr un rank tk s u ha hb (by omega)
  obtain ⟨L,hL,miss⟩ := ready Z (az.mono_left inter_subset_left) (by omega)
  exact ⟨L,hL.1,miss⟩

/-- For every prescribed original row F, the same three rows A B C
work for all requests in F. A can be chosen to be any row far from F. -/
theorem anchored (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (s : 7*k+2*r+1 ≤ 10*T) (u : k+r ≤ 2*T)
    (ha : A ∈ H) (fa : (F ∩ A).card ≤ T) :
    ∃ B ∈ H, (A ∩ B).card + T ≤ k ∧ Disjoint (A ∩ B) F ∧
      ∃ C ∈ H, 3*k+r ≤ 2*T+(A ∪ B ∪ C).card ∧
        ∀ Z : Finset α, Z ⊆ F → Z.card ≤ r →
          ∃ L ∈ fixedFamily H k T r A B C, Disjoint L Z := by
  obtain ⟨B,hb,ab,fb⟩ := prioridad hr (inter_subset_right : F ∩ A ⊆ A)
  rw [un _ ha] at ab
  have miss : Disjoint (A ∩ B) F := by
    apply disjoint_iff_inter_eq_empty.mpr
    rw [inter_comm,← inter_assoc]
    exact card_eq_zero.mp (by omega)
  obtain ⟨C,hc,wide,ready⟩ := fixed hp hr un rank tk s u ha hb (by omega)
  exact ⟨B,hb,by omega,miss,C,hc,wide,fun Z zf zs => ready Z (miss.mono_right zf) zs⟩

#print axioms floorSize
#print axioms fixed
#print axioms resistance
#print axioms anchored
end Positive
