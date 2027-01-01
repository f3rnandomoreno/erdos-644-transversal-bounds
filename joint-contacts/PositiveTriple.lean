import PositiveResistance

/-!
A self-intersecting family of double sets. Every prescribed original row
can occur first, even when the request is chosen afterwards.
-/
open Finset Cobertura Seis Amplitud TripleCharge
namespace Positive
variable {α : Type*} [DecidableEq α] {H G : Set (Finset α)}
variable {A B C D E F P L J Z W Q V U I X Y : Finset α} {k T t r q a b d m : ℕ} {R : Lista α}

def doublesOf (H : Set (Finset α)) (A : Finset α) : Set (Finset α) :=
  {P | A ∈ H ∧ ∃ B ∈ H, ∃ C ∈ H, Disjoint (A ∩ B) C ∧ P = doubles A B C}

def thin (H : Set (Finset α)) (k T : ℕ) (A : Finset α) : Set (Finset α) :=
  {P | P ∈ doublesOf H A ∧ P.card + T ≤ 2*k}

private theorem half (no : Disjoint (A ∩ B) C) (x : α) :
    ind A x + ind B x + ind C x ≤ 2 ∧
    (ind A x + ind B x + ind C x = 2 → x ∈ doubles A B C) := by
  have n := (disjoint_left.mp no) (a:=x)
  simp only [mem_inter,mem_union,doubles,ind] at n ⊢
  split_ifs <;> grind

/-- Two arbitrary empty-intersection triples give one admissible six-list. -/
theorem selfCross (mn : Minima H R) (hp : P ∈ doublesOf H A)
    (hq : Q ∈ doublesOf H D) : (quad R).card ≤ (P ∩ Q).card := by
  obtain ⟨ha,B,hb,C,hc,n,rfl⟩ := hp
  obtain ⟨hd,E,he,F,hf,m,rfl⟩ := hq
  have val (x : α) : (occ (lista A B C D E F) x).card ≤ 4 ∧
      ((occ (lista A B C D E F) x).card = 4 → x ∈ doubles A B C ∩ doubles D E F) := by
    obtain ⟨l,u⟩ := half n x
    obtain ⟨r,v⟩ := half m x
    rw [seisFilas,mem_inter]
    simp only [grado]
    exact ⟨by omega,fun e => ⟨u (by omega),v (by omega)⟩⟩
  have good : Corta H (lista A B C D E F) := by
    constructor
    · intro i
      unfold lista
      split <;> assumption
    exact fun x => (val x).1
  apply (mn.2 _ good).trans
  exact card_le_card fun x hx => (val x).2 (es_quad.mp hx)

theorem thinPair (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (ha : A ∈ H) (hb : B ∈ H) (far : (A ∩ B).card + T ≤ k)
    (miss : Disjoint (A ∩ B) Z) (cap : (A ∩ B).card + Z.card ≤ T) :
    ∃ C ∈ H, Disjoint (A ∩ B) C ∧ doubles A B C ∈ thin H k T A ∧ Disjoint (doubles A B C) Z := by
  obtain ⟨C,hc,avoid⟩ := hr ((A ∩ B) ∪ Z) ((card_union_le ..).trans_lt (by omega))
  obtain ⟨ic,zc⟩ := disjoint_union_left.mp avoid.symm
  have eq := mass (un _ ha) (un _ hb) (un _ hc) rfl
  have ab := card_union_add_card_inter A B
  rw [un _ ha,un _ hb] at ab
  have u := card_le_card (subset_union_left : A ∪ B ⊆ A ∪ B ∪ C)
  exact ⟨C,hc,ic,⟨⟨ha,B,hb,C,hc,ic,rfl⟩,by omega⟩,
    disjoint_union_left.mpr ⟨miss,zc.symm.mono_left inter_subset_right⟩⟩

theorem thinResistance (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (s : k+r ≤ 2*T) (ha : A ∈ H) : Resiste (thin H k T A) (r+1) := by
  intro Z zs
  obtain ⟨B,hb,ab,az⟩ := prioridad hr (inter_subset_left : A ∩ Z ⊆ A)
  rw [un _ ha] at ab
  have cz := card_le_card (inter_subset_right : A ∩ Z ⊆ Z)
  have miss : Disjoint (A ∩ B) Z := by
    apply disjoint_iff_inter_eq_empty.mpr
    rw [inter_assoc, inter_comm B, ← inter_assoc]
    exact card_eq_zero.mp (by omega)
  obtain ⟨C,_,_,hp,di⟩ := thinPair hr un ha hb (by omega) miss (by omega)
  exact ⟨_,hp,di⟩

theorem thinFloor (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (s : k+r ≤ 2*T) (mn : Minima H R)
    (pos : 0 < (quad R).card) (hp : P ∈ doublesOf H A) : r+(quad R).card ≤ P.card := by
  obtain ⟨Q,hq,pq,_⟩ := prioridad (thinResistance hr un tk s hp.1) (Subset.refl P)
  have := selfCross mn hp hq.1
  omega

#print axioms selfCross
#print axioms thinPair
#print axioms thinResistance
#print axioms thinFloor
end Positive
