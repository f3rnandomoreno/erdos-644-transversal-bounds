import BarrierReader

/-!
Restrict the fixed-pair model of Plasma AI by retaining exactly the
rows meeting a chosen set of size T₀+1 in the base. Choosing this set
after the two one-position witnesses fixes the exact transversal number
and preserves both failures. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {m T₀ : ℕ} (M : Data α m)
variable {Z F V : Finset α}

def trim (Z : Finset α) : Set (Finset α) :=
  {F | F ∈ M.family ∧ (F ∩ Z).Nonempty}

def Witness (Z F : Finset α) : Prop :=
  ∃ J : Finset (Finset α), J.card=6 ∧ (∀ G ∈ J, M.Base G ∧ G ∈ M.trim Z) ∧
    (insert F J).card=7 ∧ ¬ Covered (insert F J)

structure Good (Z : Finset α) (T₀ : ℕ) : Prop where
  core : Z ⊆ M.U
  size : Z.card=T₀+1
  left : M.A ∈ M.trim Z
  right : M.B ∈ M.trim Z
  resist : Resiste (M.trim Z) (T₀+1)
  fail : ¬ P7 (M.trim Z)
  minimum : Minima (M.trim Z) M.referenceList ∧
    (quad M.referenceList).card=0 ∧ load M.referenceList=0
  oneL : M.Witness Z M.A
  oneR : M.Witness Z M.B

/-- A base reply containing any small prescribed block can also be
made to meet the trimming set. -/
theorem trim_choose (core : Z ⊆ M.U) (size : Z.card=T₀+1) (high : T₀≤8*m)
    (small : V.card ≤ T₀) {P : Finset α} (pv : P ⊆ M.U \ V) (cp : P.card<10*m) :
    ∃ B, M.Base B ∧ B ∈ M.trim Z ∧ P ⊆ B ∧ Disjoint B V := by
  obtain ⟨x,xz,xv⟩ := exists_mem_notMem_of_card_lt_card (show V.card<Z.card by omega)
  have su : insert x P ⊆ M.U \ V := insert_subset (mem_sdiff.mpr ⟨core xz,xv⟩) pv
  have cap := card_sdiff_add_card_inter M.U V
  rw [M.cu] at cap
  have := card_le_card (show M.U ∩ V ⊆ V from inter_subset_right)
  have := card_insert_le x P
  obtain ⟨B,h,b,c⟩ := exists_subsuperset_card_eq (n:=10*m) su (by omega) (by omega)
  have bs : M.Base B := ⟨b.trans sdiff_subset,c⟩
  have hit : (B ∩ Z).Nonempty := ⟨x,mem_inter.mpr ⟨h (mem_insert_self _ _),xz⟩⟩
  exact ⟨B,bs,⟨Or.inr (Or.inr bs),hit⟩,fun _ p => h (mem_insert_of_mem p),
    sdiff_disjoint.mono_left b⟩

theorem trim_resistant (core : Z ⊆ M.U) (size : Z.card=T₀+1) (high : T₀≤8*m) :
    Resiste (M.trim Z) (T₀+1) := by
  intro V small
  have := M.pos
  obtain ⟨B,_,b,_,d⟩ := M.trim_choose core size high (V:=V) (by omega)
    (P:=∅) (empty_subset _) (by simp; omega)
  exact ⟨B,b,d⟩

theorem trim_minimum (left : M.A ∈ M.trim Z) (right : M.B ∈ M.trim Z) :
    Minima (M.trim Z) M.referenceList ∧
      (quad M.referenceList).card=0 ∧ load M.referenceList=0 := by
  obtain ⟨mn,z,l⟩ := M.zero_minimum
  refine ⟨⟨⟨?_,mn.1.2⟩,fun _ _ => z.le.trans (Nat.zero_le _)⟩,z,l⟩
  intro i
  fin_cases i <;> first | exact left | exact right

private theorem hit_rows {L : Finset (Finset α)}
    (rows : ∀ F ∈ L, F ∈ M.family) :
    ∃ P ⊆ M.U, P.card≤L.card ∧ ∀ F ∈ L, (F ∩ P).Nonempty := by
  have work (F : ↥L) : ∃ x, x ∈ M.U ∧ x ∈ F.val := by
    have := M.big (rows F.val F.property)
    have := M.pos
    obtain ⟨x,xp⟩ := card_pos.mp (show 0<(M.U ∩ F.val).card by omega)
    exact ⟨x,mem_inter.mp xp⟩
  choose p u h using work
  refine ⟨L.attach.image p,?_,card_image_le.trans card_attach.le,?_⟩
  · intro x xp
    obtain ⟨F,_,rfl⟩ := mem_image.mp xp
    exact u F
  intro F f
  let G : ↥L := ⟨F,f⟩
  exact ⟨p G,mem_inter.mpr ⟨h G,mem_image.mpr ⟨G,mem_attach _ _,rfl⟩⟩⟩

theorem trim_fail (f : F ∈ M.trim Z) (w : M.Witness Z F) : ¬ P7 (M.trim Z) := by
  intro p
  obtain ⟨J,_,a,size,no⟩ := w
  apply no
  apply p _ _ size.le
  intro G g
  rcases mem_insert.mp g with rfl|u
  · exact f
  exact (a G u).2

/-- The two witnesses require at most fourteen marked core points. -/
theorem trim_exists (low : 13 ≤ T₀) (high : T₀ ≤ 8*m) : ∃ Z, M.Good Z T₀ := by
  obtain ⟨L,l,bl,nl,fl⟩ := M.one_A
  obtain ⟨R,r,br,nr,fr⟩ := M.one_B
  let N := insert M.A L ∪ insert M.B R
  have rows (F : Finset α) (p : F ∈ N) : F ∈ M.family := by
    simp only [N,mem_union,mem_insert] at p
    rcases p with (rfl|v)|(rfl|v)
    · exact M.memA
    · exact Or.inr (Or.inr (bl F v))
    · exact M.memB
    · exact Or.inr (Or.inr (br F v))
  obtain ⟨P,pu,cp,hit⟩ := M.hit_rows rows
  have upper : N.card≤14 := (card_union_le _ _).trans (by omega)
  obtain ⟨Z,pz,zu,cz⟩ := exists_subsuperset_card_eq (n:=T₀+1) pu (by omega)
    (by rw [M.cu]; omega)
  have keep (F : Finset α) (f : F ∈ N) : F ∈ M.trim Z :=
    ⟨rows F f,(hit F f).mono (inter_subset_inter (Subset.refl _) pz)⟩
  have a := keep M.A (mem_union_left _ (mem_insert_self _ _))
  have b := keep M.B (mem_union_right _ (mem_insert_self _ _))
  have left : M.Witness Z M.A :=
    ⟨L,l,fun F f => ⟨bl F f,keep F (mem_union_left _ (mem_insert_of_mem f))⟩,nl,fl⟩
  have right : M.Witness Z M.B :=
    ⟨R,r,fun F f => ⟨br F f,keep F (mem_union_right _ (mem_insert_of_mem f))⟩,nr,fr⟩
  exact ⟨Z,zu,cz,a,b,M.trim_resistant zu cz high,M.trim_fail a left,
    M.trim_minimum a b,left,right⟩

theorem good_exists (margin : 3*(10*m)+2 ≤ 4*T₀) (small : 3*T₀ < 23*m) :
    ∃ Z, M.Good Z T₀ :=
  M.trim_exists (by omega) (by omega)

#print axioms trim_choose
#print axioms trim_resistant
#print axioms trim_minimum
#print axioms trim_fail
#print axioms trim_exists
#print axioms good_exists
end PairBarrier.Data
