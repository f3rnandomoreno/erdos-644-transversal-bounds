import MinimumPair

/-!
Projected payment for every prescribed distant pair. The initial veto
inside A either gives the desired payments itself or produces a fourth
row for the two protected cuts. The same final veto admits the contact
subclass. Research directed by Fernando Moreno Ruiz.
-/
namespace PairAll
open Finset Cobertura CrossTraces PairPayment PairBranch SplitVetos
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B D F G X Z : Finset α} {k T r : ℕ}

def threshold (k T : ℕ) := (2*T-k)/3

/-- An eligible fourth row. For small overlap the second contact
restriction is not required. -/
def Eligible (A B D : Finset α) (k T r : ℕ) :=
  (D ∩ (A ∪ B)).card + r ≤ T ∧
  ((A ∩ B).card ≤ threshold k T ∨ (D ∩ B).card + threshold k T ≤ T)

/-- Only points with real partners are used in this branch. -/
theorem protected_pair (hp : P7 H) (hr : Resiste H (T+1))
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (budget : 9*r+5*k ≤ 7*T)
    (a : A∈H) (b : B∈H) (d : D∈H) (ka : A.card=k) (kd : D.card=k)
    (far : (A ∩ B).card+T ≤ k)
    (px : A ∩ B ⊆ X) (xa : X ⊆ A) (cx : X.card+r=T)
    (dx : Disjoint D X) (good : Eligible A B D k T r)
    (block : D ∩ (A ∪ B) ⊆ Z) (zd : Z ⊆ D) (cz : Z.card+r=T)
    (f : F ∈ Replies H Z) (g : G ∈ Replies H Z) :
    2*T < k+3*(paid A B Z F G).card ∧ Hits H (Z ∪ paid A B Z F G) := by
  have abd := disjoint_iff_inter_eq_empty.mp (dx.mono_right px).symm
  obtain ⟨hit,coarse⟩ := PairPayment.pair hp hr a b d f.1 g.1 abd zd block f.2 g.2
    (by omega) (by omega)
  refine ⟨?_,hit⟩
  have da : D ∩ A ⊆ A \ X := by
    intro x h
    obtain ⟨xd,ax⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨ax,disjoint_left.mp dx xd⟩
  have bound := card_le_card da
  have size := card_sdiff_add_card_eq_card xa
  have right := good.2
  unfold threshold at right
  by_contra! no
  have first : (paid A B Z F G).card + (D ∩ A).card ≤ T := by omega
  have second : (paid A B Z F G).card + (D ∩ B).card ≤ T := by omega
  have both := MinimumPair.both hp hr a b d f.1 g.1 abd zd block f.2 g.2 hit first second
  omega

/-- A common support, after the veto is removed, bounds the sum
of two trace sizes in terms of their intersection. -/
private theorem traces (xz : X ⊆ A ∪ B) (fx : Disjoint F X) (gx : Disjoint G X) :
    (F ∩ (A ∪ B)).card + (G ∩ (A ∪ B)).card + X.card ≤
      (A ∪ B).card + (share A B F G).card := by
  have sub : (F ∩ (A ∪ B)) ∪ (G ∩ (A ∪ B)) ⊆ (A ∪ B) \ X := by
    intro x h
    rcases mem_union.mp h with u|u
    · exact mem_sdiff.mpr ⟨(mem_inter.mp u).2,disjoint_left.mp fx (mem_inter.mp u).1⟩
    exact mem_sdiff.mpr ⟨(mem_inter.mp u).2,disjoint_left.mp gx (mem_inter.mp u).1⟩
  have c := card_le_card sub
  have r := card_sdiff_add_card_eq_card xz
  have u := card_union_add_card_inter (F ∩ (A ∪ B)) (G ∩ (A ∪ B))
  have eq : F ∩ (A ∪ B) ∩ (G ∩ (A ∪ B)) = share A B F G := by
    ext x
    simp only [share,mem_inter]
    grind
  rw [eq] at u
  omega

/-- If no eligible reply exists, every reply is dense on A ∪ B
or heavy on B. In a mixed pair the heavy row also certifies that
the initial overlap is larger than the threshold. -/
theorem dense_or_heavy (rank : 3*k ≤ 4*T) (budget : 9*r+5*k ≤ 7*T)
    (ka : A.card=k) (kb : B.card=k) (xa : X ⊆ A) (cx : X.card+r=T)
    (fx : Disjoint F X) (gx : Disjoint G X)
    (nf : ¬ Eligible A B F k T r) (ng : ¬ Eligible A B G k T r) :
    2*T < k+3*(share A B F G).card := by
  have union := card_union_add_card_inter A B
  have joint := traces (B:=B) (xa.trans subset_union_left) fx gx
  have fs := card_le_card (show F ∩ B ⊆ F ∩ (A ∪ B) from
    inter_subset_inter (Subset.refl _) subset_union_right)
  have gs := card_le_card (show G ∩ B ⊆ G ∩ (A ∪ B) from
    inter_subset_inter (Subset.refl _) subset_union_right)
  have ub := card_le_card (show (F ∩ B) ∪ (G ∩ B) ⊆ B from
    union_subset inter_subset_right inter_subset_right)
  have both := card_union_add_card_inter (F ∩ B) (G ∩ B)
  have incl : F ∩ B ∩ (G ∩ B) ⊆ share A B F G := by
    intro x h
    simp only [share,mem_inter,mem_union] at h ⊢
    grind
  have small := card_le_card incl
  unfold Eligible threshold at nf ng
  by_cases f : (F ∩ (A ∪ B)).card + r ≤ T <;>
    by_cases g : (G ∩ (A ∪ B)).card + r ≤ T <;> omega

/-- All statements concern the same veto and the same original pair. -/
def Result (H : Set (Finset α)) (A B Z : Finset α) (k T r : ℕ) : Prop :=
  Resiste (Replies H Z) (r+1) ∧ CommonBridge.Contacts H Z k T r ∧
  ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z, 2*T < k+3*(share A B F G).card

/-- Either keep the initial veto inside A or switch to one inside the
eligible reply. Both have exactly the prescribed resistance budget. -/
theorem fixed (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (budget : 9*r+5*k ≤ 7*T)
    (a : A∈H) (b : B∈H) (far : (A ∩ B).card+T ≤ k) :
    ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Result H A B Z k T r := by
  obtain ⟨X,px,xa,sz⟩ := exists_subsuperset_card_eq
    (n := T-r) (show A ∩ B ⊆ A from inter_subset_left) (by omega)
    (by rw [un A a]; omega)
  have cx : X.card+r=T := by omega
  by_cases avail : ∃ D ∈ Replies H X, Eligible A B D k T r
  · obtain ⟨D,⟨d,dx⟩,good⟩ := avail
    have low := good.1
    obtain ⟨Z,block,zd,cz'⟩ := exists_subsuperset_card_eq (n := T-r)
      (show D ∩ (A ∪ B) ⊆ D from inter_subset_left) (by omega) (by rw [un D d]; omega)
    have cz : Z.card+r=T := by omega
    refine ⟨D,d,Z,zd,cz,inherit_resistance hr cz.le,
      CommonBridge.contacts hp hr un rank d zd cz (by omega),?_⟩
    intro F f G g
    have pay := (protected_pair hp hr rank tk budget a b d (un A a) (un D d)
      far px xa cx dx good block zd cz f g).1
    have := card_le_card (PairPayment.sub A B Z F G)
    omega
  refine ⟨A,a,X,xa,cx,inherit_resistance hr cx.le,
    CommonBridge.contacts hp hr un rank a xa cx (by omega),?_⟩
  intro F f G g
  exact dense_or_heavy rank budget (un A a) (un B b) xa cx f.2 g.2
    (fun h => avail ⟨F,f,h⟩) (fun h => avail ⟨G,g,h⟩)

/-- The reserve is at least floor(k/36), and the class of large
total contacts retains resistance strictly greater than k/72. -/
theorem main (hp : P7 H) (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (rank : 3*k ≤ 4*T) (tk : T ≤ k) (a : A∈H) (b : B∈H)
    (far : (A ∩ B).card+T ≤ k) :
    let r := (7*T-5*k)/9
    k/36 ≤ r ∧ ∃ D ∈ H, ∃ Z ⊆ D, Z.card+r=T ∧ Result H A B Z k T r ∧
      ∀ F ∈ Replies H Z, ∀ G ∈ Replies H Z, k < 6*(F ∩ G ∩ (A ∪ B)).card := by
  let r := (7*T-5*k)/9
  obtain ⟨D,d,Z,zd,cz,res⟩ := fixed hp hr un rank tk (r := r)
    (by unfold r; omega) a b far
  refine ⟨by omega,D,d,Z,zd,cz,res,?_⟩
  intro F f G g
  have h := res.2.2 F f G g
  unfold share at h
  omega

#print axioms protected_pair
#print axioms dense_or_heavy
#print axioms fixed
#print axioms main
end PairAll
