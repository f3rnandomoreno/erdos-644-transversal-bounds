import Cluster

/-!
Reader-facing statements. All definitions in the signatures are given here.
A row is a finite set. Each list has six labelled positions and repetitions
are allowed. A veto budget t permits every set with at most t points.
-/
namespace ContactReader
open Finset
variable {α : Type*} [DecidableEq α]

def seven (H : Set (Finset α)) : Prop :=
  ∀ C : Finset (Finset α), (C : Set (Finset α)) ⊆ H → C.card ≤ 7 →
    ∃ x y, ∀ F ∈ C, x ∈ F ∨ y ∈ F

def budget (H : Set (Finset α)) (t : ℕ) : Prop :=
  ∀ Z : Finset α, Z.card < t+1 → ∃ F ∈ H, Disjoint F Z

def residual (H : Set (Finset α)) (X : Finset α) : Set (Finset α) :=
  {F | F ∈ H ∧ Disjoint F X}

abbrev Rows (α : Type*) := Fin 6 → Finset α
def support (R : Rows α) : Finset α := univ.biUnion R
def degree (R : Rows α) (z : α) := (univ.filter (fun i => z ∈ R i)).card
def quadruples (R : Rows α) := ((support R).filter (fun z => degree R z = 4)).card
def excess (R : Rows α) (i : Fin 6) := ∑ z ∈ R i, (degree R z - 3)
def load (R : Rows α) := ∑ i, excess R i
def reached (R : Rows α) (L : Finset α) := (L.filter (fun z => 4 ≤ degree R z)).card
def exterior (R : Rows α) (L : Finset α) :=
  ∑ z ∈ support R \ L, degree R z * (degree R z - 3)

variable {H : Set (Finset α)} {k T b : ℕ} {R : Rows α} {A X : Finset α}

/-- A point of degree d contributes d times its positive excess over three. -/
theorem count (R : Rows α) :
    load R = ∑ z ∈ support R, degree R z * (degree R z-3) :=
  Contact.AllRows.load_eq R

variable (h : seven H) (r : budget H T) (u : ∀ F ∈ H, F.card=k)
  (rank : 3*k ≤ 4*T)
include h r u rank

/-- No degree bound is needed. The load refers to the displayed list. -/
theorem contact (rows : ∀ i, R i ∈ H) (few : 5*load R ≤ k) (a : A ∈ H) :
    2*min (125*T) (108*k) < 240*(A ∩ support R).card + 120*k + 15*load R :=
  Contact.AllRows.interpolation h r u rank rows few a

/-- Degree four is the maximum allowed here. No minimization is required. -/
theorem few_quadruples (rows : ∀ i, R i ∈ H) (cap : ∀ z, degree R z ≤ 4)
    (few : 20*quadruples R ≤ k) (a : A ∈ H) :
    min (125*T) (108*k) < 120*(A ∩ support R).card + 60*k + 30*quadruples R ∧
    9*k < 32*(A ∩ support R).card + 8*quadruples R := by
  have p : min (125*T) (108*k) < 120*(A ∩ support R).card + 60*k + 30*quadruples R :=
    Contact.AllRows.few_quad (R:=R) h r u rank ⟨rows,cap⟩ few a
  exact ⟨p,by omega⟩

/-- Every old degree-three list has contact greater than nine thirty-seconds. -/
theorem degree_three (rows : ∀ i, R i ∈ H) (cap : ∀ z, degree R z ≤ 3) (a : A ∈ H) :
    9*k < 32*(A ∩ support R).card := by
  have zero : quadruples R = 0 := by
    unfold quadruples
    apply card_eq_zero.mpr
    ext z
    have := cap z
    simp only [mem_filter,notMem_empty,iff_false]
    omega
  have p := (few_quadruples h r u rank rows (fun z => (cap z).trans (by decide)) (by omega) a).2
  omega

/-- A direct lower bound on the excess of one position. -/
theorem shortfall (rows : ∀ i, R i ∈ H) (a : A ∈ H)
    (cut : 4*(A ∩ support R).card ≤ k+b) :
    ∃ i, k < 30*excess R i ∨ k < 12*excess R i + 8*b :=
  Contact.AllRows.shortfall h r u rank rows a cut

/-- A common veto valid for every six replies. -/
theorem common_veto (a : A ∈ H) (xa : X ⊆ A) (rows : ∀ i, R i ∈ residual H X) :
    k < 5*load R ∨ 32*X.card < 23*k+2*load R :=
  Contact.AllRows.veto h r u rank a xa rows

/-- The remaining veto budget and a row excess are both on the k/44 scale. -/
theorem balanced (a : A ∈ H) :
    ∃ X ⊆ A, X.card = (8*k+10)/11 ∧ budget (residual H X) (k/44) ∧
      ∀ R : Rows α, (∀ i, R i ∈ residual H X) →
        3*k < 22*load R ∧ ∃ i, k < 44*excess R i := by
  obtain ⟨X,xa,cx,res,size,p⟩ := Contact.AllRows.restriction h r u rank a
  exact ⟨X,xa,cx,fun Y small => res Y (by omega),p⟩

/-- L may be an old live set. The bound on its exterior is an extra assumption. -/
theorem on_subset (a : A ∈ H) (xa : X ⊆ A) (cost : 117*k ≤ 160*X.card)
    (rows : ∀ i, R i ∈ residual H X) (L : Finset α) (outside : 10*exterior R L ≤ k) :
    k < 180*reached R L := by
  have lo : k < 5*load R := (Contact.AllRows.higher_load h r u rank a xa cost rows).1
  have split : load R ≤ 18*reached R L + exterior R L := Contact.AllRows.split R L
  omega

/-- A smaller common veto, with a choice of one subfamily. -/
theorem cheaper (a : A ∈ H) :
    ∃ X ⊆ A, X.card = (7*k+9)/10 ∧
      ∃ K ⊆ residual H X, budget K (k/40) ∧
        (∀ B ∈ K, ∀ C ∈ K, 2*k < 5*(B ∩ C).card) ∧
        ∀ R : Rows α, (∀ i, R i ∈ K) → ∀ i, 0 < excess R i :=
  Contact.Cluster.cheap h r u rank a

/-- Every position of every six-row list in this subfamily pays more than k/12. -/
theorem stronger (a : A ∈ H) :
    ∃ X ⊆ A, X.card = (13*k+17)/18 ∧
      ∃ K ⊆ residual H X, budget K (k/72) ∧
        (∀ B ∈ K, ∀ C ∈ K, 5*k < 12*(B ∩ C).card) ∧
        ∀ R : Rows α, (∀ i, R i ∈ K) → ∀ i, k < 12*excess R i :=
  Contact.Cluster.strong h r u rank a

#print axioms count
#print axioms contact
#print axioms few_quadruples
#print axioms degree_three
#print axioms shortfall
#print axioms common_veto
#print axioms balanced
#print axioms on_subset
#print axioms cheaper
#print axioms stronger
end ContactReader
