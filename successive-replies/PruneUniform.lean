import PruneLive

/-!
The choice of the reference row E precedes X, but E need not itself
avoid X. For the surviving family a single integer b suffices.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock.Prune
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
open Lock.Closed (Permitted)
variable {α : Type*} [DecidableEq α] {M H : Set (Finset α)}
variable {a b k T q j r n h v w : ℕ} {L U P X Y D S F G E Z W : Finset α}
variable {K : Frame α}

theorem uniform (M : Set (Finset α)) (sub : M ⊆ avoiding H S)
    (res : Resiste M (j+1)) (e : E ∈ avoiding H S) (size : E.card = k)
    (pos : 0 < b) (room : k ≤ b*j) (rank : 3*k+4*j ≤ 4*T) :
    ∃ X U, 2*X.card ≤ j ∧ U ⊆ E ∧ Resiste (Replies M X) (j/2+1) ∧
      ∀ F ∈ Replies M X, ∀ K : Frame α, Fixed H D S K k T q →
      ∀ n h : ℕ, 0 < h → (2*b)^n*h ≤ j →
        Play (Replies M X) (2*b) b h n (F ∩ E ∩ side K D ∩ U) := by
  obtain ⟨X,U,fee,inside,ok⟩ := frames (D:=D) (k:=k) (T:=T) (q:=q) M E (2*b) b pos sub
  have bound : 2*X.card ≤ j := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [← Nat.mul_assoc,Nat.mul_comm b 2]
    omega
  refine ⟨X,U,bound,inside,Closed.inherits res (by omega),?_⟩
  intro F f K fx n h ph fit
  apply ok F f E e K fx inter_subset_left n h ph
  have count : (2*b)^n*h+j ≤ max ((4*T-3*k)/2+1) q := by omega
  have chk := Nat.mul_le_mul_left b count
  rw [Nat.mul_add] at chk
  omega

def Cert (M : Set (Finset α)) (a b h : ℕ) :
    ℕ → Finset α → Frame α → Finset α → List (Finset α) → Prop
  | 0,P,K,D,rows => h ≤ P.card ∧
    ∀ x ∈ P, ∃ z ∈ cut K D, K.covers x z ∧ ∀ F ∈ rows, x ∈ F
  | n+1,P,K,D,rows => ∀ W Z : Finset α,
      2*(P ∩ W).card ≤ P.card → 2*(a*Z.card) ≤ P.card →
      ∃ G ∈ M, Disjoint G Z ∧ P.card < 2*(b*(G ∩ (P \ W)).card) ∧
        Cert M a b h n (G ∩ (P \ W)) K D (G::rows)

theorem certified (game : Play M a b h n P) (rows : List (Finset α))
    (start : ∀ x ∈ P, ∃ z ∈ cut K D, K.covers x z ∧ ∀ F ∈ rows, x ∈ F) :
    Cert M a b h n P K D rows := by
  induction n generalizing P rows with
  | zero => exact ⟨game,start⟩
  | succ n ih =>
    intro W Z er veto
    obtain ⟨G,g,d,keep,next⟩ := game W Z er veto
    refine ⟨G,g,d,keep,ih next _ ?_⟩
    intro x hx
    obtain ⟨xg,xw⟩ := mem_inter.mp hx
    obtain ⟨z,zc,c,old⟩ := start x (mem_sdiff.mp xw).1
    refine ⟨z,zc,c,?_⟩
    intro F f
    rcases List.mem_cons.mp f with rfl|o
    · exact xg
    exact old F o

theorem covered (fx : Fixed H D S K k T q)
    (game : Play M a b h n (F ∩ E ∩ side K D ∩ U)) :
    Cert M a b h n (F ∩ E ∩ side K D ∩ U) K D [E,F] := by
  refine certified game _ ?_
  intro x hx
  obtain ⟨hl,_⟩ := mem_inter.mp hx
  obtain ⟨fe,liveX⟩ := mem_inter.mp hl
  obtain ⟨xf,xe⟩ := mem_inter.mp fe
  obtain ⟨l,nd⟩ := mem_sdiff.mp liveX
  obtain ⟨z,cov⟩ := (live_mem.mp l).2
  have zd : z ∈ D := by
    have d : x ∈ D ∨ z ∈ D := by rw [← fx.last]; exact cov.2.2.2
    exact d.resolve_left nd
  refine ⟨z,mem_inter.mpr ⟨endpoint fx.joint.2.1 cov.flip,zd⟩,cov,?_⟩
  intro G g
  simp at g
  rcases g with rfl|rfl <;> assumption

#print axioms uniform
#print axioms certified
#print axioms covered
end Lock.Prune
