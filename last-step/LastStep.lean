/-
Erdős 644 · definiciones (definiciones comunes).

* Una familia es `H : Finset (Finset V)` sobre un tipo finito de vértices `V`.
* `IsTransversal H X`: `X` corta a todas las aristas («A transversal meets every edge»).
* `P7 H`: toda subfamilia de a lo sumo siete aristas tiene una transversal de
  tamaño a lo sumo dos.
* `tau H`: tamaño mínimo de una transversal (ínfimo en ℕ; si no hay transversales vale 0,
  caso excluido por las hipótesis de los teoremas, que piden aristas no vacías).
* Cubrimiento fraccionario: `w : V → K` con `0 ≤ w v` y `1 ≤ ∑ v ∈ F, w v` para toda
  arista; su peso es `z = ∑ v, w v`. `K` es cualquier cuerpo ordenado (ℚ, ℝ, …).
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic

set_option linter.unusedSectionVars false

namespace Erdos644

variable {V : Type*} [DecidableEq V]

/-- `X` es una transversal de `H`: corta a todas las aristas. -/
def IsTransversal (H : Finset (Finset V)) (X : Finset V) : Prop :=
  ∀ E ∈ H, ∃ x ∈ X, x ∈ E

/-- Propiedad `P₇`: cada subfamilia de a lo sumo siete aristas tiene una transversal
de tamaño a lo sumo dos. -/
def P7 (H : Finset (Finset V)) : Prop :=
  ∀ S ⊆ H, S.card ≤ 7 → ∃ X : Finset V, X.card ≤ 2 ∧ IsTransversal S X

/-- Número de transversal `τ(H)`: mínimo tamaño de una transversal. -/
noncomputable def tau (H : Finset (Finset V)) : ℕ :=
  sInf {n : ℕ | ∃ X : Finset V, IsTransversal H X ∧ X.card = n}

/-- `H` tiene aristas de tamaño a lo sumo `k`. -/
def RankLE (H : Finset (Finset V)) (k : ℕ) : Prop := ∀ E ∈ H, E.card ≤ k

/-- `H` es `k`-uniforme. -/
def IsUniform (H : Finset (Finset V)) (k : ℕ) : Prop := ∀ E ∈ H, E.card = k

/-- `w` es un cubrimiento fraccionario de `H` (pesos no negativos, peso ≥ 1 en cada arista). -/
def IsFracCover {K : Type*} [Field K] [LinearOrder K] (H : Finset (Finset V))
    (w : V → K) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∀ F ∈ H, 1 ≤ ∑ v ∈ F, w v

/-! ### Hechos básicos sobre `tau` -/

theorem tau_le_card {H : Finset (Finset V)} {X : Finset V} (hX : IsTransversal H X) :
    tau H ≤ X.card :=
  Nat.sInf_le ⟨X, hX, rfl⟩

/-- Todo conjunto de tamaño menor que `τ` tiene una arista disjunta («reply»). -/
theorem exists_reply {H : Finset (Finset V)} {S : Finset V} (hS : S.card < tau H) :
    ∃ E ∈ H, Disjoint E S := by
  by_contra h
  push Not at h
  have hT : IsTransversal H S := by
    intro E hE
    have := h E hE
    rw [Finset.not_disjoint_iff] at this
    obtain ⟨x, hxE, hxS⟩ := this
    exact ⟨x, hxS, hxE⟩
  exact absurd (tau_le_card hT) (not_le.mpr hS)

theorem isTransversal_univ [Fintype V] {H : Finset (Finset V)}
    (hE : ∀ E ∈ H, E.Nonempty) : IsTransversal H Finset.univ := by
  intro E hE'
  obtain ⟨x, hx⟩ := hE E hE'
  exact ⟨x, Finset.mem_univ x, hx⟩

theorem tau_le_card_univ [Fintype V] {H : Finset (Finset V)}
    (hE : ∀ E ∈ H, E.Nonempty) : tau H ≤ Fintype.card V := by
  have := tau_le_card (isTransversal_univ hE)
  simpa using this

/-- Si `H` es no vacía, `τ(H) ≥ 1`. -/
theorem one_le_tau [Fintype V] {H : Finset (Finset V)} (hne : H.Nonempty)
    (hE : ∀ E ∈ H, E.Nonempty) : 1 ≤ tau H := by
  by_contra h
  push Not at h
  have h0 : tau H = 0 := by omega
  obtain ⟨E, hE'⟩ := hne
  -- el conjunto de tamaños alcanzables es no vacío, luego el ínfimo se alcanza
  have hmem : tau H ∈ {n : ℕ | ∃ X : Finset V, IsTransversal H X ∧ X.card = n} :=
    Nat.sInf_mem ⟨_, _, isTransversal_univ hE, rfl⟩
  obtain ⟨X, hX, hc⟩ := hmem
  rw [h0, Finset.card_eq_zero] at hc
  subst hc
  obtain ⟨x, hx, _⟩ := hX E hE'
  simp at hx

/-- `P₇` pasa a subfamilias. -/
theorem P7_mono {H F : Finset (Finset V)} (hP7 : P7 H) (hF : F ⊆ H) : P7 F :=
  fun S hS hS7 => hP7 S (hS.trans hF) hS7

/-- Coste de prohibir conjuntos de `Z` (§2, «Forbidding a set of low-degree points»): para todo
`W ⊆ Z` con `|W| ≤ k` hay un conjunto `Y` de a lo sumo `s` puntos que corta a toda arista
que corta a `W`. Una respuesta disjunta de `Y` no toca `W`. -/
def ForbidCost (H : Finset (Finset V)) (Z : Finset V) (k s : ℕ) : Prop :=
  ∀ W ⊆ Z, W.card ≤ k → ∃ Y : Finset V, Y.card ≤ s ∧ ∀ E ∈ H, (∃ x ∈ W, x ∈ E) → ∃ y ∈ Y, y ∈ E

/-- Con `Z = ∅` prohibir no cuesta nada (`s = 0`). -/
theorem forbidCost_empty (H : Finset (Finset V)) (k : ℕ) : ForbidCost H ∅ k 0 := by
  intro W hW _
  refine ⟨∅, by simp, fun E _ hEW => ?_⟩
  obtain ⟨x, hxW, -⟩ := hEW
  exact absurd (hW hxW) (Finset.notMem_empty x)

/-- Doble conteo: `∑_{v ∈ P} |A(v) ∩ J| = ∑_{i ∈ J} #{v ∈ P : i ∈ A(v)}`. -/
theorem double_count {ι β : Type*} [DecidableEq ι] (A : β → Finset ι) (P : Finset β)
    (J : Finset ι) :
    ∑ v ∈ P, (A v ∩ J).card = ∑ i ∈ J, (P.filter (fun v => i ∈ A v)).card := by
  calc ∑ v ∈ P, (A v ∩ J).card = ∑ v ∈ P, ∑ i ∈ J, if i ∈ A v then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    _ = ∑ i ∈ J, ∑ v ∈ P, if i ∈ A v then 1 else 0 := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.card_filter]

end Erdos644


/-! Integer parts of Lemma 12 and the final query in Sections 8 and 9.
The combinatorial interpretation of the counts is given in the paper. -/
namespace Finish

def Cuts (k M K p₁ p₂ p₃ q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃ : Int) : Prop :=
  let s := h₁+h₂+h₃+a₁+a₂+a₃
  let Q := 2*M-k
  p₂+p₃+q₁ = k ∧ p₁+p₃+q₂ = k ∧ p₁+p₂+q₃ = k ∧
  K = p₁+p₂+p₃+q₁+q₂+q₃ ∧
  s ≤ 3*M-K ∧
  2*h₁+a₂+a₃ ≤ Q ∧ 2*h₂+a₁+a₃ ≤ Q ∧ 2*h₃+a₁+a₂ ≤ Q ∧
  s+(h₂+h₃+a₁)-h₁+q₁ ≤ 2*Q ∧
  s+(h₁+h₃+a₂)-h₂+q₂ ≤ 2*Q ∧
  s+(h₁+h₂+a₃)-h₃+q₃ ≤ 2*Q

/-- An explicit integral substitute for the three-colour Hall invocation.
The three outputs go from 1 to 2, 2 to 3 and 3 to 1 respectively.
Send each remaining unit to the other available colour. -/
theorem distribute {k M K p₁ p₂ p₃ q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃ : Int}
    (qc : 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ q₃)
    (c : Cuts k M K p₁ p₂ p₃ q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃) :
    let l := K-2*M
    let b₁ := p₁-2*h₁-a₂-a₃
    let b₂ := p₂-2*h₂-a₁-a₃
    let b₃ := p₃-2*h₃-a₁-a₂
    ∃ r₁ r₂ r₃ : Int, 0 ≤ r₁ ∧ r₁ ≤ q₁ ∧ 0 ≤ r₂ ∧ r₂ ≤ q₂ ∧
      0 ≤ r₃ ∧ r₃ ≤ q₃ ∧ l ≤ b₁+r₃+q₂-r₂ ∧
      l ≤ b₂+r₁+q₃-r₃ ∧ l ≤ b₃+r₂+q₁-r₁ := by
  intro l b₁ b₂ b₃
  let x := l-b₁-q₂
  let y := l-b₂-q₃
  let z := l-b₃-q₁
  refine ⟨max 0 (max y (y+x)), max 0 (max z (z+y)), max 0 (max x (x+z)), ?_⟩
  unfold Cuts at c
  simp only [x,y,z,b₁,b₂,b₃,l] at *
  repeat' apply And.intro
  all_goals omega

/-- Realizing a split of a private region. The output counts unmarked
and marked points initially sent to one of the two allowed colours. -/
theorem split_private {a q r : Int} (ha : 0 ≤ a ∧ a ≤ q) (hr : 0 ≤ r ∧ r ≤ q) :
    ∃ u v : Int, 0 ≤ u ∧ u ≤ q-a ∧ 0 ≤ v ∧ v ≤ a ∧
      u-v = r-a ∧ (q-a-u)-(a-v) = q-r-a := by
  exact ⟨max 0 (r-a),max 0 (a-r),by omega⟩

theorem marks {B u l : Int} (h : -1 ≤ l ∧ l ≤ B ∧ B ≤ u) (hu : 0 ≤ u) :
    let m := (B-l)/2
    0 ≤ m ∧ m ≤ u ∧ l ≤ B-2*m ∧ B-2*m ≤ l+1 := by
  dsimp
  omega

/-- After marking, z is the total number of marks. -/
theorem loads {K M z c₁ c₂ c₃ : Int}
    (h : c₁+c₂+c₃ = K-2*z)
    (a : K-2*M ≤ c₁ ∧ c₁ ≤ K-2*M+1)
    (b : K-2*M ≤ c₂ ∧ c₂ ≤ K-2*M+1)
    (c : K-2*M ≤ c₃ ∧ c₃ ≤ K-2*M+1) :
    z+c₁ ≤ M ∧ z+c₂ ≤ M ∧ z+c₃ ≤ M := by omega

/-- X,Y,w are the normalized offsets multiplied by 4k. All other
lengths in the conclusion are in units of 1/748 of a point. -/
theorem threshold {k x e X Y w b d : Int} (hk : 0 < k)
    (coords : 0 < w ∧ w < Y ∧ Y ≤ X ∧ 2*X+Y ≤ 64*k)
    (row : x = 268*k+X ∨ x = 268*k+Y)
    (small : 0 < e ∧ e < X+Y-28*k-2*w)
    (data : x+b+d = 988*k-e ∧ b ≤ 748*k-x ∧ d < 388*k)
    (priv : 0 ≤ 748*k-x-d ∧ 0 ≤ 748*k-b-d)
    {m u v t : Int} (params : 2*m = 240*k+x+e ∧ u = x+120*k-m ∧
      2*v = m+d-b ∧ 2*t = m-d+b) :
    0 < u ∧ u < x ∧ 0 < v ∧ v ≤ d ∧ 0 < t ∧ t ≤ b ∧
    240*k+2*e < m ∧ m < 272*k ∧
    m+(748*k-x-b) < 508*k ∧ m+(748*k-x-d) < 508*k ∧
    (748*k-x-b)+(748*k-x-d)+u+v+t = 628*k+e := by
  repeat' apply And.intro
  all_goals omega

/-- The three actual amounts left in BE, EW, BW are i,j,l points.
u,v,t are still in 748ths of a point. -/
theorem query {k K M qB qE u v t i j l : Int}
    (nom : 748*(qB+qE)+u+v+t = 748*K-628*k)
    (rnd : u ≤ 748*i ∧ 748*i < u+748 ∧
           v-748 < 748*j ∧ 748*j ≤ v ∧ t-748 < 748*l ∧ 748*l ≤ t)
    (budget : M = (157*k+186)/187+1) :
    K-qB-qE-i-j-l ≤ M := by omega

/-- The actual traces on BE, EW, BW are h,g,f. The hypothesis gap
is Corollary 10 applied to the single pair (H,W). -/
theorem finish {k K M x b d qW qB qE m u v t h g f aB aE : Int}
    (sizes : qW = k-b-d ∧ qB = k-x-b ∧ qE = k-x-d ∧ K = 3*k-x-b-d)
    (hk : 0 < k) (hm : 2*m = 240*k+748*x+(748*K-1256*k))
    (pars : u = 748*x+120*k-m ∧ 2*v = m+748*(d-b) ∧ 2*t = m-748*(d-b))
    (bounds : 240*k+2*(748*K-1256*k) < m ∧ m < 272*k ∧
      m+748*qB < 508*k ∧ m+748*qE < 508*k)
    (tr : 748*h < u+748 ∧ 748*g ≤ v ∧ 748*f ≤ t ∧ aB ≤ qB ∧ aE ≤ qE)
    (gap : 187*(g+f) ≤ 60*k ∨ 68*k < 187*(g+f))
    (budget : 157*k+187 ≤ 187*M) :
    Cuts k M K x d b qW qB qE h g f 0 aB aE := by
  unfold Cuts
  dsimp
  repeat' apply And.intro
  all_goals omega

theorem half_split {K M load : Int} (tooSmall : K < 2*M-1)
    (rounding : 2*load ≤ K+3) : load ≤ M := by omega

/-- One interface in point counts, except for X,Y,w (scaled by 4k).
Rounding is internal. Either selected row is allowed. For each trace
satisfying the gap and the actual query restrictions, all cuts follow. -/
theorem adaptive {k K x b d X Y w : Int}
    (hk : 0 < k) (coords : 0 < w ∧ w < Y ∧ Y ≤ X ∧ 2*X+Y ≤ 64*k)
    (row : 748*x = 268*k+X ∨ 748*x = 268*k+Y)
    (small : 0 < 748*K-1256*k ∧ 748*K-1256*k < X+Y-28*k-2*w)
    (data : K = 3*k-x-b-d ∧ b ≤ k-x ∧ 187*d < 97*k)
    (priv : 0 ≤ k-x-d ∧ 0 ≤ k-b-d) :
    let M := (157*k+186)/187+1
    let qW := k-b-d
    let qB := k-x-b
    let qE := k-x-d
    ∃ i j l : Int, 0 ≤ i ∧ i ≤ x ∧ 0 ≤ j ∧ j ≤ d ∧ 0 ≤ l ∧ l ≤ b ∧
      K-qB-qE-i-j-l ≤ M ∧
      ∀ h g f aB aE : Int, h ≤ i → g ≤ j → f ≤ l → aB ≤ qB → aE ≤ qE →
      (187*(g+f) ≤ 60*k ∨ 68*k < 187*(g+f)) →
      Cuts k M K x d b qW qB qE h g f 0 aB aE := by
  intro M qW qB qE
  let e := 748*K-1256*k
  let m := 120*k+374*x+374*K-628*k
  let u := 748*x+120*k-m
  let v := 60*k+187*x+187*K-314*k+374*(d-b)
  let t := 60*k+187*x+187*K-314*k-374*(d-b)
  have ps : 2*m = 240*k+748*x+e ∧ u = 748*x+120*k-m ∧
      2*v = m+748*d-748*b ∧ 2*t = m-748*d+748*b := by
    dsimp [m,u,v,t,e]
    omega
  have th := threshold (b := 748*b) (d := 748*d) hk coords row small
    (by omega) (by omega) ps
  let i := (u+747)/748
  let j := v/748
  let l := t/748
  have rnd : u ≤ 748*i ∧ 748*i < u+748 ∧ v-748 < 748*j ∧
      748*j ≤ v ∧ t-748 < 748*l ∧ 748*l ≤ t := by
    dsimp [i,j,l]
    omega
  refine ⟨i,j,l,by omega,by omega,by omega,by omega,by omega,by omega,
    query (by omega) rnd rfl, ?_⟩
  intro h g f aB aE hh hg hf ha hb gap
  apply finish (m := m) (u := u) (v := v) (t := t) (by omega) hk ps.1
    (by omega) (by omega) (by omega) gap
  dsimp [M]
  omega

/-- The newer integer estimate implies the older numerical bound.
This does not certify the older proof. -/
theorem earlier_bound {k tau : Int} (hk : 0 < k)
    (refined : tau ≤ (157*k+186)/187+1) : tau ≤ (21*k+24)/25+1 := by
  omega

end Finish

/-! # From a compact row to the 157/187 bound
The code above reproduces selection/lean/Erdos644/Defs.lean and the arithmetic
of second-reading/Finish.lean. New arguments start here. See bound_of_row for
the precise statement. Earlier sections must supply CompactRow and GapAt. -/

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V]

def size (A : Finset V) : ℤ := A.card
def bal (A R : Finset V) : ℤ := size A - 2*size (A ∩ R)
def hits (x y : V) (A : Finset V) : Prop := x ∈ A ∨ y ∈ A
def together (x y : V) (A : Finset V) : Prop := x ∈ A ∧ y ∈ A

end Erdos644.Last

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

/-- P7 on an ordered list. Singletons and repeated entries are allowed. -/
theorem seven_hits (hp : P7 H) {A B C D E F G : Finset V}
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H)
    (e : E ∈ H) (f : F ∈ H) (g : G ∈ H) :
    ∃ x y, hits x y A ∧ hits x y B ∧ hits x y C ∧ hits x y D ∧
      hits x y E ∧ hits x y F ∧ hits x y G := by
  let L : Fin 7 → Finset V := ![A,B,C,D,E,F,G]
  have sub : univ.image L ⊆ H := by
    intro S h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    fin_cases i <;> simp [L,a,b,c,d,e,f,g]
  obtain ⟨T,ct,tr⟩ := hp _ sub (card_image_le.trans (by simp))
  obtain ⟨p,hp',_⟩ := tr (L 0) (mem_image_of_mem L (mem_univ _))
  have two : ∃ x y : V, T ⊆ {x,y} := by
    by_cases small : T.card ≤ 1
    · exact ⟨p,p,fun z hz => by simp [card_le_one.mp small z hz p hp']⟩
    obtain ⟨x,y,_,he⟩ := card_eq_two.mp (show T.card = 2 by omega)
    exact ⟨x,y,he.subset⟩
  obtain ⟨x,y,ht⟩ := two
  have hit (i : Fin 7) : hits x y (L i) := by
    obtain ⟨z,hz,hzi⟩ := tr (L i) (mem_image_of_mem L (mem_univ _))
    rcases mem_insert.mp (ht hz) with rfl | hy
    · exact Or.inl hzi
    · exact Or.inr ((mem_singleton.mp hy) ▸ hzi)
  exact ⟨x,y,hit 0,hit 1,hit 2,hit 3,hit 4,hit 5,hit 6⟩

theorem no_hit {x y : V} {A S : Finset V}
    (d : Disjoint A S) (hit : hits x y A) (both : together x y S) : False :=
  hit.elim (fun h => disjoint_left.mp d h both.1) (fun h => disjoint_left.mp d h both.2)

theorem avoid {S : Finset V} {M : ℤ} (h : M < (tau H : ℤ)) (s : size S ≤ M) :
    ∃ A ∈ H, Disjoint A S :=
  exists_reply (by unfold size at s; omega)

/-- A choice of the vetoed part made before seeing the reply. -/
theorem leave (A : Finset V) (i : ℤ) (lo : 0 ≤ i) (hi : i ≤ size A) :
    ∃ T : Finset V, size T = size A-i ∧ ∀ R, Disjoint R T → size (A ∩ R) ≤ i := by
  unfold size at *
  obtain ⟨P,sub,hp⟩ := exists_subset_card_eq (show i.toNat ≤ A.card by omega)
  refine ⟨A \ P, by have := card_sdiff_add_card_eq_card sub; omega, ?_⟩
  intro R h
  have contain : A ∩ R ⊆ P := by
    intro x hx
    obtain ⟨a,r⟩ := mem_inter.mp hx
    exact by_contra fun n => disjoint_left.mp h r (mem_sdiff.mpr ⟨a,n⟩)
  have := card_le_card contain
  omega

theorem private_size (A B C : Finset V) (he : A ∩ B ∩ C = ∅) :
    size (A \ (B ∪ C)) = size A - size (A ∩ B) - size (A ∩ C) := by
  have hi : (A ∩ B) ∩ (A ∩ C) = ∅ := by
    rw [← he]; ext x; simp; tauto
  have h := card_union_add_card_inter (A ∩ B) (A ∩ C)
  rw [hi,card_empty,← inter_union_distrib_left] at h
  have t := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := A) (s₂ := B ∪ C))
  have eq : A \ (A ∩ (B ∪ C)) = A \ (B ∪ C) := by ext x; simp
  rw [eq] at t
  unfold size
  omega

theorem trace_sum (W B E R : Finset V) (he : W ∩ B ∩ E = ∅)
    (away : Disjoint R (W \ (B ∪ E))) :
    size (W ∩ R) = size (E ∩ W ∩ R) + size (B ∩ W ∩ R) := by
  have eq : E ∩ W ∩ R ∪ B ∩ W ∩ R = W ∩ R := by
    ext x
    have hx : x ∈ R → x ∉ W \ (B ∪ E) := fun h => disjoint_left.mp away h
    simp only [mem_sdiff,mem_inter,mem_union] at *
    tauto
  have hd : (E ∩ W ∩ R) ∩ (B ∩ W ∩ R) = ∅ := by
    ext x
    have hx : x ∉ W ∩ B ∩ E := by rw [he]; simp
    simp only [mem_inter,notMem_empty] at *
    tauto
  have h := card_union_add_card_inter (E ∩ W ∩ R) (B ∩ W ∩ R)
  rw [hd,eq,card_empty] at h
  unfold size
  omega

/-- Only the pair gap at the selected W is needed. -/
def GapAt (H : Finset (Finset V)) (k : ℕ) (W : Finset V) : Prop :=
  ∀ R ∈ H, 187*size (W ∩ R) ≤ 60*(k : ℤ) ∨ 68*(k : ℤ) < 187*size (W ∩ R)

/-- Inputs from the chosen row of Lemma 11. X,Y,w are scaled by 4k. -/
def CompactRow (k : ℕ) (W B E : Finset V) : Prop :=
  W ∩ B ∩ E = ∅ ∧ 187 * size (E ∩ W) < 97*(k : ℤ) ∧
  ∃ X Y w : ℤ, (0 < w ∧ w < Y ∧ Y ≤ X ∧ 2*X+Y ≤ 64*(k : ℤ)) ∧
    (748*size (B ∩ E) = 268*(k : ℤ)+X ∨ 748*size (B ∩ E) = 268*(k : ℤ)+Y) ∧
    (0 < 748*size (W ∪ B ∪ E)-1256*(k : ℤ) ∧
      748*size (W ∪ B ∪ E)-1256*(k : ℤ) < X+Y-28*(k : ℤ)-2*w)

end Erdos644.Last

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}

theorem triple_sizes {W B E : Finset V} (he : W ∩ B ∩ E = ∅)
    (hw : W.card = k) (hb : B.card = k) (hf : E.card = k) :
    size (W ∪ B ∪ E) = 3*(k : ℤ)-size (B ∩ E)-size (B ∩ W)-size (E ∩ W) ∧
    size (W \ (B ∪ E)) = (k : ℤ)-size (B ∩ W)-size (E ∩ W) ∧
    size (B \ (E ∪ W)) = (k : ℤ)-size (B ∩ E)-size (B ∩ W) ∧
    size (E \ (W ∪ B)) = (k : ℤ)-size (B ∩ E)-size (E ∩ W) := by
  have cw := private_size _ _ _ he
  rw [inter_comm W B, inter_comm W E] at cw
  have cb := private_size B E W (by rw [← he]; ac_rfl)
  have ce := private_size E W B (by rw [← he]; ac_rfl)
  rw [inter_comm E B] at ce
  have u := card_union_add_card_inter W B
  rw [inter_comm W B] at u
  have v := card_union_add_card_inter (W ∪ B) E
  rw [union_inter_distrib_right,inter_comm W E] at v
  have t := card_union_add_card_inter (E ∩ W) (B ∩ E)
  have empty : (E ∩ W) ∩ (B ∩ E) = ∅ := by
    rw [← he]; ext x; simp
  rw [empty,card_empty] at t
  unfold size at *
  omega

/-- All four parts of the query are fixed before one actual reply is used.
The same reply determines all three double traces and both private traces. -/
theorem obtain_cuts {W B E : Finset V} (hu : IsUniform H k) (hk : 0 < k)
    (hw : W ∈ H) (hb : B ∈ H) (he : E ∈ H)
    (row : CompactRow k W B E) (gap : GapAt H k W)
    (high : (157*(k : ℤ)+186)/187+1 < (tau H : ℤ)) :
    let M := (157*(k : ℤ)+186)/187+1
    ∃ R ∈ H, Finish.Cuts k M (size (W ∪ B ∪ E))
      (size (B ∩ E)) (size (E ∩ W)) (size (B ∩ W))
      (size (W \ (B ∪ E))) (size (B \ (E ∪ W))) (size (E \ (W ∪ B)))
      (size (B ∩ E ∩ R)) (size (E ∩ W ∩ R)) (size (B ∩ W ∩ R))
      (size ((W \ (B ∪ E)) ∩ R)) (size ((B \ (E ∪ W)) ∩ R))
      (size ((E \ (W ∪ B)) ∩ R)) := by
  intro M
  obtain ⟨empty,hd,X,Y,w,hc,choice,hs⟩ := row
  obtain ⟨total,qw,qb,qe⟩ := triple_sizes empty (hu W hw) (hu B hb) (hu E he)
  have nn (S : Finset V) : 0 ≤ size S := Int.natCast_nonneg _
  have smallB := nn (B \ (E ∪ W))
  have smallW := nn (W \ (B ∪ E))
  have smallE := nn (E \ (W ∪ B))
  obtain ⟨i,j,l,il,ih,jl,jh,ll,lh,cost,allCuts⟩ :=
    Finish.adaptive (b := size (B ∩ W)) (d := size (E ∩ W))
      (by omega) hc choice hs ⟨total,by omega,hd⟩ (by omega)
  obtain ⟨I,ci,li⟩ := leave _ _ il ih
  obtain ⟨J,cj,lj⟩ := leave _ _ jl jh
  obtain ⟨L,cl,lt⟩ := leave _ _ ll lh
  let A := W \ (B ∪ E)
  have bound : size (A ∪ I ∪ J ∪ L) ≤ M := by
    have union (P Q : Finset V) : size (P ∪ Q) ≤ size P + size Q := by
      unfold size; exact_mod_cast card_union_le P Q
    have a1 := union A I
    have a2 := union (A ∪ I) J
    have a3 := union (A ∪ I ∪ J) L
    change size A = _ at qw
    omega
  obtain ⟨R,hr,dis⟩ := avoid high bound
  rw [disjoint_union_right,disjoint_union_right,disjoint_union_right] at dis
  obtain ⟨⟨⟨da,di⟩,dj⟩,dl⟩ := dis
  have gr := gap R hr
  rw [trace_sum W B E R empty da] at gr
  have q0 : size ((W \ (B ∪ E)) ∩ R) = 0 := by
    unfold size
    rw [disjoint_iff_inter_eq_empty.mp da.symm]
    simp
  have trace (P : Finset V) : size (P ∩ R) ≤ size P := by
    unfold size; exact_mod_cast card_le_card (inter_subset_left (s₁ := P) (s₂ := R))
  refine ⟨R,hr,?_⟩
  rw [qw,qb,qe,q0]
  exact allCuts _ _ _ _ _ (li R di) (lj R dj) (lt R dl)
    ((trace _).trans_eq qb) ((trace _).trans_eq qe) gr

end Erdos644.Last

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V]

private theorem addColor {S T : Finset V} (R : Finset V) (h : Disjoint S T) :
    size (S ∪ T) = size S + size T ∧ bal (S ∪ T) R = bal S R + bal T R := by
  have hd : Disjoint (S ∩ R) (T ∩ R) :=
    h.mono (inter_subset_left ..) (inter_subset_left ..)
  unfold bal size
  rw [card_union_of_disjoint h, union_inter_distrib_right, card_union_of_disjoint hd]
  omega

/-- Turn the numerical split into two actual subsets of the private region. -/
private theorem privateColors (U R : Finset V) (r : ℤ) (hr : 0 ≤ r ∧ r ≤ size U) :
    ∃ L N : Finset V, L ⊆ U ∧ N ⊆ U ∧ U = L ∪ N ∧ size L + size N = size U ∧
      bal L R = r - size (U ∩ R) ∧ bal N R = size U - r - size (U ∩ R) := by
  have ha : 0 ≤ size (U ∩ R) ∧ size (U ∩ R) ≤ size U := by
    unfold size
    have := card_sdiff_add_card_inter U R
    omega
  obtain ⟨u,v,hu,hu',hv,hv',e,_⟩ := Finish.split_private ha hr
  obtain ⟨P,hP,cP⟩ := exists_subset_card_eq (show u.toNat ≤ (U \ R).card by
    have := card_sdiff_add_card_inter U R
    unfold size at hu'
    omega)
  obtain ⟨Q,hQ,cQ⟩ := exists_subset_card_eq (show v.toNat ≤ (U ∩ R).card by
    unfold size at hv'
    omega)
  have pd : Disjoint P Q := by
    exact disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (hP hp)).2 (mem_inter.mp (hQ hq)).2
  have pq : (P ∪ Q) ∩ R = Q := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hR⟩ := mem_inter.mp hx
      rcases mem_union.mp hx with hp | hq
      · exact ((mem_sdiff.mp (hP hp)).2 hR).elim
      · exact hq
    · exact fun hq => mem_inter.mpr ⟨mem_union_right _ hq, (mem_inter.mp (hQ hq)).2⟩
  have sub : P ∪ Q ⊆ U := union_subset
    (hP.trans sdiff_subset) (hQ.trans (inter_subset_left ..))
  have b : bal (P ∪ Q) R = r - size (U ∩ R) := by
    unfold bal size
    rw [pq, card_union_of_disjoint pd]
    unfold size at e
    omega
  have eq : U = (P ∪ Q) ∪ (U \ (P ∪ Q)) := (union_sdiff_of_subset sub).symm
  have hb := addColor R (show Disjoint (P ∪ Q) (U \ (P ∪ Q)) from
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)
  rw [← eq] at hb
  refine ⟨_, _, sub, sdiff_subset, eq, hb.1.symm, b, ?_⟩
  have huR : bal U R = size U - 2*size (U ∩ R) := rfl
  omega

private theorem colorData (X Y Z R : Finset V) {L N : Finset V}
    (hl : L ⊆ Y \ (Z ∪ X)) (hn : N ⊆ Z \ (X ∪ Y)) :
    size (Y ∩ Z ∪ L ∪ N) = size (Y ∩ Z) + size L + size N ∧
    bal (Y ∩ Z ∪ L ∪ N) R = bal (Y ∩ Z) R + bal L R + bal N R := by
  have d : Disjoint (Y ∩ Z) L := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hl h')).2 (mem_union_left _ (mem_inter.mp h).2)
  have d' : Disjoint (Y ∩ Z ∪ L) N := by
    refine disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hn h')).2 (mem_union_right _ ?_)
    exact (mem_union.mp h).elim (fun h => (mem_inter.mp h).1)
      (fun h => (mem_sdiff.mp (hl h)).1)
  have a := addColor R d
  have b := addColor R d'
  rw [b.1, b.2, a.1, a.2]
  exact ⟨rfl,rfl⟩

private theorem otherColors (X Y Z S T : Finset V) {L N : Finset V}
    (split : X \ (Y ∪ Z) = L ∪ N) (x : V) (hx : x ∈ X) :
    x ∈ (Z ∩ X ∪ S ∪ L) ∨ x ∈ (X ∩ Y ∪ N ∪ T) := by
  by_cases h : x ∈ Y ∪ Z
  · rcases mem_union.mp h with hy | hz
    · exact .inr (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,hy⟩)))
    · exact .inl (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz,hx⟩)))
  have hp : x ∈ X \ (Y ∪ Z) := mem_sdiff.mpr ⟨hx,h⟩
  rw [split] at hp
  rcases mem_union.mp hp with hl | hn
  · exact .inl (mem_union_right _ hl)
  · exact .inr (mem_union_left _ (mem_union_right _ hn))

/-- Each pair meeting all three rows straddles two colours. -/
private theorem crossColors (W B E A D F : Finset V) (empty : W ∩ B ∩ E = ∅)
    (pa : B ∩ E ⊆ A) (pd : E ∩ W ⊆ D) (pf : W ∩ B ⊆ F)
    (ow : ∀ z, z ∈ W → z ∈ D ∨ z ∈ F)
    (ob : ∀ z, z ∈ B → z ∈ F ∨ z ∈ A)
    (oe : ∀ z, z ∈ E → z ∈ A ∨ z ∈ D)
    (x y : V) (hw : hits x y W) (hb : hits x y B) (he : hits x y E) :
    (x ∈ A ∧ y ∈ D) ∨ (x ∈ D ∧ y ∈ F) ∨ (x ∈ F ∧ y ∈ A) ∨
    (y ∈ A ∧ x ∈ D) ∨ (y ∈ D ∧ x ∈ F) ∨ (y ∈ F ∧ x ∈ A) := by
  have none : ∀ z, z ∈ W → z ∈ B → z ∈ E → False := by
    intro z w b e
    have hz : z ∈ W ∩ B ∩ E := mem_inter.mpr ⟨mem_inter.mpr ⟨w,b⟩,e⟩
    rw [empty] at hz
    exact notMem_empty _ hz
  rcases hw with w | w <;> rcases hb with b | b <;> rcases he with e | e
  · exact (none x w b e).elim
  · have := pf (mem_inter.mpr ⟨w,b⟩)
    have := oe y e
    tauto
  · have := pd (mem_inter.mpr ⟨e,w⟩)
    have := ob y b
    tauto
  · have := pa (mem_inter.mpr ⟨b,e⟩)
    have := ow x w
    tauto
  · have := pa (mem_inter.mpr ⟨b,e⟩)
    have := ow y w
    tauto
  · have := pd (mem_inter.mpr ⟨e,w⟩)
    have := ob x b
    tauto
  · have := pf (mem_inter.mpr ⟨w,b⟩)
    have := oe x e
    tauto
  · exact (none y w b e).elim

/-- The three colour classes before marking in the balance lemma. -/
theorem colors (W B E R : Finset V) (k M : ℤ)
    (empty : W ∩ B ∩ E = ∅)
    (cuts : Finish.Cuts k M (size (W ∪ B ∪ E))
      (size (B ∩ E)) (size (E ∩ W)) (size (B ∩ W))
      (size (W \ (B ∪ E))) (size (B \ (E ∪ W))) (size (E \ (W ∪ B)))
      (size (B ∩ E ∩ R)) (size (E ∩ W ∩ R)) (size (B ∩ W ∩ R))
      (size ((W \ (B ∪ E)) ∩ R)) (size ((B \ (E ∪ W)) ∩ R))
      (size ((E \ (W ∪ B)) ∩ R))) :
    ∃ A D F : Finset V, size A + size D + size F = size (W ∪ B ∪ E) ∧
      size (W ∪ B ∪ E) - 2*M ≤ bal A R ∧
      size (W ∪ B ∪ E) - 2*M ≤ bal D R ∧
      size (W ∪ B ∪ E) - 2*M ≤ bal F R ∧
      ∀ x y, hits x y W → hits x y B → hits x y E →
        ((x ∈ A ∧ y ∈ D) ∨ (x ∈ D ∧ y ∈ F) ∨ (x ∈ F ∧ y ∈ A) ∨
         (y ∈ A ∧ x ∈ D) ∨ (y ∈ D ∧ x ∈ F) ∨ (y ∈ F ∧ x ∈ A)) := by
  rw [inter_comm B W] at cuts
  obtain ⟨r,s,t,hr,hr',hs,hs',ht,ht',a,d,f⟩ :=
    Finish.distribute (by unfold size; omega) cuts
  obtain ⟨L₁,N₁,l₁,n₁,e₁,c₁,b₁,b₁'⟩ := privateColors _ R r ⟨hr,hr'⟩
  obtain ⟨L₂,N₂,l₂,n₂,e₂,c₂,b₂,b₂'⟩ := privateColors _ R s ⟨hs,hs'⟩
  obtain ⟨L₃,N₃,l₃,n₃,e₃,c₃,b₃,b₃'⟩ := privateColors _ R t ⟨ht,ht'⟩
  have ca := colorData W B E R n₂ l₃
  have cd := colorData B E W R n₃ l₁
  have cf := colorData E W B R n₁ l₂
  refine ⟨B ∩ E ∪ N₂ ∪ L₃, E ∩ W ∪ N₃ ∪ L₁, W ∩ B ∪ N₁ ∪ L₂, ?_, ?_, ?_, ?_, ?_⟩
  · have total := cuts.2.2.2.1
    rw [ca.1, cd.1, cf.1]
    omega
  · rw [ca.2,b₂',b₃,bal]
    omega
  · rw [cd.2,b₃',b₁,bal]
    omega
  · rw [cf.2,b₁',b₂,bal]
    omega
  · exact crossColors W B E _ _ _ empty
      (fun _ h => mem_union_left _ (mem_union_left _ h))
      (fun _ h => mem_union_left _ (mem_union_left _ h))
      (fun _ h => mem_union_left _ (mem_union_left _ h))
      (otherColors W B E N₃ L₂ e₁) (otherColors B E W N₁ L₃ e₂)
      (otherColors E W B N₂ L₁ e₃)

end Erdos644.Last

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V]

/-- Extend the compulsory marks on one colour until the balance lies
in the desired two consecutive integer values. -/
private theorem extend_marks (A R : Finset V) (l : ℤ)
    (low : -1 ≤ l) (h : l ≤ bal A R) :
    ∃ T : Finset V, A ∩ R ⊆ T ∧ T ⊆ A ∧
      l ≤ size A - 2*size T ∧ size A - 2*size T ≤ l+1 := by
  have split : size (A \ R) + size (A ∩ R) = size A := by
    unfold size
    exact_mod_cast card_sdiff_add_card_inter A R
  have hn : 0 ≤ size (A ∩ R) := Int.natCast_nonneg _
  have hu : bal A R ≤ size (A \ R) := by unfold bal; omega
  obtain ⟨_, hm, hs, ht⟩ :=
    Finish.marks ⟨low, h, hu⟩ (Int.natCast_nonneg _)
  let m := (bal A R - l)/2
  have bound : m.toNat ≤ (A \ R).card := by
    change m ≤ ((A \ R).card : ℤ) at hm
    omega
  obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq bound
  have disj : Disjoint S (A ∩ R) :=
    Disjoint.mono_left hS (disjoint_sdiff_inter A R)
  refine ⟨S ∪ (A ∩ R), subset_union_right, union_subset
    (hS.trans sdiff_subset) inter_subset_left, ?_⟩
  have count : size (S ∪ (A ∩ R)) = m + size (A ∩ R) := by
    unfold size
    rw [card_union_of_disjoint disj, hcard]
    dsimp [m]
    omega
  rw [count]
  dsimp [m, bal] at *
  omega

private theorem mark_block_size (A X Y Z : Finset V) (h : X ⊆ A) :
    size ((A \ X) ∪ Y ∪ Z) ≤ size A - size X + size Y + size Z := by
  have p := card_sdiff_add_card_eq_card h
  have q := card_union_le (A \ X) Y
  have r := card_union_le ((A \ X) ∪ Y) Z
  unfold size
  omega

/-- Count each colour independently. Overlap between colours can only
reduce the cardinality of a block relative to the sum of its loads. -/
theorem mark_cover (A B C R : Finset V) (M : ℤ)
    (low : 2*M-1 ≤ size A + size B + size C)
    (ha : size A + size B + size C - 2*M ≤ bal A R)
    (hb : size A + size B + size C - 2*M ≤ bal B R)
    (hc : size A + size B + size C - 2*M ≤ bal C R) :
    ∃ U V' W : Finset V, size U ≤ M ∧ size V' ≤ M ∧ size W ≤ M ∧
      ∀ x y, hits x y R →
        ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ C) ∨ (x ∈ C ∧ y ∈ A) ∨
         (y ∈ A ∧ x ∈ B) ∨ (y ∈ B ∧ x ∈ C) ∨ (y ∈ C ∧ x ∈ A)) →
        together x y U ∨ together x y V' ∨ together x y W := by
  have hl : -1 ≤ size A + size B + size C - 2*M := by omega
  obtain ⟨X, aX, xa, cx⟩ := extend_marks A R _ hl ha
  obtain ⟨Y, bY, yb, cy⟩ := extend_marks B R _ hl hb
  obtain ⟨Z, cZ, zc, cz⟩ := extend_marks C R _ hl hc
  have loads := Finish.loads (M := M) (z := size X + size Y + size Z)
    (by omega) cx cy cz
  refine ⟨(A \ X) ∪ Y ∪ Z, (B \ Y) ∪ Z ∪ X, (C \ Z) ∪ X ∪ Y,
    (mark_block_size A X Y Z xa).trans (by omega),
    (mark_block_size B Y Z X yb).trans (by omega),
    (mark_block_size C Z X Y zc).trans (by omega), ?_⟩
  intro x y hit pair
  simp only [Finset.subset_iff, mem_inter] at aX bY cZ
  unfold hits at hit
  simp only [together, mem_union, mem_sdiff]
  grind

end Erdos644.Last

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V]

private theorem bisect_colour (A : Finset V) :
    ∃ L R : Finset V, A = L ∪ R ∧ 2*size L ≤ size A + 1 ∧ 2*size R ≤ size A + 1 := by
  obtain ⟨L, sub, count⟩ := exists_subset_card_eq (Nat.div_le_self A.card 2)
  refine ⟨L, A \ L, ?_, ?_⟩
  · ext x
    simp only [mem_union, mem_sdiff]
    have := @sub x
    tauto
  · unfold size
    rw [card_sdiff_of_subset sub, count]
    omega

/-- Assign complementary masks 12/34, 13/24 and 14/23 to the three colours.
The colours may overlap. Subadditivity bounds each block by the sum of its parts. -/
theorem half_cover (A B C : Finset V) (M : ℤ)
    (small : size A + size B + size C < 2*M-1) :
    ∃ U V' W T : Finset V,
      size U ≤ M ∧ size V' ≤ M ∧ size W ≤ M ∧ size T ≤ M ∧
      ∀ x y, ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ C) ∨ (x ∈ C ∧ y ∈ A) ∨
              (y ∈ A ∧ x ∈ B) ∨ (y ∈ B ∧ x ∈ C) ∨ (y ∈ C ∧ x ∈ A)) →
        together x y U ∨ together x y V' ∨ together x y W ∨ together x y T := by
  have bound (X Y Z : Finset V) (hx : 2*size X ≤ size A + 1)
      (hy : 2*size Y ≤ size B + 1) (hz : 2*size Z ≤ size C + 1) :
      size (X ∪ Y ∪ Z) ≤ M := by
    apply Finish.half_split small
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) Z
    unfold size at *
    omega
  obtain ⟨A₀, A₁, ha, a₀, a₁⟩ := bisect_colour A
  obtain ⟨B₀, B₁, hb, b₀, b₁⟩ := bisect_colour B
  obtain ⟨C₀, C₁, hc, c₀, c₁⟩ := bisect_colour C
  refine ⟨_, _, _, _, bound _ _ _ a₀ b₀ c₀, bound _ _ _ a₀ b₁ c₁,
    bound _ _ _ a₁ b₀ c₁, bound _ _ _ a₁ b₁ c₀, ?_⟩
  intro x y pair
  rw [ha, hb, hc] at pair
  clear * - pair
  simp only [together, mem_union] at pair ⊢
  grind only

end Erdos644.Last

namespace Erdos644.Last
open Finset
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {k : ℕ}

/-- Sections 8 and 9 on actual finite families, conditional only on the
chosen compact triple and the gap at its W from the earlier sections. -/
theorem bound_of_row (hk : 0 < k) (hu : IsUniform H k) (hp : P7 H)
    {W B E : Finset V} (hw : W ∈ H) (hb : B ∈ H) (he : E ∈ H)
    (row : CompactRow k W B E) (gap : GapAt H k W) :
    tau H ≤ (157*k+186)/187 + 1 := by
  by_contra ht
  let M := (157*(k : ℤ)+186)/187+1
  have high : M < (tau H : ℤ) := by dsimp [M]; omega
  obtain ⟨R,hr,cuts⟩ := obtain_cuts hu hk hw hb he row gap high
  obtain ⟨A,D,F,total,ha,hd,hf,cross⟩ := colors W B E R k M row.1 cuts
  by_cases sm : size A + size D + size F < 2*M-1
  · -- Three anchors, plus four actual replies to the binary masks.
    obtain ⟨I,J,L,N,ci,cj,cl,cn,cover⟩ := half_cover A D F M sm
    obtain ⟨P,hp',dp⟩ := avoid high ci
    obtain ⟨Q,hq,dq⟩ := avoid high cj
    obtain ⟨S,hs,ds⟩ := avoid high cl
    obtain ⟨T,ht',dt⟩ := avoid high cn
    obtain ⟨x,y,xw,xb,xe,xp,xq,xs,xt⟩ := seven_hits hp hw hb he hp' hq hs ht'
    rcases cover x y (cross x y xw xb xe) with i | j | l | n
    · exact no_hit dp xp i
    · exact no_hit dq xq j
    · exact no_hit ds xs l
    · exact no_hit dt xt n
  · -- Keep the same R as the fourth anchor. All three replies lie in H.
    rw [← total] at ha hd hf
    obtain ⟨I,J,L,ci,cj,cl,cover⟩ := mark_cover A D F R M (le_of_not_gt sm) ha hd hf
    obtain ⟨P,hp',dp⟩ := avoid high ci
    obtain ⟨Q,hq,dq⟩ := avoid high cj
    obtain ⟨S,hs,ds⟩ := avoid high cl
    obtain ⟨x,y,xw,xb,xe,xr,xp,xq,xs⟩ := seven_hits hp hw hb he hr hp' hq hs
    rcases cover x y xr (cross x y xw xb xe) with i | j | l
    · exact no_hit dp xp i
    · exact no_hit dq xq j
    · exact no_hit ds xs l

end Erdos644.Last

namespace Erdos644.Last.Example
open Finset
-- The six regions in order are BE, EW, BW, W-only, B-only and E-only.
def W : Finset ℕ := Ico 17 61
def B : Finset ℕ := Ico 0 17 ∪ Ico 39 58 ∪ Ico 61 69
def E : Finset ℕ := Ico 0 39 ∪ Ico 69 74
def H : Finset (Finset ℕ) := {W,B,E}

theorem instance44 : IsUniform H 44 ∧ P7 H ∧ CompactRow 44 W B E ∧ GapAt H 44 W := by
  have cw : W.card = 44 := by simp [W]
  have cb : B.card = 44 := by
    unfold B
    rw [card_union_of_disjoint, card_union_of_disjoint]
    · simp
    all_goals simp only [disjoint_left,mem_union,mem_Ico]; intros; omega
  have ce : E.card = 44 := by
    unfold E
    rw [card_union_of_disjoint]
    · simp
    · simp only [disjoint_left,mem_Ico]; intros; omega
  have cbw : size (W ∩ B) = 19 := by
    have eq : W ∩ B = Ico 39 58 := by
      ext x; simp only [W,B,mem_inter,mem_union,mem_Ico]; omega
    rw [eq]; simp [size]
  have cew : size (W ∩ E) = 22 := by
    have eq : W ∩ E = Ico 17 39 := by
      ext x; simp only [W,E,mem_inter,mem_union,mem_Ico]; omega
    rw [eq]; simp [size]
  have cbe : size (B ∩ E) = 17 := by
    have eq : B ∩ E = Ico 0 17 := by
      ext x; simp only [B,E,mem_inter,mem_union,mem_Ico]; omega
    rw [eq]; simp [size]
  have ct : size (W ∪ B ∪ E) = 74 := by
    have eq : W ∪ B ∪ E = Ico 0 74 := by
      ext x; simp only [W,B,E,mem_union,mem_Ico]; omega
    rw [eq]; simp [size]
  have emp : W ∩ B ∩ E = ∅ := by
    ext x; simp [W,B,E]; omega
  refine ⟨?_,?_,?_,?_⟩
  · intro S hs
    simp only [H,mem_insert,mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact cw
    · exact cb
    · exact ce
  · intro S sub _
    refine ⟨{0,17},card_le_two,?_⟩
    intro A ha
    have := sub ha
    simp only [H,mem_insert,mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact ⟨17,by decide,by simp [W]⟩
    · exact ⟨0,by decide,by simp [B]⟩
    · exact ⟨0,by decide,by simp [E]⟩
  · refine ⟨emp,?_,924,924,132,?_,?_,?_⟩
    · rw [inter_comm E W,cew]; decide
    · decide
    · rw [cbe]; decide
    · rw [ct]; decide
  · intro R hr
    simp only [H,mem_insert,mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · rw [inter_self,size,cw]; decide
    · rw [cbw]; decide
    · rw [cew]; decide
end Erdos644.Last.Example

#print axioms Erdos644.Last.seven_hits
#print axioms Erdos644.Last.no_hit
#print axioms Erdos644.Last.avoid
#print axioms Erdos644.Last.leave
#print axioms Erdos644.Last.private_size
#print axioms Erdos644.Last.trace_sum
#print axioms Erdos644.Last.triple_sizes
#print axioms Erdos644.Last.obtain_cuts
#print axioms Erdos644.Last.colors
#print axioms Erdos644.Last.mark_cover
#print axioms Erdos644.Last.half_cover
#print axioms Erdos644.Last.bound_of_row
#print axioms Erdos644.Last.Example.instance44
