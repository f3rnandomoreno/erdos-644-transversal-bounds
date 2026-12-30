import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases


namespace Cobertura
open Finset
variable {V : Type*} [DecidableEq V] {H : Set (Finset V)} {k T : ℕ}
variable {X Y F D E A B C Q U R I J W : Finset V}

def P7 (H : Set (Finset V)) : Prop :=
  ∀ L : Finset (Finset V), (L : Set (Finset V)) ⊆ H → L.card ≤ 7 →
    ∃ x y : V, ∀ Z ∈ L, x ∈ Z ∨ y ∈ Z

def Resiste (H : Set (Finset V)) (t : ℕ) : Prop :=
  ∀ Z : Finset V, Z.card < t → ∃ D ∈ H, Disjoint D Z

theorem tresCard (A B C : Finset V) :
    (A ∪ B ∪ C).card ≤ A.card + B.card + C.card :=
  (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

end Cobertura

namespace Seis
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
abbrev Idx := Fin 6
abbrev Lista (α : Type*) := Idx → Finset α
variable {R : Lista α} {x : α}
def occ (R : Lista α) (x : α) : Finset Idx := univ.filter (fun i => x ∈ R i)
def base (R : Lista α) : Finset α := univ.biUnion R
def quad (R : Lista α) := (base R).filter fun x => (occ R x).card = 4
def altos (R : Lista α) := (base R).filter fun x => 3 ≤ (occ R x).card
def act (R : Lista α) : Finset Idx := (quad R).biUnion (occ R)
def Corta (H : Set (Finset α)) (R : Lista α) := (∀ i, R i ∈ H) ∧ ∀ x, (occ R x).card ≤ 4
def Minima (H : Set (Finset α)) (R : Lista α) := Corta H R ∧
  ∀ R' : Lista α, Corta H R' → (quad R).card ≤ (quad R').card

@[simp] theorem mem_occ {i : Idx} : i ∈ occ R x ↔ x ∈ R i := by simp [occ]

theorem en_base (p : 0 < (occ R x).card) : x ∈ base R := by
  obtain ⟨i,m⟩ := card_pos.mp p
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_occ.mp m⟩

@[simp] theorem es_quad : x ∈ quad R ↔ (occ R x).card = 4 := by
  simp only [quad,mem_filter]
  exact ⟨And.right,fun e => ⟨en_base (by omega),e⟩⟩

@[simp] theorem es_alto : x ∈ altos R ↔ 3 ≤ (occ R x).card := by
  simp only [altos,mem_filter]
  exact ⟨And.right,fun e => ⟨en_base (by omega),e⟩⟩

theorem existe (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (reg : k ≤ 2*T) :
    ∃ R : Lista α, Minima H R := by
  classical
  obtain ⟨A,a,_⟩ := r ∅ (by simp)
  have ka := un A a
  obtain ⟨X,xa,nx⟩ := exists_subset_card_eq (s := A) (n := k/2) (by omega)
  have nd := card_sdiff_of_subset xa
  obtain ⟨B,b,bx⟩ := r X (by omega)
  obtain ⟨C,c,cx⟩ := r (A \ X) (by omega)
  let R : Lista α := fun i => if i.val < 2 then A else if i.val < 4 then B else C
  have hh : Corta H R := by
    constructor
    · intro i;unfold R;split
      · exact a
      split <;> assumption
    intro x
    by_cases v : x ∈ A
    · by_cases w : x ∈ X
      · have u : x ∉ B := fun f => disjoint_left.mp bx f w
        have sub : occ R x ⊆ (univ : Finset Idx) \ {2,3} := by
          intro i hi
          simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and]
          rintro (rfl|rfl) <;> simp [R,u] at hi
        exact (card_le_card sub).trans (by decide)
      have u : x ∉ C := fun f => disjoint_left.mp cx f (mem_sdiff.mpr ⟨v,w⟩)
      have sub : occ R x ⊆ (univ : Finset Idx) \ {4,5} := by
        intro i hi
        simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and]
        rintro (rfl|rfl) <;> simp [R,u] at hi
      exact (card_le_card sub).trans (by decide)
    have sub : occ R x ⊆ (univ : Finset Idx) \ {0,1} := by
      intro i hi
      simp only [mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and]
      rintro (rfl|rfl) <;> simp [R,v] at hi
    exact (card_le_card sub).trans (by decide)
  have ex : ∃ n, ∃ S : Lista α, Corta H S ∧ (quad S).card = n := ⟨_,R,hh,rfl⟩
  obtain ⟨S,hs,se⟩ := Nat.find_spec ex
  exact ⟨S,hs,fun U hu => by rw [se];exact Nat.find_min' ex ⟨U,hu,rfl⟩⟩

#print axioms existe
end Seis

namespace Seis
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α} {x : α} {i : Idx}

def cambia (R : Lista α) (i : Idx) (F : Finset α) : Lista α :=
  fun j => if j=i then F else R j

theorem cuenta (R : Lista α) (F : Finset α) (i : Idx) (x : α) :
    (occ (cambia R i F) x).card + (if x ∈ R i then 1 else 0) =
    (occ R x).card + (if x ∈ F then 1 else 0) := by
  have eq : (occ (cambia R i F) x).erase i = (occ R x).erase i := by
    ext j
    by_cases v : j=i <;> simp [v,cambia]
  have z (S : Lista α) : ((occ S x).erase i).card + (if x ∈ S i then 1 else 0) =
      (occ S x).card := by
    by_cases a : x ∈ S i
    · simpa [a] using card_erase_add_one (mem_occ.mpr a : i ∈ occ S x)
    · simp [a]
  have t := z (cambia R i F)
  rw [eq,show cambia R i F i = F by simp [cambia]] at t
  have l := z R
  omega

theorem intercambio (r : Resiste H (T+1)) (mn : Minima H R) (ai : i ∈ act R) :
    T ≤ (altos R \ R i).card := by
  obtain ⟨y,yq,yi⟩ := mem_biUnion.mp ai
  have yy := es_quad.mp yq
  have ty := mem_occ.mp yi
  by_contra! no
  obtain ⟨F,f,di⟩ := r (insert y (altos R \ R i)) (by
    have := card_insert_le y (altos R \ R i);omega)
  have veto : ∀ x ∈ F, x ∉ R i → (occ R x).card < 3 := by
    intro x xf xn
    by_contra! big
    exact disjoint_left.mp di xf (mem_insert_of_mem (mem_sdiff.mpr ⟨es_alto.mpr big,xn⟩))
  have small : Corta H (cambia R i F) := by
    constructor
    · intro j;unfold cambia;split
      · exact f
      · exact mn.1.1 _
    intro x
    have eq := cuenta R F i x
    have bound := mn.1.2 x
    by_cases t : x ∈ F
    · by_cases u : x ∈ R i
      · simp [t,u] at eq;omega
      have := veto _ t u
      simp [t,u] at eq;omega
    simp [t] at eq;omega
  have sub : quad (cambia R i F) ⊆ (quad R).erase y := by
    intro x hx
    have new := es_quad.mp hx
    have eq := cuenta R F i x
    have bound := mn.1.2 x
    apply mem_erase.mpr
    constructor
    · intro v;subst x
      have e : y ∉ F := fun l => disjoint_left.mp di l (mem_insert_self _ _)
      simp [ty,e] at eq;omega
    apply es_quad.mpr
    by_cases t : x ∈ F
    · by_cases u : x ∈ R i
      · simp [t,u] at eq;omega
      have := veto _ t u
      simp [t,u] at eq;omega
    simp [t] at eq;omega
  have s := (mn.2 _ small).trans (card_le_card sub)
  have n := card_erase_add_one yq
  omega

#print axioms cuenta
#print axioms intercambio
end Seis

namespace Seis
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α} {x y : α}
def Par (R : Lista α) (x y : α) := ∀ i, x ∈ R i ∨ y ∈ R i
def inact (R : Lista α) := (univ : Finset Idx) \ act R
noncomputable def pago (R : Lista α) : Finset α := by
  classical
  exact (base R).filter fun x => (occ R x).card = 4 ∨
    ((occ R x).card = 2 ∧ ∃ y, Par R x y)

theorem paga : x ∈ pago R ↔ (occ R x).card = 4 ∨
    ((occ R x).card = 2 ∧ ∃ y, Par R x y) := by
  classical
  simp only [pago,mem_filter]
  refine ⟨And.right,fun u => ⟨en_base ?_,u⟩⟩
  rcases u with w|⟨w,_⟩ <;> omega

theorem seis : (univ : Finset Idx).card = 6 := by decide
theorem suma (p : Par R x y) : 6 ≤ (occ R x).card + (occ R y).card := by
  have t : (univ : Finset Idx) ⊆ occ R x ∪ occ R y := by
    intro i _;simpa using p i
  rw [← seis]
  exact (card_le_card t).trans (card_union_le _ _)

theorem incluye (q : y ∈ quad R) : occ R y ⊆ act R :=
  fun _ m => mem_biUnion.mpr ⟨y,q,m⟩

theorem precio_doble (mn : Corta H R) (dx : (occ R x).card = 2) (p : Par R x y) :
    y ∈ quad R ∧ inact R ⊆ occ R x := by
  have q : y ∈ quad R := es_quad.mpr (by have := suma p;have := mn.2 y;omega)
  refine ⟨q,?_⟩
  intro i m
  have iy : y ∉ R i := fun z => (mem_sdiff.mp m).2 (incluye q (mem_occ.mpr z))
  exact mem_occ.mpr ((p i).resolve_right iy)

theorem seis_act (R : Lista α) : (act R).card + (inact R).card = 6 := by
  have z := card_sdiff_add_card_eq_card (subset_univ (act R))
  rw [seis] at z
  unfold inact;omega

set_option maxHeartbeats 1000000 in
theorem precio (mn : Corta H R) (a : 4 ≤ (act R).card) (x : α) :
    3 * (if x ∈ altos R then (act R \ occ R x).card else 0) +
      (act R).card * (if x ∈ pago R then 1 else 0) ≤
    ((act R).card-3)*(occ R x).card + 3*(inact R ∩ occ R x).card := by
  have z := seis_act R
  have m := card_sdiff_add_card_inter (act R) (occ R x)
  have f : (act R ∩ occ R x).card + (inact R ∩ occ R x).card = (occ R x).card := by
    have d : Disjoint (act R ∩ occ R x) (inact R ∩ occ R x) := by
      simp only [inact,disjoint_left,mem_inter,mem_sdiff];tauto
    rw [← card_union_of_disjoint d]
    congr 1
    ext i;simp [inact];tauto
  have b := mn.2 x
  by_cases h : x ∈ altos R
  · rw [ite_eq_left h]
    have g := es_alto.mp h
    rcases (show (occ R x).card = 3 ∨ (occ R x).card = 4 by omega) with w|w
    · have l : x ∉ pago R := by rw [paga,w];simp
      rw [ite_eq_right l,w,Nat.mul_zero];omega
    rw [ite_eq_left (paga.mpr (.inl w)),w,Nat.mul_one];omega
  rw [ite_eq_right h,Nat.mul_zero,Nat.zero_add]
  by_cases v : x ∈ pago R
  · rw [ite_eq_left v,Nat.mul_one]
    obtain u|⟨u,y,p⟩ := paga.mp v
    · exact False.elim (h (es_alto.mpr (by omega)))
    have eq := inter_eq_left.mpr (precio_doble mn u p).2
    rw [eq,u];omega
  simp [v]

#print axioms precio_doble
#print axioms precio
end Seis

namespace Seis
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α}

theorem incidencias (u : ∀ i, (R i).card = k) (I : Finset Idx) :
    ∑ x ∈ base R, (I ∩ occ R x).card = I.card * k := by
  have eq (x : α) : I ∩ occ R x = I.filter (fun i => x ∈ R i) := by ext;simp
  simp_rw [eq,card_filter]
  rw [sum_comm]
  have z (i : Idx) : (base R).filter (fun x => x ∈ R i) = R i := by
    ext x;rw [mem_filter];exact ⟨And.right,fun e => ⟨mem_biUnion.mpr ⟨i,mem_univ _,e⟩,e⟩⟩
  simp_rw [← card_filter,z,u]
  simp

theorem fuera (R : Lista α) :
    ∑ x ∈ base R, (if x ∈ altos R then (act R \ occ R x).card else 0) =
    ∑ i ∈ act R, (altos R \ R i).card := by
  rw [← sum_filter]
  have e : (base R).filter (fun x => x ∈ altos R) = altos R := by
    ext x;rw [mem_filter];exact ⟨And.right,fun t => ⟨mem_filter.mp t |>.1,t⟩⟩
  have z (x : α) : act R \ occ R x = (act R).filter (fun i => x ∉ R i) := by ext;simp
  rw [e]
  simp_rw [z,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← card_filter]
  congr 1;ext;simp

theorem cota (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) : (pago R).card + 3*T ≤ 3*k := by
  classical
  by_cases q : (quad R).Nonempty
  · obtain ⟨x,hx⟩ := q
    have a : 4 ≤ (act R).card := by
      have := card_le_card (incluye hx);rw [es_quad.mp hx] at this;exact this
    have t := sum_le_sum (s := base R) (fun x _ => precio mn.1 a x)
    simp only [sum_add_distrib,← mul_sum] at t
    have u (i : Idx) := un (R i) (mn.1.1 i)
    have all := incidencias u univ
    rw [seis] at all
    simp only [univ_inter] at all
    have eq : (base R).filter (fun i => i ∈ pago R) = pago R := by
      ext i;rw [mem_filter];exact ⟨And.right,fun e => ⟨mem_filter.mp e |>.1,e⟩⟩
    rw [fuera,← card_filter,eq,all,incidencias u (inact R)] at t
    have v := sum_le_sum (s := act R) (fun i g => intercambio r mn g)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at v
    have z := seis_act R
    generalize (act R).card = d at *
    generalize (inact R).card = e at *
    have b : d=4 ∨ d=5 ∨ d=6 := by omega
    rcases b with b|b|b
    · have h : e=2 := by omega
      rw [b,h] at t;rw [b] at v;omega
    · have h : e=1 := by omega
      rw [b,h] at t;rw [b] at v;omega
    · have h : e=0 := by omega
      rw [b,h] at t;rw [b] at v;omega
  have p : pago R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x e
    rcases paga.mp e with l|⟨l,y,f⟩
    · exact q ⟨x,es_quad.mpr l⟩
    · exact q ⟨y,(precio_doble mn.1 l f).1⟩
  rw [p,card_empty];omega

#print axioms incidencias
#print axioms fuera
#print axioms cota
end Seis

namespace Seis
open Finset Cobertura
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α} {x y : α} {F : Finset α}

noncomputable def vivos (H : Set (Finset α)) (R : Lista α) : Finset α := by
  classical
  exact (base R).filter fun x => (occ R x).card = 3 ∧ (∃ y, Par R x y) ∧
    ∃ F ∈ H, Disjoint F (pago R) ∧ x ∈ F

theorem triple (mn : Corta H R) (f : F ∈ H) (dis : Disjoint F (pago R))
    (xf : x ∈ F) (p : Par R x y) : x ∈ vivos H R := by
  classical
  have b := mn.2 x
  have v := mn.2 y
  have n := suma p
  have dd := disjoint_left.mp dis xf
  have g : (occ R x).card = 3 := by
    have e : (occ R x).card ≠ 4 := fun z => dd (paga.mpr (.inl z))
    have l : (occ R x).card ≠ 2 := fun z => dd (paga.mpr (.inr ⟨z,y,p⟩))
    omega
  exact mem_filter.mpr ⟨en_base (by omega),g,⟨y,p⟩,F,f,dis,xf⟩

theorem residual (h : P7 H) (mn : Corta H R) (f : F ∈ H) (dis : Disjoint F (pago R)) :
    ∃ x ∈ F, x ∈ vivos H R := by
  let L := insert F (univ.image R)
  have ss : (L : Set (Finset α)) ⊆ H := by
    intro G g
    rcases mem_insert.mp g with e|w
    · exact e.symm ▸ f
    obtain ⟨i,_,rfl⟩ := mem_image.mp w
    exact mn.1 i
  have card : L.card ≤ 7 := (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans seis.le))
  obtain ⟨x,y,t⟩ := h L ss card
  have p : Par R x y := fun i => t (R i) (mem_insert_of_mem (mem_image_of_mem R (mem_univ i)))
  rcases t F (mem_insert_self _ _) with xf|yf
  · exact ⟨x,xf,triple mn f dis xf p⟩
  exact ⟨y,yf,triple mn f dis yf (fun i => (p i).symm)⟩

theorem principal (h : P7 H) (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (reg : 3*k ≤ 4*T) (tk : T ≤ k) :
    ∃ R : Lista α, Minima H R ∧ (pago R).card + 3*T ≤ 3*k ∧
      T < (pago R).card + (vivos H R).card ∧ 4*T < 3*k + (vivos H R).card ∧
      ∀ W : Finset α, W.card + (pago R).card ≤ T →
       ∃ F ∈ H, Disjoint F (pago R) ∧ Disjoint F W ∧ ∃ x ∈ F, x ∈ vivos H R := by
  obtain ⟨R,mn⟩ := existe r un (by omega)
  have p := cota r un tk mn
  have v : T < (pago R).card + (vivos H R).card := by
    by_contra! no
    obtain ⟨F,f,di⟩ := r (pago R ∪ vivos H R) (lt_of_le_of_lt (card_union_le _ _) (by omega))
    obtain ⟨df,dv⟩ := disjoint_union_right.mp di
    obtain ⟨x,xf,xv⟩ := residual h mn.1 f df
    exact disjoint_left.mp dv xf xv
  refine ⟨R,mn,p,v,by omega,?_⟩
  intro W w
  obtain ⟨F,f,di⟩ := r (pago R ∪ W) (lt_of_le_of_lt (card_union_le _ _) (by omega))
  obtain ⟨df,dw⟩ := disjoint_union_right.mp di
  exact ⟨F,f,df,dw,residual h mn.1 f df⟩

#print axioms triple
#print axioms residual
#print axioms principal
end Seis
namespace Amplitud
open Finset Cobertura Seis
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {A B C D E F M N : Finset α} {R : Lista α}

def ind (S : Finset α) (x : α) : ℕ := if x ∈ S then 1 else 0
def grado (A B C D : Finset α) (x : α) := ind A x + ind B x + ind C x + ind D x
def lista (A B C D E F : Finset α) : Lista α :=
  fun i => match i.val with
    | 0 => A
    | 1 => B
    | 2 => C
    | 3 => D
    | 4 => E
    | _ => F

theorem seisFilas (A B C D E F : Finset α) (x : α) :
    (occ (lista A B C D E F) x).card = grado A B C D x + ind E x + ind F x := by
  have eq : (univ : Finset Idx) = {0,1,2,3,4,5} := by decide
  unfold occ
  rw [card_filter,eq]
  simp [lista,grado,ind,add_assoc]

theorem sumaInd {U A : Finset α} (e : A ⊆ U) : ∑ x ∈ U, ind A x = A.card := by
  unfold ind
  rw [← card_filter]
  congr 1
  ext x
  rw [mem_filter]
  exact ⟨And.right,fun a => ⟨e a,a⟩⟩

variable {Q : Finset α}
theorem recorte {S : Finset α} (sq : S ⊆ Q) (se : Disjoint E S) :
    (Q ∩ E).card + S.card ≤ Q.card := by
  rw [← card_union_of_disjoint (show Disjoint (Q ∩ E) S from
    disjoint_left.mpr fun _ m => disjoint_left.mp se (mem_inter.mp m).2)]
  exact card_le_card (union_subset inter_subset_left sq)

omit [DecidableEq α] in
theorem parte (X : Finset α) {n : ℕ} (size : n ≤ X.card) :
    ∃ S : Finset α, S ⊆ X ∧ S.card = n := by
  obtain ⟨S,_,sub,s⟩ := exists_subsuperset_card_eq (empty_subset X)
    (show (∅ : Finset α).card ≤ n by simp) size
  exact ⟨S,sub,s⟩

theorem prioridad (r : Resiste H (T+1)) (nm : N ⊆ M) :
    ∃ E ∈ H, (M ∩ E).card ≤ M.card-T ∧ (N ∩ E).card ≤ N.card-T := by
  obtain ⟨W,wn,nw⟩ := parte N (min_le_right T _)
  obtain ⟨V,wv,vm,nv⟩ := exists_subsuperset_card_eq (wn.trans nm) (n := min T M.card)
    (by have := card_le_card nm;omega) (min_le_right _ _)
  obtain ⟨E,e,di⟩ := r V (by omega)
  have f := recorte vm di
  have g := recorte wn (di.mono_right wv)
  exact ⟨E,e,by omega,by omega⟩

#print axioms seisFilas
#print axioms sumaInd
#print axioms prioridad
end Amplitud

namespace Presion
open Finset Seis Cobertura Amplitud
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α} {x : α} {F A B C : Finset α}

def triples (R : Lista α) : Finset α :=
  (base R).filter fun x => (occ R x).card = 3

@[simp] theorem es_triple : x ∈ triples R ↔ (occ R x).card = 3 := by
  simp only [triples,mem_filter]
  exact ⟨And.right,fun e => ⟨en_base (by omega),e⟩⟩

end Presion
namespace Ocho
open Finset Seis Cobertura Presion
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α}

def ausencias (R : Lista α) (J : Finset Idx) :=
  ∑ z ∈ triples R, (J \ occ R z).card

theorem unidades (r : Resiste H (T+1)) (mn : Minima H R) :
    (act R).card*T + ausencias R (inact R) + 4*(quad R).card ≤
    (act R).card*(quad R).card+3*(triples R).card := by
  have acti := sum_le_sum (s:=act R) fun i g => intercambio r mn g
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← fuera,← sum_filter] at acti
  have alt : (base R).filter (fun x => x ∈ altos R) = quad R ∪ triples R := by
    ext x;rw [mem_filter,mem_union,es_quad,es_triple,es_alto]
    have := mn.1.2 x
    have := en_base (R:=R) (x:=x)
    grind
  have dj : Disjoint (quad R) (triples R) := by
    simp only [disjoint_left,es_quad,es_triple];grind
  rw [alt,sum_union dj] at acti
  have sq : (∑ x ∈ quad R, (act R \ occ R x).card) + 4*(quad R).card =
      (act R).card*(quad R).card := by
    have u := sum_congr (s₁:=quad R) rfl fun x g => show (act R \ occ R x).card+4=(act R).card by
      have := card_sdiff_add_card_eq_card (incluye g)
      rw [es_quad.mp g] at this;exact this
    rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,mul_comm (quad R).card 4,mul_comm (quad R).card] at u
    exact u
  have sd : (∑ x ∈ triples R, (act R \ occ R x).card) + ausencias R (inact R) =
      3*(triples R).card := by
    unfold ausencias;rw [← sum_add_distrib]
    have u (x : α) (g : x ∈ triples R) :
        (act R \ occ R x).card + (inact R \ occ R x).card = 3 := by
      have eq : act R \ occ R x ∪ (inact R \ occ R x) = univ \ occ R x := by
        ext;simp [inact];tauto
      have di : Disjoint (act R \ occ R x) (inact R \ occ R x) := by
        simp [disjoint_left,inact];grind
      rw [← card_union_of_disjoint di,eq,card_sdiff_of_subset (subset_univ _),seis,es_triple.mp g]
    rw [sum_congr rfl u,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
  omega

theorem inactivas (mn : Minima H R) (un : ∀ F ∈ H, F.card=k) :
    (inact R).card*(triples R).card ≤ ausencias R (inact R) + (inact R).card*k := by
  have u (i : Idx) := un (R i) (mn.1.1 i)
  have su : triples R ⊆ base R := filter_subset _ _
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun x => (inact R ∩ occ R x).card)
    su (fun _ _ _ => Nat.zero_le _)
  rw [incidencias u] at bound
  have m := sum_congr (s₁:=triples R) rfl fun x _ => card_sdiff_add_card_inter (inact R) (occ R x)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm] at m
  unfold ausencias;omega

#print axioms unidades
#print axioms inactivas
end Ocho
namespace Cuaterna
open Finset Seis Cobertura Presion Amplitud
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {A B C D Q M N : Finset α} {R : Lista α}

def zona (A B C D : Finset α) (n : ℕ) :=
  (A ∪ B ∪ C ∪ D).filter (fun x => grado A B C D x = n)

theorem pertenece {z : α} {n : ℕ} (p : 0 < n) :
    z ∈ zona A B C D n ↔ grado A B C D z = n := by
  rw [zona,mem_filter]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  by_contra ng
  simp only [mem_union,not_or] at ng
  unfold grado ind at e
  split_ifs at e <;> grind

theorem dosFilas (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (low : 2*(Q.card+N.card)+M.card ≤ 2*T) :
    ∃ F ∈ H, ∃ G ∈ H, Disjoint F (Q ∪ N) ∧ Disjoint G (Q ∪ N) ∧ Disjoint (F ∩ G) M ∧
      (F ∩ G).card + T ≤ k + Q.card + N.card := by
  let U := Q ∪ N
  obtain ⟨F,f,sz,s⟩ := prioridad (M:=U ∪ M) (N:=U) r subset_union_left
  have us : U.card ≤ Q.card+N.card := card_union_le _ _
  have univSize := card_union_le U M
  have fu : Disjoint F U := Disjoint.symm (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)))
  have bs := card_le_card (show F ∩ M ⊆ (U ∪ M) ∩ F by
    simp only [subset_iff,mem_inter,mem_union];tauto)
  obtain ⟨G,g,fg,vg⟩ := prioridad (M:=U ∪ F) (N:=U ∪ (F ∩ M))
    r (union_subset_union (Subset.refl _) inter_subset_left)
  have vs := card_union_le U (F ∩ M)
  have dv : Disjoint (U ∪ (F ∩ M)) G := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  obtain ⟨gu,mg⟩ := disjoint_union_left.mp dv
  have inc := card_le_card (show F ∩ G ⊆ (U ∪ F) ∩ G from inter_subset_inter_right subset_union_right)
  have ts := card_union_le U F
  rw [un F f] at ts
  refine ⟨F,f,G,g,fu,gu.symm,?_,by omega⟩
  simp only [disjoint_left,mem_inter] at mg ⊢;grind

#print axioms dosFilas
end Cuaterna

namespace Inactivas
open Finset Seis Cobertura Presion Amplitud Ocho
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α} {i j : Idx} {F : Finset α}

def omitidos (R : Lista α) (j : Idx) := triples R \ R j

theorem dos (ij : i ≠ j) (eq : inact R = {i,j}) :
    (act R).card=4 ∧ ausencias R (inact R) =
      (omitidos R i).card + (omitidos R j).card := by
  have hh := seis_act R
  rw [eq,card_insert_of_notMem (by simp [ij]),card_singleton] at hh
  refine ⟨by omega,?_⟩
  have individual (z : α) : ({i,j} \ occ R z : Finset Idx).card =
      (if z ∉ R i then 1 else 0) + (if z ∉ R j then 1 else 0) := by
    rw [← filter_notMem_eq_sdiff,card_filter,sum_insert (by simp [ij]),sum_singleton]
    simp
  unfold ausencias omitidos
  rw [eq]
  simp_rw [individual]
  rw [sum_add_distrib,← card_filter,← card_filter,filter_notMem_eq_sdiff,filter_notMem_eq_sdiff]

theorem conserva (mn : Minima H R) (j0 : j ∈ inact R) (f : F ∈ H)
    (di : Disjoint F (quad R ∪ omitidos R j)) :
    let S := Seis.cambia R j F
    Minima H S ∧ quad S = quad R ∧ inact S = inact R ∧ omitidos S j = omitidos R j := by
  let S := Seis.cambia R j F
  have val (z : α) : (occ S z).card ≤ 4 ∧ (z ∈ quad S ↔ z ∈ quad R) ∧
      (z ∈ omitidos S j ↔ z ∈ omitidos R j) := by
    have old := mn.1.2 z
    have avoid := (disjoint_left.mp di) (a:=z)
    have notin : z ∈ quad R → z ∉ R j :=
      fun q v => (mem_sdiff.mp j0).2 (incluye q (mem_occ.mpr v))
    have step := cuenta R F j z
    have sj : S j = F := by simp [S,Seis.cambia]
    simp only [omitidos,mem_union,mem_sdiff,es_triple,es_quad,sj] at avoid notin ⊢
    unfold S
    by_cases xf : z ∈ F <;> by_cases xj : z ∈ R j <;>
      simp [xf,xj] at avoid notin step ⊢ <;> omega
  have ok : Corta H S := by
    refine ⟨?_,fun z => (val z).1⟩
    intro l;unfold S Seis.cambia;split
    · exact f
    exact mn.1.1 _
  have sq : quad S = quad R := Finset.ext fun z => (val z).2.1
  have ac : act S = act R := by
    unfold act
    rw [sq]
    apply biUnion_congr rfl
    intro z q
    have zj : z ∉ R j := fun v => (mem_sdiff.mp j0).2 (incluye q (mem_occ.mpr v))
    have zf : z ∉ F := fun v => disjoint_left.mp di v (mem_union_left _ q)
    ext l
    by_cases lj : l = j <;> simp [S,Seis.cambia,lj,zj,zf]
  exact ⟨⟨ok,fun L h => by change (quad S).card ≤ _;rw [sq]; exact mn.2 L h⟩,
    sq,by change inact S = _;unfold inact;rw [ac],Finset.ext fun z => (val z).2.2⟩

#print axioms dos
#print axioms conserva
end Inactivas

namespace Inactivas
open Finset Seis Cobertura Presion Amplitud Ocho
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α} {i j : Idx}

theorem cruce (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (ij : i ≠ j) (eq : inact R = {i,j})
    (small : (quad R).card + (omitidos R j).card ≤ T) :
    ∃ S, Minima H S ∧ quad S = quad R ∧ inact S = inact R ∧
        omitidos S j = omitidos R j ∧
        (triples S).card + T ≤ k + (quad S).card + ausencias S (inact S) := by
  let P := omitidos R j
  let U := R i
  let B := quad R ∪ P
  have uk : U.card = k := un _ (mn.1.1 i)
  have size : B.card ≤ (quad R).card + P.card := card_union_le _ _
  obtain ⟨F,f,lim,zero⟩ := prioridad (M:=B ∪ U) (N:=B) r subset_union_left
  have fb : Disjoint F B := Disjoint.symm (disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (show (B ∩ F).card = 0 by change _ + P.card ≤ T at small; omega)))
  let S := Seis.cambia R j F
  have j0 : j ∈ inact R := by rw [eq];simp
  obtain ⟨sm,sq,sj,sp⟩ := conserva mn j0 f fb
  have old : omitidos S j = P := sp
  have eqs : inact S = {i,j} := sj.trans eq
  have card : (U ∩ F).card + T + (P ∩ U).card ≤ (quad R).card + P.card + k := by
    have low := card_le_card (show U ⊆ B ∪ U from subset_union_right)
    have uk' := card_le_card (show U ∩ F ⊆ (B ∪ U) ∩ F by grind)
    have ps := card_le_card (show P ∩ U ⊆ B ∩ U from inter_subset_inter_right subset_union_right)
    have eq1 := card_union_add_card_inter B U
    omega
  have si : S i = U := by simp [S,Seis.cambia,ij,U]
  have sf : S j = F := by simp [S,Seis.cambia]
  have sub : triples S ∩ U ⊆ (P ∩ U) ∪ (U ∩ F) := by
    rw [← old]
    unfold omitidos;rw [sf];grind
  have up := (card_le_card sub).trans (card_union_le _ _)
  have d := card_sdiff_add_card_inter (triples S) U
  refine ⟨S,sm,sq,sj,sp,?_⟩
  rw [(dos ij eqs).2,old,show quad S = _ from sq]
  unfold omitidos;rw [si]
  omega

theorem mejor (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (ij : i ≠ j) (eq : inact R = {i,j})
    (small : (quad R).card + (omitidos R j).card ≤ T) :
    ∃ S, Minima H S ∧ quad S = quad R ∧ inact S = inact R ∧
        omitidos S j = omitidos R j ∧
        5*T ≤ k + (quad R).card + 2*(triples S).card ∧
        7*T ≤ 3*k+3*(quad R).card+2*ausencias S (inact S) := by
  obtain ⟨S,sm,sq,sj,sp,ub⟩ := cruce r un tk mn ij eq small
  have su := unidades r sm
  rw [(dos ij (sj.trans eq)).1,sq] at su
  rw [sq] at ub
  exact ⟨S,sm,sq,sj,sp,by omega,by omega⟩

theorem individual (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (ij : i ≠ j) (eq : inact R = {i,j}) :
    5*T ≤ 3*k + (quad R).card + 2*(omitidos R j).card := by
  by_cases small : (quad R).card + (omitidos R j).card ≤ T
  · obtain ⟨S,sm,_,_,sp,lb,_⟩ := mejor r un tk mn ij eq small
    have sz := card_sdiff_add_card_inter (triples S) (S j)
    have n := card_le_card (show triples S ∩ S j ⊆ S j from inter_subset_right)
    rw [un _ (sm.1.1 j)] at n
    change (omitidos S j).card + _ = _ at sz
    rw [sp] at sz
    omega
  have pq := card_le_card (show quad R ⊆ pago R from fun _ h => paga.mpr (.inl (es_quad.mp h)))
  have := Seis.cota r un tk mn
  omega

#print axioms cruce
#print axioms mejor
#print axioms individual
end Inactivas

namespace Inactivas
open Finset Seis Cobertura Presion Amplitud Ocho
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {R : Lista α}

theorem mejoraTotal (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (pos : 0 < (quad R).card) :
    9*T ≤ 3*k + (quad R).card + 3*(triples R).card ∧
    ∃ S, Minima H S ∧ quad S = quad R ∧ inact S = inact R ∧
      5*T ≤ k + (quad R).card + 2*(triples S).card := by
  obtain ⟨x,g⟩ := card_pos.mp pos
  have a := card_le_card (incluye g)
  rw [es_quad.mp g] at a
  have l := unidades r mn
  have b := inactivas mn un
  have e := seis_act R
  have pq := card_le_card (show quad R ⊆ pago R from fun _ h => paga.mpr (.inl (es_quad.mp h)))
  have ub := Seis.cota r un tk mn
  have cases : (act R).card=4 ∨ (act R).card=5 ∨ (act R).card=6 := by omega
  rcases cases with c|c|c
  · have j : (inact R).card=2 := by omega
    obtain ⟨i,u,ne,eq⟩ := card_eq_two.mp j
    have li := individual r un tk mn ne eq
    have lu := individual r un tk mn ne.symm (eq.trans (pair_comm i u))
    rw [c,(dos ne eq).2] at l
    refine ⟨by omega,?_⟩
    by_cases small : (quad R).card + (omitidos R u).card ≤ T
    · obtain ⟨S,sm,sq,sj,_,lo,_⟩ := mejor r un tk mn ne eq small
      exact ⟨S,sm,sq,sj,lo⟩
    exact ⟨R,mn,rfl,rfl,by omega⟩
  · have j : (inact R).card=1 := by omega
    rw [c] at l;rw [j] at b
    exact ⟨by omega,R,mn,rfl,rfl,by omega⟩
  · rw [c] at l
    exact ⟨by omega,R,mn,rfl,rfl,by omega⟩

#print axioms mejoraTotal
end Inactivas

namespace Transferencia
open Finset Seis Cobertura Presion Amplitud Cuaterna Ocho
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {A B C D Q M N : Finset α} {R : Lista α}


theorem presionNueva (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (pos : 0 < (quad R).card) (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H)
    (quadEq : Q = zona A B C D 4) (tresEq : N = zona A B C D 3) (dosEq : M = zona A B C D 2)
    (eq : Q.card=(quad R).card) (low : 2*(Q.card+N.card)+M.card ≤ 2*T) :
    7*T ≤ 3*k+3*Q.card+4*N.card+2*M.card := by
  obtain ⟨F,f,G,g,fu,gu,mg,fg⟩ := dosFilas r un tk low
  let S := lista A B C D F G
  have val (x : α) : (occ S x).card ≤ 4 ∧
      ((occ S x).card=4 ↔ x ∈ Q) ∧
      ((occ S x).card=3 → x ∈ N ∪ M ∪ (F ∩ G)) := by
    have ban := (disjoint_left.mp fu) (a:=x)
    have ban' := (disjoint_left.mp gu) (a:=x)
    have gap := (disjoint_left.mp mg) (a:=x)
    have bound : grado A B C D x ≤ 4 := by unfold grado ind;split_ifs <;> omega
    unfold S;rw [seisFilas]
    clear * - ban ban' gap bound quadEq tresEq dosEq
    simp only [quadEq,tresEq,dosEq,mem_union,mem_inter,pertenece (by decide : 0<4),
      pertenece (by decide : 0<3),pertenece (by decide : 0<2),ind] at ban ban' gap ⊢
    by_cases xf : x ∈ F <;> by_cases xg : x ∈ G <;>
      simp [xf,xg] at ban ban' gap ⊢ <;> omega
  have ok : Corta H S := by
    constructor
    · intro i;unfold S lista;split <;> assumption
    exact fun x => (val x).1
  have same : quad S = Q := by ext x;rw [es_quad,(val x).2.1]
  have sub : triples S ⊆ N ∪ M ∪ (F ∩ G) := fun x hx => (val x).2.2 (es_triple.mp hx)
  have ub := (card_le_card sub).trans (tresCard N M (F ∩ G))
  have sm : Minima H S := ⟨ok,fun L h => by rw [same,eq];exact mn.2 L h⟩
  have nsub : N ⊆ triples S := by
    intro x hx
    have xf := disjoint_right.mp fu (mem_union_right Q hx)
    have xg := disjoint_right.mp gu (mem_union_right Q hx)
    have nx := (pertenece (by decide : 0<3)).mp (tresEq ▸ hx : x ∈ zona A B C D 3)
    rw [es_triple]
    unfold S;rw [seisFilas,nx];simp [ind,xf,xg]
  have sf : S 4 = F := rfl
  have sg : S 5 = G := rfl
  have pair : inact S = {4,5} := by
    have incl : ({4,5} : Finset Idx) ⊆ inact S := by
      intro i m
      refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
      intro v
      obtain ⟨x,q,h⟩ := mem_biUnion.mp v
      rw [same] at q
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl
      · exact disjoint_left.mp fu (mem_occ.mp h) (mem_union_left _ q)
      exact disjoint_left.mp gu (mem_occ.mp h) (mem_union_left _ q)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (quad S).card by rw [same,eq];exact pos)
    have zz := card_le_card (incluye hz)
    rw [es_quad.mp hz] at zz
    have ss := seis_act S
    exact (eq_of_subset_of_card_le incl (by
      rw [show ({4,5} : Finset Idx).card=2 by decide];omega)).symm
  have both := Inactivas.dos (by decide : (4 : Idx) ≠ 5) pair
  have press := unidades r sm
  rw [both.1,both.2,Inactivas.omitidos,Inactivas.omitidos,sf,sg] at press
  have dis : Disjoint N (F ∪ G) := disjoint_union_right.mpr
    ⟨fu.symm.mono_left subset_union_right,gu.symm.mono_left subset_union_right⟩
  let X := triples S
  have nx := card_sdiff_add_card_eq_card nsub
  have xx := card_union_add_card_inter (X ∩ F) (X ∩ G)
  have ss := card_le_card (show (X ∩ F) ∪ (X ∩ G) ⊆ X \ N by
    simp only [disjoint_left,mem_union] at dis;grind)
  have rr := card_le_card (show (X ∩ F) ∩ (X ∩ G) ⊆ F ∩ G by grind)
  have l := card_sdiff_add_card_inter X F
  have v := card_sdiff_add_card_inter X G
  unfold X at *
  omega

theorem universal (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (pos : 0 < (quad R).card) (a : A ∈ H) (b : B ∈ H)
    (c : C ∈ H) (d : D ∈ H) (eq : (zona A B C D 4).card=(quad R).card) :
    7*T ≤ 3*k+3*(quad R).card+4*(zona A B C D 3).card+2*(zona A B C D 2).card := by
  by_cases low : 2*((zona A B C D 4).card+(zona A B C D 3).card)+(zona A B C D 2).card ≤ 2*T
  · have := presionNueva r un tk mn pos a b c d rfl rfl rfl eq low
    omega
  have pq := card_le_card (show quad R ⊆ pago R from fun _ h => paga.mpr (.inl (es_quad.mp h)))
  have := Seis.cota r un tk mn
  omega
#print axioms presionNueva
#print axioms universal
end Transferencia
namespace NucleoMenor
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {A B C D E F M N Q : Finset α} {R : Lista α}

theorem niveles (a : A.card=k) (b : B.card=k) (c : C.card=k) (d : D.card=k) :
    ∃ M N : Finset α, N ⊆ M ∧ (A ∩ B ∩ C ∩ D) ⊆ N ∧
      (A ∪ B ∪ C ∪ D).card + M.card + N.card + (A ∩ B ∩ C ∩ D).card = 4*k ∧
      ∀ x, grado A B C D x ≤ 4 ∧ (x ∈ M ↔ 2 ≤ grado A B C D x) ∧
        (x ∈ N ↔ 3 ≤ grado A B C D x) ∧ (x ∈ A ∩ B ∩ C ∩ D ↔ 4 ≤ grado A B C D x) := by
  let U := A ∪ B ∪ C ∪ D
  let M := U.filter fun x => 2 ≤ grado A B C D x
  let N := U.filter fun x => 3 ≤ grado A B C D x
  let Q := A ∩ B ∩ C ∩ D
  have lim (x : α) : grado A B C D x ≤ 4 ∧ (x ∈ U ↔ 1 ≤ grado A B C D x) ∧
      (x ∈ Q ↔ 4 ≤ grado A B C D x) := by
    simp only [U,Q,mem_union,mem_inter,grado,ind]
    split_ifs <;> first | omega | tauto
  have att (x : α) : grado A B C D x ≤ 4 ∧ (x ∈ M ↔ 2 ≤ grado A B C D x) ∧
      (x ∈ N ↔ 3 ≤ grado A B C D x) ∧ (x ∈ Q ↔ 4 ≤ grado A B C D x) := by
    refine ⟨(lim x).1,?_,?_,(lim x).2.2⟩ <;> simp only [M,N,mem_filter,(lim x).2.1] <;> omega
  have nm : N ⊆ M := fun i g => (att i).2.1.mpr (by have := (att i).2.2.1.mp g;omega)
  have qn : Q ⊆ N := fun i g => (att i).2.2.1.mpr (by have := (lim i).2.2.mp g;omega)
  refine ⟨M,N,nm,qn,?_,att⟩
  have eq : ∑ x ∈ U, (1 + ind M x + ind N x + ind Q x) = ∑ x ∈ U, grado A B C D x := by
    refine sum_congr rfl ?_
    intro x hx
    have lo := (lim x).2.1.mp hx
    have hi := (att x).1
    simp only [ind,(att x).2.1,(att x).2.2.1,(att x).2.2.2]
    split_ifs <;> omega
  unfold grado at eq
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  rw [sumaInd (show M ⊆ U from filter_subset _ _),sumaInd (show N ⊆ U from filter_subset _ _),
      sumaInd (show Q ⊆ U from qn.trans (filter_subset _ _)),
      sumaInd (show A ⊆ U by unfold U;grind),sumaInd (show B ⊆ U by unfold U;grind),
      sumaInd (show C ⊆ U by unfold U;grind),sumaInd (show D ⊆ U by unfold U;grind),a,b,c,d] at eq
  change U.card + M.card + N.card + Q.card = _
  omega

theorem seleccion (r : Resiste H (T+1)) (qn : Q ⊆ N) (nm : N ⊆ M) (qt : Q.card ≤ T) :
    ∃ E ∈ H, Disjoint Q E ∧ (M ∩ E).card ≤ M.card-T ∧ (N ∩ E).card ≤ N.card-T := by
  let H' := {E | E ∈ H ∧ Disjoint Q E}
  have r' : Resiste H' (T-Q.card+1) := by
    intro W sw
    have := card_union_le Q W
    obtain ⟨E,e,de⟩ := r (Q ∪ W) (by omega)
    rw [disjoint_union_right] at de
    exact ⟨E,⟨e,de.1.symm⟩,de.2⟩
  obtain ⟨E,⟨hE,di⟩,l,t⟩ := prioridad (M:=M \ Q) (N:=N \ Q) r' (by grind)
  have eq (X : Finset α) : X \ Q ∩ E = X ∩ E := by
    simp only [disjoint_left] at di
    ext x;grind
  have := card_sdiff_add_card_eq_card qn
  have := card_sdiff_add_card_eq_card (qn.trans nm)
  rw [eq] at l t
  exact ⟨E,hE,di,by omega,by omega⟩

set_option maxHeartbeats 1300000 in
theorem amplitud (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (a : A ∈ H) (b : B ∈ H) (c : C ∈ H) (d : D ∈ H) (mn : Minima H R)
    (qt : (quad R).card ≤ T) (small : (A ∩ B ∩ C ∩ D).card < (quad R).card) :
    (A ∪ B ∪ C ∪ D).card + 2*T + (quad R).card ≤ 4*k := by
  by_contra! contra
  let Q := A ∩ B ∩ C ∩ D
  change Q.card < (quad R).card at small
  obtain ⟨M,N,nm,qn,cuenta,att⟩ := niveles (un A a) (un B b) (un C c) (un D d)
  change _ + M.card + N.card + Q.card = 4*k at cuenta
  obtain ⟨E,e,di,em,en'⟩ := seleccion r qn nm (by change Q.card ≤ T;omega)
  let J := Q ∪ (N ∩ E)
  let S := N ∪ (M ∩ E)
  have js : J ⊆ S := union_subset (qn.trans subset_union_left)
    (inter_subset_left.trans subset_union_left)
  obtain ⟨F,f,fs,fj⟩ := prioridad r js
  have le := card_le_card nm
  have je : J.card ≤ Q.card + (N.card-T) :=
    (card_union_le _ _).trans (Nat.add_le_add_left en' _)
  have dj : Disjoint J F := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have val (x : α) : (occ (lista A B C D E F) x).card ≤ 4 ∧
      ((occ (lista A B C D E F) x).card = 4 → x ∈ J ∪ (S ∩ F)) := by
    obtain ⟨gx,mx,nx,qx⟩ := att x
    have db := (disjoint_left.mp dj) (a := x)
    have da := (disjoint_left.mp di) (a := x)
    rw [seisFilas]
    change x ∈ Q ↔ _ at qx
    change x ∈ Q → _ at da
    simp only [J,S,mem_union,mem_inter,nx,mx,qx,ind] at da db ⊢
    clear * - gx da db
    by_cases xe : x ∈ E <;> by_cases xf : x ∈ F <;> simp [xe,xf] at da db ⊢ <;> omega
  have ok : Corta H (lista A B C D E F) := by
    constructor
    · intro i;unfold lista;split <;> assumption
    exact fun x => (val x).1
  have sub : quad (lista A B C D E F) ⊆ J ∪ (S ∩ F) :=
    fun x hx => (val x).2 (es_quad.mp hx)
  have pay := (mn.2 _ ok).trans ((card_le_card sub).trans (card_union_le _ _))
  have meet : N ∩ (M ∩ E) = N ∩ E := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,nm h.1,h.2⟩⟩
  have t := card_union_add_card_inter N (M ∩ E)
  rw [meet] at t
  have limit : S.card + J.card ≤ N.card + (M ∩ E).card + Q.card := by
    have z := card_union_le Q (N ∩ E)
    unfold S J;omega
  clear * - cuenta le je limit fs pay em small qt contra
  omega

#print axioms niveles
#print axioms seleccion
#print axioms amplitud
end NucleoMenor

namespace Pressure
open Finset Cobertura Seis Amplitud Cuaterna
variable {α : Type*} [DecidableEq α] {T k : ℕ} {H : Set (Finset α)}
variable {A B C D : Finset α} {R : Lista α}

theorem every (h : P7 H) (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (tk : T ≤ k) (mn : Minima H R) :
    (pago R).card + 3*T ≤ 3*k ∧
    T < (pago R).card + (vivos H R).card ∧ 4*T < 3*k + (vivos H R).card ∧
    ∀ W : Finset α, (pago R ∪ W).card ≤ T →
       ∃ F ∈ H, Disjoint F (pago R ∪ W) ∧ ∃ x ∈ F, x ∈ vivos H R := by
  have p := cota r un tk mn
  have v : T < (pago R).card + (vivos H R).card := by
    by_contra! no
    obtain ⟨F,f,di⟩ := r (pago R ∪ vivos H R) (Nat.lt_succ_iff.mpr ((card_union_le _ _).trans no))
    obtain ⟨df,dv⟩ := disjoint_union_right.mp di
    obtain ⟨x,xf,xv⟩ := residual h mn.1 f df
    exact disjoint_left.mp dv xf xv
  refine ⟨p,v,by omega,?_⟩
  intro W w
  obtain ⟨F,f,di⟩ := r _ (Nat.lt_succ_iff.mpr w)
  exact ⟨F,f,di,residual h mn.1 f (disjoint_union_right.mp di).1⟩

theorem unionBound (r : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k) (tk : T ≤ k)
    (mn : Minima H R) (pos : 0 < (quad R).card) (a : A ∈ H) (b : B ∈ H)
    (c : C ∈ H) (d : D ∈ H) (eq : (A ∩ B ∩ C ∩ D).card=(quad R).card) :
    2*(A ∪ B ∪ C ∪ D).card + 7*T + 3*(quad R).card ≤ 11*k := by
  obtain ⟨M,N,_,_,count,att⟩ := NucleoMenor.niveles (un A a) (un B b) (un C c) (un D d)
  let Q := A ∩ B ∩ C ∩ D
  have qz : zona A B C D 4 = Q := by
    ext x
    rw [pertenece (by decide : 0<4), (att x).2.2.2]
    have := (att x).1
    omega
  have aux (n : ℕ) (X : Finset α) (p : 0<n)
      (hx : ∀ x, x ∈ X ↔ n ≤ grado A B C D x)
      (Y : Finset α) (hy : ∀ x, x ∈ Y ↔ n+1 ≤ grado A B C D x) :
      X.card = (zona A B C D n).card + Y.card := by
    have e : X = zona A B C D n ∪ Y := by
      ext x
      rw [hx,mem_union,pertenece p,hy]
      omega
    rw [e,card_union_of_disjoint]
    simp only [disjoint_left,pertenece p,hy]
    omega
  have s := aux 2 M (by decide) (fun x => (att x).2.1) N (fun x => (att x).2.2.1)
  have t := aux 3 N (by decide) (fun x => (att x).2.2.1) Q (fun x => (att x).2.2.2)
  have h := Transferencia.universal r un tk mn pos a b c d (qz ▸ eq : (zona A B C D 4).card=(quad R).card)
  unfold Q at t
  omega
#print axioms every
#print axioms unionBound
end Pressure
