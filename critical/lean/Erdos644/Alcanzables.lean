-- A Fano cut, exchanges and accessible edges.
import Erdos644.Defs

namespace Erdos644.Corte
open Finset
variable {V : Type*} [DecidableEq V]

def Libre (a b c d e f g : Prop) : Prop :=
  ¬ (a ∧ b ∧ c) ∧ ¬ (a ∧ d ∧ e) ∧ ¬ (a ∧ f ∧ g) ∧
  ¬ (b ∧ d ∧ f) ∧ ¬ (b ∧ e ∧ g) ∧ ¬ (c ∧ d ∧ g) ∧ ¬ (c ∧ e ∧ f)

theorem fano {a b c d e f g i j l m n o p : Prop}
    (hx : Libre a b c d e f g) (hy : Libre i j l m n o p)
    (h1 : a ∨ i) (h2 : b ∨ j) (h3 : c ∨ l) (h4 : d ∨ m)
    (h5 : e ∨ n) (h6 : f ∨ o) (h7 : g ∨ p) : False := by
  unfold Libre at hx hy
  grind

private theorem par {S : Finset (Finset V)} {T : Finset V}
    (hA : A ∈ S) (ht : T.card ≤ 2) (h : IsTransversal S T) :
    ∃ x y : V, ∀ E ∈ S, x ∈ E ∨ y ∈ E := by
  obtain ⟨x, hx, _⟩ := h A hA
  let : Nonempty V := ⟨x⟩
  have hs : (T.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := card_le_one_iff_subset_singleton.mp hs
  refine ⟨x, y, fun E hE => ?_⟩
  obtain ⟨z, hz, hzE⟩ := h E hE
  by_cases e : z = x
  · exact Or.inl (e ▸ hzE)
  · have ez : z = y := mem_singleton.mp (hy (mem_erase.mpr ⟨e, hz⟩))
    exact Or.inr (ez ▸ hzE)

variable {H : Finset (Finset V)} {U : Finset V} {r : ℕ}

def Cubre (H : Finset (Finset V)) (U : Finset V) (r : ℕ) (D : Finset V) : Prop :=
  ∀ E ∈ H, (E \ U).card ≤ r → ∃ x ∈ D, x ∈ E

theorem corte (hp : P7 H) (P : Fin 7 → Finset V)
    (bloq : ∀ x ∈ U, Libre (x ∉ P 0) (x ∉ P 1) (x ∉ P 2) (x ∉ P 3)
      (x ∉ P 4) (x ∉ P 5) (x ∉ P 6)) :
    ∃ i : Fin 7, ∃ Z : Finset V, Disjoint Z U ∧ Z.card ≤ 3*r ∧
      Cubre H U r (P i ∪ Z) := by
  by_contra hn
  have elige (i : Fin 7) (Z : Finset V) (hz : Disjoint Z U)
      (hc : Z.card ≤ 3*r) :
      ∃ E ∈ H, (E \ U).card ≤ r ∧ Disjoint E (P i) ∧ Disjoint E Z := by
    have no : ¬ Cubre H U r (P i ∪ Z) := fun h => hn ⟨i,Z,hz,hc,h⟩
    unfold Cubre at no
    push Not at no
    obtain ⟨E,he,hc',h⟩ := no
    exact ⟨E,he,hc',disjoint_left.mpr fun x hx hx' => h x (mem_union_left _ hx') hx,
      disjoint_left.mpr fun x hx hx' => h x (mem_union_right _ hx') hx⟩
  have ext (Y : Finset V) : Disjoint (Y \ U) U :=
    disjoint_left.mpr fun _ hy hu => (mem_sdiff.mp hy).2 hu
  obtain ⟨A,ha,ca,pa,_⟩ := elige 0 ∅ (by simp) (by simp)
  obtain ⟨B,hb,cb,pb,ab⟩ := elige 1 (A \ U) (ext A) (by omega)
  obtain ⟨C,hc,cc,pc,_⟩ := elige 2 (A \ U) (ext A) (by omega)
  let Z := ((A \ U) ∪ (B \ U)) ∪ (C \ U)
  have hz : Disjoint Z U := by simp [Z, ext]
  have cz : Z.card ≤ 3*r := by
    have h1 := card_union_le (A \ U) (B \ U)
    have h2 := card_union_le ((A \ U) ∪ (B \ U)) (C \ U)
    unfold Z
    omega
  obtain ⟨D,hd,_,pd,zd⟩ := elige 3 Z hz cz
  obtain ⟨E,he,_,pe,ze⟩ := elige 4 Z hz cz
  obtain ⟨F,hf,_,pf,zf⟩ := elige 5 Z hz cz
  obtain ⟨G,hg,_,pg,zg⟩ := elige 6 Z hz cz
  have libre (x : V) : Libre (x ∈ A) (x ∈ B) (x ∈ C) (x ∈ D)
      (x ∈ E) (x ∈ F) (x ∈ G) := by
    by_cases h : x ∈ U
    · have h0 := bloq x h
      have h1 := (fun (hxx : x ∈ A) => disjoint_left.mp pa hxx)
      have h2 := (fun (hxx : x ∈ B) => disjoint_left.mp pb hxx)
      have h3 := (fun (hxx : x ∈ C) => disjoint_left.mp pc hxx)
      have h4 := (fun (hxx : x ∈ D) => disjoint_left.mp pd hxx)
      have h5 := (fun (hxx : x ∈ E) => disjoint_left.mp pe hxx)
      have h6 := (fun (hxx : x ∈ F) => disjoint_left.mp pf hxx)
      have h7 := (fun (hxx : x ∈ G) => disjoint_left.mp pg hxx)
      unfold Libre at h0 ⊢
      grind only
    · have h1 := (fun (hxx : x ∈ B) => disjoint_left.mp ab hxx)
      have h4 := (fun (hxx : x ∈ D) => disjoint_left.mp zd hxx)
      have h5 := (fun (hxx : x ∈ E) => disjoint_left.mp ze hxx)
      have h6 := (fun (hxx : x ∈ F) => disjoint_left.mp zf hxx)
      have h7 := (fun (hxx : x ∈ G) => disjoint_left.mp zg hxx)
      simp only [Z, mem_union, mem_sdiff, h, not_false_eq_true, and_true] at h1 h4 h5 h6 h7
      unfold Libre
      grind only
  let S : Finset (Finset V) := {A, B, C, D, E, F, G}
  have sub : S ⊆ H := by simp [S, insert_subset_iff, ha, hb, hc, hd, he, hf, hg]
  have size : S.card ≤ 7 := (card_insert_le _ _).trans (Nat.succ_le_succ card_le_six)
  obtain ⟨T, ht, tr⟩ := hp S sub size
  obtain ⟨x, y, hit⟩ := par (A := A) (by simp [S]) ht tr
  exact fano (libre x) (libre y) (hit A (by simp [S])) (hit B (by simp [S]))
    (hit C (by simp [S])) (hit D (by simp [S])) (hit E (by simp [S]))
    (hit F (by simp [S])) (hit G (by simp [S]))

end Erdos644.Corte

namespace Erdos644.Corte
open Finset
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}

def grupos (i : Fin 7) : Finset (Fin 7) :=
  ![{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}] i

private theorem tope : ∀ i, (grupos i).card = 3 := by decide
private theorem lineas : ∀ j : Fin 7, Libre (j ∉ grupos 0) (j ∉ grupos 1)
    (j ∉ grupos 2) (j ∉ grupos 3) (j ∉ grupos 4) (j ∉ grupos 5) (j ∉ grupos 6) := by
  unfold Libre
  decide

theorem reparto (S : Finset V) :
    ∃ P : Fin 7 → Finset V, (∀ i, P i ⊆ S) ∧
      (∀ i, (P i).card ≤ 3*((S.card+6)/7)) ∧
      ∀ x ∈ S, Libre (x ∉ P 0) (x ∉ P 1) (x ∉ P 2) (x ∉ P 3)
        (x ∉ P 4) (x ∉ P 5) (x ∉ P 6) := by
  classical
  let b := (S.card+6)/7
  obtain ⟨f⟩ : Nonempty (S ↪ Fin 7 × Fin b) :=
    Function.Embedding.nonempty_of_card_le (by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      unfold b
      omega)
  let A (i : Fin 7) := S.attach.filter (fun x => (f x).1 ∈ grupos i)
  let P (i : Fin 7) := (A i).image Subtype.val
  refine ⟨P, ?_, ?_, ?_⟩
  · intro i x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  · intro i
    have le : (A i).card ≤ ((grupos i) ×ˢ (univ : Finset (Fin b))).card :=
      card_le_card_of_injOn f (fun y hy =>
        mem_product.mpr ⟨(mem_filter.mp hy).2, mem_univ _⟩) f.injective.injOn
    rw [card_product, tope, card_univ, Fintype.card_fin] at le
    exact card_image_le.trans le
  · intro x hx
    have incl (i : Fin 7) (h : x ∉ P i) : (f ⟨x,hx⟩).1 ∉ grupos i := by
      intro hi
      exact h (mem_image.mpr ⟨⟨x,hx⟩, mem_filter.mpr ⟨mem_attach _ _,hi⟩,rfl⟩)
    have h := lineas (f ⟨x,hx⟩).1
    have h0 := incl 0
    have h1 := incl 1
    have h2 := incl 2
    have h3 := incl 3
    have h4 := incl 4
    have h5 := incl 5
    have h6 := incl 6
    unfold Libre at h ⊢
    grind only

theorem fuerza (hp : P7 H) (T E : Finset V) (x : V)
    (r g : ℕ) (ht : T.card + 1 = tau H)
    (margen : 3*E.card + 21*r + 7*g + 40 ≤ 4*tau H) :
    ∃ D : Finset V, x ∈ D ∧ D.card + g ≤ tau H ∧
      (D \ T).card ≤ 3*((E.card+6)/7)+3*r+1 ∧
      ∀ F ∈ H, Disjoint F D → r < (F \ (T ∪ E)).card := by
  obtain ⟨A,sa,ca,la⟩ := reparto T
  obtain ⟨B,_,cb,lb⟩ := reparto E
  let P (i : Fin 7) := A i ∪ B i
  have bloq (v : V) (hv : v ∈ T ∪ E) :
      Libre (v ∉ P 0) (v ∉ P 1) (v ∉ P 2) (v ∉ P 3)
        (v ∉ P 4) (v ∉ P 5) (v ∉ P 6) := by
    simp only [P,mem_union,Libre]
    rcases mem_union.mp hv with h|h
    · have h' := la _ h
      unfold Libre at h'
      grind only
    · have h' := lb _ h
      unfold Libre at h'
      grind only
  obtain ⟨i,Z,_,cz,cover⟩ := corte (r := r) hp P bloq
  let D := insert x (P i ∪ Z)
  have dx : x ∈ D := mem_insert_self _ _
  have aux : D ⊆ A i ∪ insert x (B i ∪ Z) := by
    intro v hv
    simp only [D,P,mem_insert,mem_union] at hv ⊢
    tauto
  have bnd := (card_insert_le x (B i ∪ Z)).trans
    (Nat.succ_le_succ (card_union_le _ _))
  refine ⟨D,dx,?_,?_,?_⟩
  · have le := (card_le_card aux).trans (card_union_le _ _)
    have at' := ca i
    have be := cb i
    omega
  · have sub : D \ T ⊆ insert x (B i ∪ Z) := by
      intro v hv
      obtain ⟨hd,hnot⟩ := mem_sdiff.mp hv
      exact (mem_union.mp (aux hd)).resolve_left fun ha => hnot (sa i ha)
    have le := card_le_card sub
    have be := cb i
    omega
  · intro F hf hd
    by_contra! h
    obtain ⟨v,hv,hf'⟩ := cover F hf h
    exact disjoint_left.mp hd hf' (mem_insert_of_mem hv)

end Erdos644.Corte

namespace Erdos644.Recorrido

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {Q S T : Finset V}

def Final (H : Finset (Finset V)) (Q S : Finset V) : Prop :=
  ∀ E ∈ H, Disjoint E S → Disjoint E Q

inductive Camino (H : Finset (Finset V)) (Q : Finset V) :
    Finset V → Finset V → ℕ → Prop where
  | fin {S : Finset V} (hs : S.card < tau H) : Camino H Q S S 0
  | paso {S T E : Finset V} {x y : V} {n : ℕ}
      (hs : S.card < tau H) (he : E ∈ H) (hd : Disjoint E S)
      (hx : x ∈ E) (hxq : x ∈ Q) (hy : y ∈ S) (hyq : y ∉ Q)
      (resto : Camino H Q (insert x (S.erase y)) T n) : Camino H Q S T (n+1)

theorem siguiente (hq : Q.card ≤ S.card) (h : ¬ Final H Q S) :
    ∃ E ∈ H, Disjoint E S ∧ ∃ x ∈ E, x ∈ Q ∧ ∃ y ∈ S, y ∉ Q ∧
      (insert x (S.erase y)).card = S.card ∧
      (Q \ insert x (S.erase y)).card + 1 = (Q \ S).card := by
  unfold Final at h
  push Not at h
  obtain ⟨E, he, hd, hn⟩ := h
  obtain ⟨x, hx, hxq⟩ := not_disjoint_iff.mp hn
  have hxs : x ∉ S := disjoint_left.mp hd hx
  have salida : ∃ y ∈ S, y ∉ Q := by
    by_contra neg
    push Not at neg
    have sub : S ⊆ Q.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨fun e => hxs (e ▸ hy), neg y hy⟩
    have := card_le_card sub
    rw [card_erase_of_mem hxq] at this
    have := card_pos.mpr (show Q.Nonempty from ⟨x, hxq⟩)
    omega
  obtain ⟨y, hy, hyq⟩ := salida
  refine ⟨E, he, hd, x, hx, hxq, y, hy, hyq, ?_, ?_⟩
  · have no : x ∉ S.erase y := fun h => hxs (mem_erase.mp h).2
    rw [card_insert_of_notMem no, card_erase_of_mem hy]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨y, hy⟩)
  · have eq : Q \ insert x (S.erase y) = (Q \ S).erase x := by
      ext z
      simp only [mem_sdiff, mem_insert, mem_erase]
      grind
    have hmem : x ∈ Q \ S := mem_sdiff.mpr ⟨hxq, hxs⟩
    rw [eq, card_erase_of_mem hmem]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨x, hmem⟩)

private theorem acotado (n : ℕ) (hq : Q.card ≤ S.card) (hs : S.card < tau H)
    (pend : (Q \ S).card ≤ n) :
    ∃ T m, Camino H Q S T m ∧ m ≤ n ∧ T.card = S.card ∧ Final H Q T := by
  induction n generalizing S with
  | zero =>
    refine ⟨S, 0, .fin hs, le_rfl, rfl, ?_⟩
    by_contra h
    obtain ⟨_, _, _, _, _, _, _, _, _, _, dec⟩ := siguiente hq h
    omega
  | succ n ih =>
    by_cases h : Final H Q S
    · exact ⟨S, 0, .fin hs, Nat.zero_le _, rfl, h⟩
    obtain ⟨E, he, hd, x, hx, hxq, y, hy, hyq, size, dec⟩ := siguiente hq h
    obtain ⟨T, m, path, bound, ct, done⟩ :=
      ih (S := insert x (S.erase y)) (by omega) (by omega) (by omega)
    exact ⟨T, m+1, .paso hs he hd hx hxq hy hyq path, Nat.succ_le_succ bound,
      ct.trans size, done⟩

theorem recorrido (hq : Q.card ≤ S.card) (hs : S.card < tau H) :
    ∃ T m, Camino H Q S T m ∧ m ≤ (Q \ S).card ∧ T.card = S.card ∧
      Final H Q T ∧ ∃ E ∈ H, Disjoint E T := by
  obtain ⟨T, m, path, bound, ct, done⟩ := acotado _ hq hs le_rfl
  exact ⟨T, m, path, bound, ct, done, exists_reply (ct.trans_lt hs)⟩

end Erdos644.Recorrido

namespace Erdos644.Alcanzables
open Finset Recorrido
variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
variable {T E S Q D F : Finset V} {x : V} {g r : ℕ}

theorem permanece {n : ℕ} (p : Camino H Q T S n) (hx : x ∈ T) (hq : x ∈ Q) :
    x ∈ S := by
  induction p with
  | fin => exact hx
  | @paso S' T' E' z y n' _ _ _ _ _ _ hyq _ ih =>
    exact ih (mem_insert_of_mem (mem_erase.mpr ⟨fun e => hyq (e ▸ hq),hx⟩))

def Primero (H : Finset (Finset V)) (Q T E : Finset V) (x : V)
    (S : Finset V) (n : ℕ) : Prop :=
  E ∈ H ∧ Disjoint E T ∧ x ∈ E ∧ x ∈ Q ∧
  ∃ y ∈ T, y ∉ Q ∧ Camino H Q (insert x (T.erase y)) S n

theorem dirigido (he : E ∈ H) (hd : Disjoint E T) (hx : x ∈ E)
    (ht : T.card + 1 = tau H) (hxq : x ∈ Q) (cq : Q.card ≤ T.card) :
    ∃ S n, Primero H Q T E x S n ∧ Camino H Q T S (n+1) ∧
      n+1 ≤ (Q \ T).card ∧ S.card = T.card ∧ x ∈ S ∧ Final H Q S ∧
      ∃ F ∈ H, Disjoint F S := by
  have hxt := disjoint_left.mp hd hx
  have salida : ∃ y ∈ T, y ∉ Q := by
    by_contra hn
    push Not at hn
    have sub : T ⊆ Q.erase x := fun v hv =>
      mem_erase.mpr ⟨fun h => hxt (h ▸ hv),hn v hv⟩
    have := card_le_card sub
    rw [card_erase_of_mem hxq] at this
    have := card_pos.mpr (show Q.Nonempty from ⟨x,hxq⟩)
    omega
  obtain ⟨y,hy,hyq⟩ := salida
  let A := insert x (T.erase y)
  have size : A.card = T.card := by
    have n : x ∉ T.erase y := fun h => hxt (mem_erase.mp h).2
    unfold A
    rw [card_insert_of_notMem n,card_erase_of_mem hy]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨y,hy⟩)
  have dec : (Q \ A).card + 1 = (Q \ T).card := by
    have eq : Q \ A = (Q \ T).erase x := by
      ext z
      simp only [A,mem_sdiff,mem_erase,mem_insert]
      grind only
    rw [eq,card_erase_of_mem (mem_sdiff.mpr ⟨hxq,hxt⟩)]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hxq,hxt⟩⟩)
  obtain ⟨S,n,p,cn,cs,hf,hit⟩ :=
    recorrido (H:=H) (S:=A) (Q:=Q) (by omega) (by omega)
  exact ⟨S,n,⟨he,hd,hx,hxq,y,hy,hyq,p⟩,
    Camino.paso (by omega) he hd hx hxq hy hyq p,
    by omega,cs.trans size,permanece p (mem_insert_self _ _) hxq,hf,hit⟩

def Llega (H : Finset (Finset V)) (T E : Finset V) (x : V) (D : Finset V)
    (g : ℕ) (F : Finset V) : Prop :=
  ∃ Q S n, D ⊆ Q ∧ Primero H Q T E x S n ∧ Camino H Q T S (n+1) ∧
    n+1 ≤ (D \ T).card + (g-1) ∧ S.card = T.card ∧ x ∈ S ∧ Final H Q S ∧ Disjoint F S

theorem intercambio_P7 (hp : P7 H) (he : E ∈ H) (hd : Disjoint E T) (hx : x ∈ E)
    (ht : T.card + 1 = tau H) (hg : 1 ≤ g)
    (margen : 3*E.card + 21*r + 7*g + 40 ≤ 4*tau H) :
    ∃ D : Finset V, ∃ A : Finset (Finset V), x ∈ D ∧ D.card + g ≤ tau H ∧
      (D \ T).card ≤ 3*((E.card+6)/7)+3*r+1 ∧ A ⊆ H ∧ g ≤ tau A ∧
      ∀ F ∈ A, r < (F \ (T ∪ E)).card ∧ Llega H T E x D g F := by
  classical
  obtain ⟨D,hxD,cd,cj,lejos⟩ := Corte.fuerza hp T E x r g ht margen
  let A := H.filter (Llega H T E x D g)
  refine ⟨D,A,hxD,cd,cj,filter_subset _ _,?_,?_⟩
  · have existe : ∃ n, ∃ P : Finset V, IsTransversal A P ∧ P.card = n := by
      have hh : ∃ M : Finset V, IsTransversal H M := by
        by_contra hn
        have empty : {n : ℕ | ∃ M : Finset V, IsTransversal H M ∧ M.card = n} = ∅ := by
          ext n
          simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
          rintro ⟨M,hm,_⟩
          exact hn ⟨M,hm⟩
        unfold tau at ht
        rw [empty, Nat.sInf_empty] at ht
        omega
      obtain ⟨M,hm⟩ := hh
      exact ⟨M.card,M,fun F hF => hm F (mem_filter.mp hF).1,rfl⟩
    obtain ⟨P,hP,cP⟩ : ∃ P, IsTransversal A P ∧ P.card = tau A :=
      Nat.sInf_mem (s:={n : ℕ | ∃ M, IsTransversal A M ∧ M.card = n}) existe
    by_contra! h
    let Q := D ∪ P
    have sub : D ⊆ Q := subset_union_left
    have cq : Q.card ≤ T.card := by
      have := card_union_le D P
      unfold Q
      omega
    obtain ⟨S,n,first,p,cn,cs,xx,fin,F,hF,hdis⟩ :=
      dirigido he hd hx ht (sub hxD) cq
    have sub' : Q \ T ⊆ (D \ T) ∪ P := by
      intro v hv
      simp only [Q,mem_sdiff,mem_union] at hv ⊢
      tauto
    have bound := (card_le_card sub').trans (card_union_le _ _)
    have hfa : F ∈ A :=
      mem_filter.mpr ⟨hF,Q,S,n,sub,first,p,by omega,cs,xx,fin,hdis⟩
    obtain ⟨z,hz,hzF⟩ := hP F hfa
    exact disjoint_left.mp (fin F hF hdis) hzF (mem_union_right _ hz)
  · intro F hF
    obtain ⟨hf,arr⟩ := mem_filter.mp hF
    refine ⟨lejos F hf ?_,arr⟩
    obtain ⟨Q,S,n,sub,_,_,_,_,_,fin,hdis⟩ := arr
    exact Disjoint.mono_right sub (fin F hf hdis)

theorem escala (hp : P7 H) (he : E ∈ H) (hd : Disjoint E T) (hx : x ∈ E)
    (ht : T.card + 1 = tau H) (margen : 3*E.card + 68 ≤ 4*tau H) :
    let b := (4*tau H - 3*E.card - 40)/28
    ∃ D : Finset V, ∃ A : Finset (Finset V), x ∈ D ∧ D.card + b ≤ tau H ∧
      (D \ T).card ≤ 3*((E.card+6)/7)+3*b+1 ∧ A ⊆ H ∧ b ≤ tau A ∧
      ∀ F ∈ A, b < (F \ (T ∪ E)).card ∧ Llega H T E x D b F := by
  let b := (4*tau H - 3*E.card - 40)/28
  exact intercambio_P7 (r:=b) (g:=b) hp he hd hx ht
    (by unfold b; omega) (by unfold b; omega)

end Erdos644.Alcanzables
