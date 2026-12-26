import Erdos644.Defs

/-!
Erdős 644. Intercambio de dos testigos malos. Véase ../exchanges.md.
Las posiciones de la lista A están indexadas por un tipo finito I.
El universo de las parejas distintas es la unión de H, incluso para las dobles.
-/

namespace Erdos644.IntercambioPrivadas

open Finset
open scoped Classical

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]
  {H : Finset (Finset V)} {A : I → Finset V} {i j : I} {T R : Finset V}

def terreno (H : Finset (Finset V)) := H.biUnion id

def filas (A : I → Finset V) := univ.image A

def Reales (H : Finset (Finset V)) (A : I → Finset V) := ∀ i, A i ∈ H

def Bueno (S : Finset (Finset V)) := ∃ T : Finset V, T.card ≤ 2 ∧ IsTransversal S T

def Malo (A : I → Finset V) := ¬ Bueno (filas A)

def cambia (A : I → Finset V) (i : I) (R : Finset V) (h : I) : Finset V :=
  if h = i then R else A h

noncomputable def privadas (H : Finset (Finset V)) (A : I → Finset V) (i : I) :=
  ((terreno H).powersetCard 2).filter fun T => ∀ h, Disjoint T (A h) ↔ h = i

noncomputable def dobles (H : Finset (Finset V)) (A : I → Finset V) (i j : I) :=
  ((terreno H).powersetCard 2).filter fun T => ∀ h, Disjoint T (A h) ↔ h = i ∨ h = j

noncomputable def W (H : Finset (Finset V)) (A : I → Finset V) (i : I) :=
  (privadas H A i).biUnion id

noncomputable def D (H : Finset (Finset V)) (A : I → Finset V) (i j : I) :=
  (dobles H A i j).biUnion id

noncomputable def Z (H : Finset (Finset V)) (A : I → Finset V) (i j : I) :=
  W H A i ∪ D H A i j

omit [DecidableEq I] in
private theorem toca_iff :
    IsTransversal (filas A) T ↔ ∀ h, ¬ Disjoint T (A h) := by
  constructor
  · intro tr h
    exact not_disjoint_iff.mpr (tr _ (mem_image_of_mem A (mem_univ h)))
  · intro tr E he
    obtain ⟨h,_,rfl⟩ := mem_image.mp he
    exact not_disjoint_iff.mp (tr h)

omit [DecidableEq V] [Fintype I] in
private theorem nueva_real (ha : Reales H A) (hr : R ∈ H) : Reales H (cambia A i R) := by
  intro h
  by_cases e : h = i
  · simpa [cambia,e] using hr
  · simpa [cambia,e] using ha h

/-- Cuando T corta todas las filas menos i, su parte dentro del terreno
ya tiene dos puntos. Si tuviera menos, bastaría añadir uno de la fila i. -/
theorem privada_de_resto (ha : Reales H A) (bad : Malo A) (ne : (A i).Nonempty)
    (ct : T.card ≤ 2) (tr : ∀ h, h ≠ i → ¬ Disjoint T (A h)) :
    T ∈ privadas H A i := by
  let U := T ∩ terreno H
  have sub : U ⊆ T := inter_subset_left
  have cu : 2 ≤ U.card := by
    by_contra! hsmall
    obtain ⟨x,hx⟩ := ne
    apply bad
    refine ⟨insert x U, (card_insert_le _ _).trans (by omega), toca_iff.mpr ?_⟩
    intro h
    by_cases e : h = i
    · subst h
      exact not_disjoint_iff.mpr ⟨x,mem_insert_self _ _,hx⟩
    obtain ⟨y,yt,ya⟩ := not_disjoint_iff.mp (tr h e)
    have yg : y ∈ terreno H := mem_biUnion.mpr ⟨A h,ha h,ya⟩
    exact not_disjoint_iff.mpr ⟨y,mem_insert_of_mem (mem_inter.mpr ⟨yt,yg⟩),ya⟩
  have eq : U = T := eq_of_subset_of_card_le sub (ct.trans cu)
  have st : T ⊆ terreno H := eq ▸ (show U ⊆ terreno H from inter_subset_right)
  have c := card_le_card sub
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨st,by omega⟩,fun h => ?_⟩
  constructor
  · exact fun hd => Classical.byContradiction fun nh => tr h nh hd
  · intro eqh
    subst h
    by_contra nd
    apply bad
    refine ⟨T,ct,toca_iff.mpr (fun k => ?_)⟩
    by_cases e : k = i
    · exact e.symm ▸ nd
    · exact tr k e

/-- El veto sobre los extremos de las privadas basta para mantener malo
el testigo, incluso frente a transversales de uno o de cero puntos. -/
theorem conserva (ha : Reales H A) (bad : Malo A) (ne : (A i).Nonempty)
    (dr : Disjoint R (W H A i)) : Malo (cambia A i R) := by
  rintro ⟨T,ct,tr⟩
  have h := toca_iff.mp tr
  have ht := privada_de_resto ha bad ne ct (fun a e => by
    simpa [cambia,e] using h a)
  have sub : T ⊆ W H A i := fun _ hx => mem_biUnion.mpr ⟨T,ht,hx⟩
  have hit : ¬ Disjoint T R := by simpa [cambia] using h i
  exact hit (dr.mono_right sub).symm

/-- Las privadas de la propia posición cambiada quedan exactamente iguales. -/
theorem fijas (ha : Reales H A) (bad : Malo A) (ne : (A i).Nonempty)
    (dr : Disjoint R (W H A i)) :
    privadas H (cambia A i R) i = privadas H A i := by
  ext T
  constructor
  · intro ht
    obtain ⟨hc,hm⟩ := mem_filter.mp ht
    apply privada_de_resto ha bad ne (mem_powersetCard.mp hc).2.le
    intro h e
    simpa [cambia,e] using (mt (hm h).mp e)
  · intro ht
    obtain ⟨hc,hm⟩ := mem_filter.mp ht
    have sub : T ⊆ W H A i := fun _ hx => mem_biUnion.mpr ⟨T,ht,hx⟩
    refine mem_filter.mpr ⟨hc,fun h => ?_⟩
    by_cases e : h = i
    · simp [cambia,e,(dr.mono_right sub).symm]
    · simpa [cambia,e] using hm h

/-- Identidad (2). No precisa minimalidad ni condición sobre R. -/
theorem identidad (ij : i ≠ j) (H : Finset (Finset V)) (A : I → Finset V)
    (R : Finset V) :
    privadas H (cambia A i R) j =
      (privadas H A j ∪ dobles H A i j).filter (fun T => ¬ Disjoint T R) := by
  ext T
  constructor
  · intro ht
    obtain ⟨hc,hm⟩ := mem_filter.mp ht
    have hit : ¬ Disjoint T R := by simpa [cambia,ij] using hm i
    refine mem_filter.mpr ⟨mem_union.mpr ?_,hit⟩
    by_cases di : Disjoint T (A i)
    · right
      refine mem_filter.mpr ⟨hc,fun h => ?_⟩
      by_cases e : h = i
      · simp [e,di]
      · simpa [cambia,e] using hm h
    · left
      refine mem_filter.mpr ⟨hc,fun h => ?_⟩
      by_cases e : h = i
      · simp [e,di,ij]
      · simpa [cambia,e] using hm h
  · intro ht
    obtain ⟨hu,hit⟩ := mem_filter.mp ht
    rcases mem_union.mp hu with ht | ht
    · obtain ⟨hc,hm⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨hc,fun h => ?_⟩
      by_cases e : h = i
      · simp [cambia,e,hit,ij]
      · simpa [cambia,e] using hm h
    · obtain ⟨hc,hm⟩ := mem_filter.mp ht
      refine mem_filter.mpr ⟨hc,fun h => ?_⟩
      by_cases e : h = i
      · simp [cambia,e,hit,ij]
      · simpa [cambia,e] using hm h

#print axioms privada_de_resto
#print axioms conserva
#print axioms fijas
#print axioms identidad

end Erdos644.IntercambioPrivadas

namespace Erdos644.IntercambioPrivadas

open Finset
open scoped Classical

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]
  {H : Finset (Finset V)} {A : I → Finset V} {i j a b : I} {T R : Finset V}

/-- La única comparación necesaria para cambiar i. -/
def MinIntercambio (H : Finset (Finset V)) (A : I → Finset V) (i j : I) :=
  ∀ R ∈ H, Malo (cambia A i R) →
    (privadas H A j).card ≤ (privadas H (cambia A i R) j).card

/-- (3) se deduce de (2), del veto de las privadas de i y de la comparación. -/
theorem balance (ha : Reales H A) (bad : Malo A) (ne : (A i).Nonempty)
    (ij : i ≠ j) (minimo : MinIntercambio H A i j) (hr : R ∈ H)
    (dr : Disjoint R (W H A i)) :
    ((privadas H A j).filter (fun T => Disjoint T R)).card ≤
    ((dobles H A i j).filter (fun T => ¬ Disjoint T R)).card := by
  have cmp := minimo R hr (conserva ha bad ne dr)
  rw [identidad ij, filter_union] at cmp
  have c := cmp.trans (card_union_le _ _)
  have suma := (privadas H A j).card_filter_add_card_filter_not (fun T => Disjoint T R)
  omega

/-- La transversalidad se prueba para cada privada, sin dar por supuesto
que las filas corten Z ni que exista una fila disjunta de Z. -/
theorem transversal (ha : Reales H A) (bad : Malo A) (ne : (A i).Nonempty)
    (ij : i ≠ j) (minimo : MinIntercambio H A i j) (ht : T ∈ privadas H A j) :
    IsTransversal H (Z H A i j ∪ T) := by
  intro R hr
  by_cases dz : Disjoint R (Z H A i j)
  · have dw : Disjoint R (W H A i) := dz.mono_right subset_union_left
    have dd : Disjoint R (D H A i j) := dz.mono_right subset_union_right
    have bal := balance ha bad ne ij minimo hr dw
    have vacio : (dobles H A i j).filter (fun e => ¬ Disjoint e R) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro e he
      obtain ⟨hed,hit⟩ := mem_filter.mp he
      have sub : e ⊆ D H A i j := fun _ hx => mem_biUnion.mpr ⟨e,hed,hx⟩
      exact hit (dd.mono_right sub).symm
    rw [vacio,card_empty] at bal
    have hit : ¬ Disjoint T R := by
      intro d
      have mem : T ∈ (privadas H A j).filter (fun e => Disjoint e R) := mem_filter.mpr ⟨ht,d⟩
      exact (not_lt_of_ge bal) (card_pos.mpr ⟨T,mem⟩)
    obtain ⟨x,xt,xr⟩ := not_disjoint_iff.mp hit
    exact ⟨x,mem_union_right _ xt,xr⟩
  · obtain ⟨x,xr,xz⟩ := not_disjoint_iff.mp dz
    exact ⟨x,mem_union_left _ xz,xr⟩

/-- Minimalidad global del número de posiciones de una lista mala. -/
def Menores (H : Finset (Finset V)) (m : ℕ) :=
  ∀ S ⊆ H, S.card < m → Bueno S

theorem existe_privada (ha : Reales H A) (bad : Malo A) (ne : (A j).Nonempty)
    (men : Menores H (Fintype.card I)) : (privadas H A j).Nonempty := by
  let S := (univ.erase j).image A
  have sub : S ⊆ H := by
    intro E he
    obtain ⟨h,_,rfl⟩ := mem_image.mp he
    exact ha h
  have cs : S.card < Fintype.card I := card_image_le.trans_lt
    (by simpa using card_erase_lt_of_mem (mem_univ j))
  obtain ⟨T,ct,tr⟩ := men S sub cs
  exact ⟨T,privada_de_resto ha bad ne ct (fun h e =>
    not_disjoint_iff.mpr (tr _ (mem_image_of_mem A (mem_erase.mpr ⟨e,mem_univ h⟩))))⟩

/-- Cota (1) en el orden de los naturales, incluso si tau H ≤ 2. -/
theorem cota (ha : Reales H A) (bad : Malo A) (ne : ∀ h, (A h).Nonempty)
    (men : Menores H (Fintype.card I)) (ij : i ≠ j) (minimo : MinIntercambio H A i j) :
    tau H - 2 ≤ (Z H A i j).card := by
  obtain ⟨T,ht⟩ := existe_privada ha bad (ne j) men
  have ct := (mem_powersetCard.mp (mem_filter.mp ht).1).2
  have tr := transversal ha bad (ne i) ij minimo ht
  have up := (tau_le_card tr).trans (card_union_le _ _)
  omega

#print axioms balance
#print axioms transversal
#print axioms existe_privada
#print axioms cota

end Erdos644.IntercambioPrivadas

namespace Erdos644.IntercambioPrivadas

open Finset
open scoped Classical

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]
  {H : Finset (Finset V)} {A : I → Finset V} {i j a b : I}

/-- Prefijo de dos coordenadas del mínimo lexicográfico. Las
coordenadas posteriores a b nunca intervienen en una comparación. -/
def LexDos (H : Finset (Finset V)) (A : I → Finset V) (a b : I) :=
  ∀ B : I → Finset V, Reales H B → Malo B →
    (privadas H A a).card ≤ (privadas H B a).card ∧
    ((privadas H B a).card = (privadas H A a).card →
      (privadas H A b).card ≤ (privadas H B b).card)

private theorem minimiza {α : Type*} (P : α → Prop) (f : α → ℕ)
    (ex : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → f x ≤ f y := by
  have he : ∃ n : ℕ, ∃ x, P x ∧ f x = n := by
    obtain ⟨x,hx⟩ := ex
    exact ⟨f x,x,hx,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec he
  exact ⟨x,hx,fun y hy => eq.le.trans (Nat.find_min' he ⟨y,hy,rfl⟩)⟩

theorem existe_lex (ha : Reales H A) (bad : Malo A) (a b : I) :
    ∃ B, Reales H B ∧ Malo B ∧ LexDos H B a b := by
  let P := fun B : I → Finset V => Reales H B ∧ Malo B
  let f := fun B : I → Finset V => (privadas H B a).card
  let g := fun B : I → Finset V => (privadas H B b).card
  obtain ⟨B,hb,m1⟩ := minimiza P f ⟨A,ha,bad⟩
  obtain ⟨C,⟨hc,eq⟩,m2⟩ := minimiza (fun D => P D ∧ f D = f B) g ⟨B,hb,rfl⟩
  refine ⟨C,hc.1,hc.2,fun D hd bd => ⟨eq.le.trans (m1 D ⟨hd,bd⟩),?_⟩⟩
  intro ed
  exact m2 D ⟨⟨hd,bd⟩,ed.trans eq⟩

/-- Al cambiar la primera posición se conserva exactamente la primera
coordenada, de modo que está disponible la comparación de la segunda. -/
theorem comparacion (ha : Reales H A) (bad : Malo A) (ne : (A i).Nonempty)
    (lex : LexDos H A a b) :
    MinIntercambio H A i (if i = a then b else a) := by
  intro R hr br
  obtain ⟨m1,m2⟩ := lex (cambia A i R) (nueva_real ha hr) br
  by_cases e : i = a
  · subst i
    simp only [↓reduceIte]
    apply m2
    have d : Disjoint R (W H A a) := by
      refine disjoint_left.mpr fun x xr xw => ?_
      obtain ⟨T,ht,xt⟩ := mem_biUnion.mp xw
      obtain ⟨hc,miss⟩ := mem_filter.mp ht
      apply br
      refine ⟨T,(mem_powersetCard.mp hc).2.le,toca_iff.mpr (fun k => ?_)⟩
      by_cases ek : k = a
      · have hit : ¬ Disjoint T R := not_disjoint_iff.mpr ⟨x,xt,xr⟩
        simpa [cambia,ek] using hit
      · simpa [cambia,ek] using (mt (miss k).mp ek)
    rw [fijas ha bad ne d]
  · simpa [e] using m1

/-- Todas las cotas se cumplen sobre la misma lista. -/
def Simultaneo (H : Finset (Finset V)) (A : I → Finset V) (a b : I) : Prop :=
  ∀ i, let j := if i = a then b else a
       (∀ T ∈ privadas H A j, IsTransversal H (Z H A i j ∪ T)) ∧
       tau H - 2 ≤ (Z H A i j).card

theorem simultaneo (ha : Reales H A) (bad : Malo A) (ne : ∀ h, (A h).Nonempty)
    (men : Menores H (Fintype.card I)) (ab : a ≠ b) (lex : LexDos H A a b) :
    Simultaneo H A a b := by
  intro i
  have ij : i ≠ (if i = a then b else a) := by
    by_cases e : i = a
    · simpa [e] using ab
    · simp [e]
  have cmp := comparacion ha bad (ne i) lex
  exact ⟨fun _ ht => transversal ha bad (ne i) ij cmp ht,
    cota ha bad ne men ij cmp⟩

#print axioms existe_lex
#print axioms comparacion
#print axioms simultaneo

end Erdos644.IntercambioPrivadas

namespace Erdos644.IntercambioPrivadas

open Finset
open scoped Classical

variable {V I : Type*} [DecidableEq V] [Fintype I]
  {H : Finset (Finset V)} {A : I → Finset V}

/-- Los testigos malos de longitud mínima, incluidos los obtenidos por
intercambio, no tienen posiciones repetidas. -/
theorem sin_repeticiones (ha : Reales H A) (bad : Malo A)
    (men : Menores H (Fintype.card I)) : Function.Injective A := by
  have sub : filas A ⊆ H := by
    intro E he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact ha i
  have ge : Fintype.card I ≤ (filas A).card :=
    le_of_not_gt (fun h => bad (men _ sub h))
  have eq : (univ.image A).card = (univ : Finset I).card :=
    le_antisymm card_image_le (by
      rw [card_univ]
      unfold filas at ge
      exact ge)
  exact fun _ _ e => card_image_iff.mp eq (mem_univ _) (mem_univ _) e

/-- El tamaño mínimo y la lista minimizante se eligen en toda H. No se
supone que el tamaño sea 8 o 9. Tampoco hace falta uniformidad. -/
theorem testigo (hp : P7 H) (ht : 2 < tau H) :
    ∃ m : ℕ, 8 ≤ m ∧ Menores H m ∧
      ∃ (A : Fin m → Finset V) (a b : Fin m),
        a ≠ b ∧ Reales H A ∧ Malo A ∧ Function.Injective A ∧
        LexDos H A a b ∧ Simultaneo H A a b := by
  have ne : ∀ F ∈ H, F.Nonempty := by
    intro F hf
    obtain ⟨T,_,tr⟩ := hp {F} (singleton_subset_iff.mpr hf) (by simp)
    obtain ⟨x,_,hx⟩ := tr F (mem_singleton_self F)
    exact ⟨x,hx⟩
  have bh : ¬ Bueno H := by
    rintro ⟨T,ct,tr⟩
    exact ht.not_ge ((tau_le_card tr).trans ct)
  obtain ⟨S,⟨sub,bs⟩,mi⟩ := minimiza
    (fun S : Finset (Finset V) => S ⊆ H ∧ ¬ Bueno S) card ⟨H,Subset.rfl,bh⟩
  have m8 : 8 ≤ S.card := by
    by_contra! h
    exact bs (hp S sub (by omega))
  have men : Menores H S.card := by
    intro T st ct
    by_contra bt
    exact ct.not_ge (mi T ⟨st,bt⟩)
  let e : (↥S) ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let A : Fin S.card → Finset V := fun i => (e.symm i).val
  have realA : Reales H A := fun i => sub (e.symm i).property
  have badA : Malo A := by
    rintro ⟨T,ct,tr⟩
    apply bs
    refine ⟨T,ct,fun E he => tr E ?_⟩
    exact mem_image.mpr ⟨e ⟨E,he⟩,mem_univ _,by simp [A]⟩
  let a : Fin S.card := ⟨0,by omega⟩
  let b : Fin S.card := ⟨1,by omega⟩
  have ab : a ≠ b := by simp [a,b]
  obtain ⟨B,hb,bad,lex⟩ := existe_lex realA badA a b
  have shorter : Menores H (Fintype.card (Fin S.card)) := by simpa using men
  exact ⟨S.card,m8,men,B,a,b,ab,hb,bad,sin_repeticiones hb bad shorter,lex,
    simultaneo hb bad (fun i => ne _ (hb i)) shorter ab lex⟩

#print axioms sin_repeticiones
#print axioms testigo

end Erdos644.IntercambioPrivadas
