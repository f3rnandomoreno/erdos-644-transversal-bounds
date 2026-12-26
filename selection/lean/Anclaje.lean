import Fano

/-!
Erdős 644. Ampliaciones que conservan las filas del testigo cuantitativo.
Ejecutar python3 -B verify.py para reelaborar Defs y Fano desde sus fuentes.
-/
namespace Erdos644.Anclaje

open Finset
open scoped Classical
open Fano (vivos)

variable {V : Type*} [DecidableEq V] {H P Q S : Finset (Finset V)}
  {J T R : Finset V} {l k n c : ℕ}

/-- Se pueden vetar los puntos de R por grupos de tamaño a lo sumo c,
evitando T en todas las respuestas. No se suponen respuestas diferentes. -/
theorem grupos (ht : tau H = l+1) (coste : T.card+c ≤ l) (tam : R.card ≤ n*c) :
    ∃ Q ⊆ H, Q.card ≤ n ∧ (∀ F ∈ Q, Disjoint F T) ∧
      ∀ y ∈ R, ∃ F ∈ Q, y ∉ F := by
  induction n generalizing R with
  | zero =>
    have e : R = ∅ := card_eq_zero.mp (by simpa using tam)
    exact ⟨∅,by simp,by simp,by simp,by simp [e]⟩
  | succ n ih =>
    obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (min_le_left R.card c)
    have room : (T ∪ B).card < tau H := (card_union_le _ _).trans_lt (by omega)
    obtain ⟨F,hf,df⟩ := exists_reply room
    have d := card_sdiff_add_card_eq_card hb
    rw [Nat.succ_mul] at tam
    obtain ⟨U,sub,cu,evita,cubre⟩ := ih (R := R \ B) (by omega)
    refine ⟨insert F U,insert_subset hf sub,(card_insert_le _ _).trans (by omega),?_,?_⟩
    · intro E he
      rcases mem_insert.mp he with rfl | he
      · exact df.mono_right subset_union_left
      · exact evita _ he
    · intro y hy
      by_cases yb : y ∈ B
      · exact ⟨F,mem_insert_self _ _,fun yf => disjoint_left.mp df yf (mem_union_right _ yb)⟩
      obtain ⟨E,he,no⟩ := cubre y (mem_sdiff.mpr ⟨hy,yb⟩)
      exact ⟨E,mem_insert_of_mem he,no⟩

/-- El punto que corta J pertenece a vivos. Un segundo punto que corte R
ya no puede cubrir la respuesta que lo veta junto con los vivos. -/
theorem sin_pareja (dr : Disjoint R (vivos P J))
    (evita : ∀ F ∈ Q, Disjoint F (vivos P J)) (cubre : ∀ y ∈ R, ∃ F ∈ Q, y ∉ F) :
    ¬ ∃ X : Finset V, X.card ≤ 2 ∧ IsTransversal (insert J P ∪ insert R Q) X := by
  rintro ⟨X,cx,tr⟩
  have inicial : IsTransversal (insert J P) X := fun E he => tr E (mem_union_left _ he)
  obtain ⟨x,xx,xj⟩ := inicial J (mem_insert_self _ _)
  have xt : x ∈ vivos P J := mem_filter.mpr ⟨xj,X,xx,cx,inicial⟩
  obtain ⟨y,yx,yr⟩ := tr R (mem_union_right _ (mem_insert_self _ _))
  have ne : x ≠ y := fun eq => disjoint_left.mp dr yr (eq ▸ xt)
  have sub : {x,y} ⊆ X := insert_subset xx (singleton_subset_iff.mpr yx)
  have eq := eq_of_subset_of_card_le sub (by simpa only [card_pair ne] using cx)
  obtain ⟨F,hf,nf⟩ := cubre y yr
  obtain ⟨z,zx,zf⟩ := tr F (mem_union_right _ (mem_insert_of_mem hf))
  rw [← eq,mem_insert,mem_singleton] at zx
  rcases zx with rfl | rfl
  · exact disjoint_left.mp (evita F hf) zf xt
  · exact nf zf

/-- m es el máximo de filas adicionales, incluida la primera respuesta R.
Todas las filas nuevas evitan los vivos del ancla original. -/
def Ampliacion (H P : Finset (Finset V)) (J : Finset V) (m : ℕ)
    (S : Finset (Finset V)) : Prop :=
  insert J P ⊆ S ∧ S ⊆ H ∧ (S \ insert J P).card ≤ m ∧
  (∀ E ∈ S \ insert J P, Disjoint E (vivos P J)) ∧
  8 ≤ S.card ∧ S.card ≤ 6+m ∧
  ¬ ∃ X : Finset V, X.card ≤ 2 ∧ IsTransversal S X

/-- La primera respuesta R puede fijarse antes de distribuir sus puntos.
Basta una cota sobre su propio tamaño. -/
theorem desde_respuesta (hp : P7 H) (ht : tau H = l+1)
    (sub : P ⊆ H) (cp : P.card ≤ 5) (hj : J ∈ H) (hr : R ∈ H)
    (dr : Disjoint R (vivos P J)) (coste : (vivos P J).card+c ≤ l) (tam : R.card ≤ n*c) :
    ∃ S, R ∈ S ∧ Ampliacion H P J (n+1) S := by
  obtain ⟨Q,sq,cq,dq,cubre⟩ := grupos ht coste tam
  let S := insert J P ∪ insert R Q
  have bad := sin_pareja dr dq cubre
  have ss : S ⊆ H := union_subset (insert_subset hj sub) (insert_subset hr sq)
  have extras : S \ insert J P ⊆ insert R Q := by
    intro E he
    obtain ⟨es,ep⟩ := mem_sdiff.mp he
    exact (mem_union.mp es).resolve_left ep
  have cr := card_insert_le R Q
  have cj := card_insert_le J P
  have bound : S.card ≤ 6+(n+1) := (card_union_le _ _).trans (by omega)
  have low : 8 ≤ S.card := by
    by_contra! h
    exact bad (hp S ss (by omega))
  refine ⟨S,mem_union_right _ (mem_insert_self _ _),subset_union_left,ss,
    (card_le_card extras).trans (by omega),?_,low,bound,bad⟩
  intro E he
  rcases mem_insert.mp (extras he) with rfl | h
  · exact dr
  · exact dq E h

/-- Versión para cualquier número n de grupos y cualquier familia de rango k. -/
theorem general (hp : P7 H) (ht : tau H = l+1) (hu : RankLE H k)
    (sub : P ⊆ H) (cp : P.card ≤ 5) (hj : J ∈ H)
    (coste : (vivos P J).card+c ≤ l) (tam : k ≤ n*c) :
    ∃ S, Ampliacion H P J (n+1) S := by
  obtain ⟨R,hr,dr⟩ := exists_reply (H := H) (S := vivos P J) (by omega)
  obtain ⟨S,_,ok⟩ := desde_respuesta hp ht sub cp hj hr dr coste ((hu R hr).trans tam)
  exact ⟨S,ok⟩

/-- Cuatro grupos dan a lo sumo cinco filas adicionales. -/
theorem cinco (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (sub : P ⊆ H) (cp : P.card ≤ 5) (hj : J ∈ H)
    (cv : (vivos P J).card ≤ l) (tam : k ≤ 4*(l-(vivos P J).card)) :
    ∃ S, Ampliacion H P J 5 S :=
  general (n := 4) (c := l-(vivos P J).card) (k := k) hp ht
    (fun E he => (hu E he).le) sub cp hj (by omega) tam

#print axioms grupos
#print axioms sin_pareja
#print axioms desde_respuesta
#print axioms general
#print axioms cinco

end Erdos644.Anclaje

namespace Erdos644.Anclaje

open Finset
open scoped Classical
open Fano (vivos MinimoInterior)

variable {V : Type*} [DecidableEq V] {H P : Finset (Finset V)}
  {J : Finset V} {l k n m : ℕ}

def Cota (k l m : ℕ) : Prop :=
  130*m + 4*l ≤ 3*k + 130*(k-2*(l-(k+1)/2)) + 92

/-- La cota entera da m+2l ≤ 2k+1. Por tanto, en la franja indicada,
queda al menos espacio para una cuarta parte de cada fila. -/
theorem capacidad (low : 3*k+2 ≤ 4*l) (top : 8*l ≤ 7*k) (cm : Cota k l m) :
    m+2*l ≤ 2*k+1 ∧ m ≤ l ∧ k ≤ 4*(l-m) := by
  unfold Cota at cm
  have pm : 2*((k+1)/2) = k ∨ 2*((k+1)/2) = k+1 := by omega
  have bound : m+2*l ≤ 2*k+1 := by rcases pm with e | e <;> omega
  omega

/-- El mínimo interior se alcanza. Su cota cuantitativa resulta de Fano,
sin exigir que el testigo elegido en aquel teorema fuese minimizante. -/
theorem minimo (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (low : 3*k+2 ≤ 4*l) (top : 8*l ≤ 7*k) :
    ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H,
      MinimoInterior H (vivos P J).card ∧ Cota k l (vivos P J).card := by
  obtain ⟨Q,sq,cq,K,hk,b⟩ := Fano.testigo_cuantitativo
    (p := (k+1)/2) (r := l-(k+1)/2) hp ht hu rfl (by omega) top
  have ex : ∃ n : ℕ, ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H, (vivos P J).card = n :=
    ⟨_,Q,sq,cq,K,hk,rfl⟩
  obtain ⟨P,sub,cp,J,hj,eq⟩ := Nat.find_spec ex
  have mi : MinimoInterior H (vivos P J).card := by
    intro U su cu E he
    exact eq.le.trans (Nat.find_min' ex ⟨U,su,cu,E,he,rfl⟩)
  have := mi Q sq cq K hk
  exact ⟨P,sub,cp,J,hj,mi,by unfold Cota; omega⟩

/-- Valen las mismas ampliaciones para TODAS las selecciones minimizantes. -/
theorem todo_minimo (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (low : 3*k+2 ≤ 4*l) (top : 8*l ≤ 7*k)
    (sub : P ⊆ H) (cp : P.card ≤ 5) (hj : J ∈ H)
    (mi : MinimoInterior H (vivos P J).card) :
    Cota k l (vivos P J).card ∧ ∃ S, Ampliacion H P J 5 S := by
  obtain ⟨Q,sq,cq,K,hk,_,b⟩ := minimo hp ht hu low top
  have le := mi Q sq cq K hk
  have cm : Cota k l (vivos P J).card := by unfold Cota at b ⊢; omega
  obtain ⟨_,cv,tam⟩ := capacidad low top cm
  exact ⟨cm,cinco hp ht hu sub cp hj cv tam⟩

/-- Testigo anclado de entre ocho y once filas. El ancla alcanza el mínimo
interior global y conserva la desigualdad de testigo_cuantitativo. -/
theorem once (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (low : 3*k+2 ≤ 4*l) (top : 8*l ≤ 7*k) :
    ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H,
      MinimoInterior H (vivos P J).card ∧ Cota k l (vivos P J).card ∧
      ∃ S, Ampliacion H P J 5 S ∧ S.card ≤ 11 := by
  obtain ⟨P,sub,cp,J,hj,mi,cm⟩ := minimo hp ht hu low top
  obtain ⟨_,cv,tam⟩ := capacidad low top cm
  obtain ⟨S,ok⟩ := cinco hp ht hu sub cp hj cv tam
  exact ⟨P,sub,cp,J,hj,mi,cm,S,ok,ok.2.2.2.2.2.1⟩

/-- Si crece el margen, se puede conservar exactamente la misma selección
en ampliaciones de diez o nueve filas, con tres o dos grupos respectivamente. -/
theorem margen (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (low : 3*k+2 ≤ 4*l) (top : 8*l ≤ 7*k)
    (sub : P ⊆ H) (cp : P.card ≤ 5) (hj : J ∈ H) (cm : Cota k l (vivos P J).card) :
    (7*k+3 ≤ 9*l → ∃ S, Ampliacion H P J 4 S ∧ S.card ≤ 10) ∧
    (5*k+2 ≤ 6*l → ∃ S, Ampliacion H P J 3 S ∧ S.card ≤ 9) := by
  obtain ⟨bound,cv,_⟩ := capacidad low top cm
  have rank : RankLE H k := fun E he => (hu E he).le
  constructor
  · intro h
    obtain ⟨S,ok⟩ := general (n := 3) (c := l-(vivos P J).card) hp ht rank
      sub cp hj (by omega) (by omega)
    exact ⟨S,ok,ok.2.2.2.2.2.1⟩
  · intro h
    obtain ⟨S,ok⟩ := general (n := 2) (c := l-(vivos P J).card) hp ht rank
      sub cp hj (by omega) (by omega)
    exact ⟨S,ok,ok.2.2.2.2.2.1⟩

#print axioms capacidad
#print axioms minimo
#print axioms todo_minimo
#print axioms once
#print axioms margen

end Erdos644.Anclaje
