import Erdos644.Defs

/-!
Erdős 644. Una línea de Fano y siete respuestas.
Referencia: ../selection.md. En Lean las posiciones son 0,...,6.
-/
namespace Erdos644.Fano

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {A F B C D W R Z : Finset V} {l d : ℕ}

def linea : Fin 7 → Finset (Fin 7) :=
  ![{0,1,2}, {0,3,4}, {0,5,6}, {1,3,5}, {1,4,6}, {2,3,6}, {2,4,5}]

def Contiene (P : Fin 7 → Prop) : Prop := ∃ j, ∀ i ∈ linea j, P i

def Excepcional (P : Fin 7 → Prop) : Prop :=
  (P 0 ∨ P 1 ∨ P 2) ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6

/-- La clase excepcional contiene por sí sola una línea, a saber 145, 246 o 347. -/
theorem excepcional {P : Fin 7 → Prop} (hp : Excepcional P) : Contiene P := by
  obtain ⟨h0 | h1 | h2, h3, h4, h5, h6⟩ := hp
  · exact ⟨1, by simp [linea, h0, h3, h4]⟩
  · exact ⟨3, by simp [linea, h1, h3, h5]⟩
  · exact ⟨5, by simp [linea, h2, h3, h6]⟩

theorem corte : ∀ a b, ∃ i, i ∈ linea a ∧ i ∈ linea b := by decide

/-- El primer punto pertenece a una fila. Si no basta, obtenemos el segundo
en una fila que omite al primero. Admitimos que el segundo sea redundante. -/
theorem sin_transversal (G : Fin 7 → Finset V)
    (aus : ∀ x : V, Contiene (fun i => x ∉ G i))
    {T : Finset V} (ct : T.card ≤ 2) (tr : IsTransversal (univ.image G) T) : False := by
  have hit (i : Fin 7) := tr (G i) (mem_image_of_mem G (mem_univ i))
  obtain ⟨x, hx, _⟩ := hit 0
  obtain ⟨a, ha⟩ := aus x
  obtain ⟨i, hi, _⟩ := corte a a
  obtain ⟨y, hy, hyi⟩ := hit i
  have hxy : x ≠ y := fun eq => ha i hi (eq.symm ▸ hyi)
  have sub : {x,y} ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
  have eq := eq_of_subset_of_card_le sub (by simpa only [card_pair hxy] using ct)
  obtain ⟨b, hb⟩ := aus y
  obtain ⟨j, hja, hjb⟩ := corte a b
  obtain ⟨z, hz, hzj⟩ := hit j
  rw [← eq, mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ha j hja hzj
  · exact hb j hjb hzj

/-- Las siete filas pueden repetirse. La imagen de G tiene a lo sumo siete
elementos y es precisamente la subfamilia a la que se aplica P7. -/
theorem siete (hp : P7 H) (G : Fin 7 → Finset V) (hg : ∀ i, G i ∈ H)
    (aus : ∀ x : V, Contiene (fun i => x ∉ G i) ∨ Excepcional (fun i => x ∉ G i)) :
    False := by
  have sub : univ.image G ⊆ H := by
    intro E hE
    obtain ⟨i, _, rfl⟩ := mem_image.mp hE
    exact hg i
  have c : (univ.image G).card ≤ 7 := card_image_le.trans (by simp)
  obtain ⟨T, ct, tr⟩ := hp _ sub c
  exact sin_transversal G (fun x => (aus x).elim id excepcional) ct tr

#print axioms corte
#print axioms sin_transversal
#print axioms siete

end Erdos644.Fano

namespace Erdos644.Fano

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {A F B C D S W : Finset V} {l d : ℕ}

private theorem ultima (ht : tau H = l + 1)
    (cs : S.card ≤ 11*d+3) (cw : W.card + 11*d+3 ≤ l) :
    ∃ G ∈ H, Disjoint G (W ∪ S) :=
  exists_reply ((card_union_le W S).trans_lt (by omega))

/-- Las tres primeras filas evitan sus vetos. Fuera del reparto X ∪ E,
o bien faltan las tres, o bien falta alguna de ellas y el punto pertenece a S.
Las cuatro respuestas restantes se obtienen con la propiedad de tau. -/
theorem cuatro (hp : P7 H) (ht : tau H = l + 1)
    (W : Fin 7 → Finset V) (P : Finset V)
    (reparte : ∀ x ∈ P, Contiene (fun i => x ∈ W i))
    (hB : B ∈ H) (hC : C ∈ H) (hD : D ∈ H)
    (aB : Disjoint B (W 0)) (aC : Disjoint C (W 1)) (aD : Disjoint D (W 2))
    (cl : ∀ x ∉ P, (x ∉ B ∧ x ∉ C ∧ x ∉ D) ∨ (x ∈ S ∧ (x ∉ B ∨ x ∉ C ∨ x ∉ D)))
    (cs : S.card ≤ 11*d+3) (cw : ∀ i : Fin 7, 3 ≤ i.val → (W i).card + 11*d+3 ≤ l) :
    False := by
  obtain ⟨E, hE, aE⟩ := ultima ht cs (cw 3 (by decide))
  obtain ⟨F, hF, aF⟩ := ultima ht cs (cw 4 (by decide))
  obtain ⟨G, hG, aG⟩ := ultima ht cs (cw 5 (by decide))
  obtain ⟨K, hK, aK⟩ := ultima ht cs (cw 6 (by decide))
  let filas : Fin 7 → Finset V := ![B,C,D,E,F,G,K]
  have evita : ∀ i, Disjoint (filas i) (W i) := by
    intro i
    fin_cases i
    · exact aB
    · exact aC
    · exact aD
    · exact aE.mono_right subset_union_left
    · exact aF.mono_right subset_union_left
    · exact aG.mono_right subset_union_left
    · exact aK.mono_right subset_union_left
  apply siete hp filas
  · intro i
    fin_cases i <;> simp [filas, hB, hC, hD, hE, hF, hG, hK]
  intro x
  by_cases hx : x ∈ P
  · obtain ⟨j, hj⟩ := reparte x hx
    exact Or.inl ⟨j, fun i hi hi' => disjoint_left.mp (evita i) hi' (hj i hi)⟩
  rcases cl x hx with ⟨nb,nc,nd⟩ | ⟨xs,prim⟩
  · exact Or.inl ⟨0, by simp [linea, filas, nb, nc, nd]⟩
  · exact Or.inr ⟨prim,
      fun he => disjoint_left.mp aE he (mem_union_right _ xs),
      fun hf => disjoint_left.mp aF hf (mem_union_right _ xs),
      fun hg => disjoint_left.mp aG hg (mem_union_right _ xs),
      fun hk => disjoint_left.mp aK hk (mem_union_right _ xs)⟩

#print axioms cuatro

end Erdos644.Fano

namespace Erdos644.Fano

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {A F B C D I U R₁ R₂ R₃ : Finset V} {l d : ℕ}

def excepciones (I U B C D : Finset V) : Finset V :=
  ((B ∩ I) ∪ (C ∩ I) ∪ (D ∩ I)) ∪ ((B \ U) ∪ (C \ U) ∪ (D \ U))

/-- En el interior basta que las dos primeras trazas sean disjuntas.
Fuera de U, la tercera fila evita la intersección exterior de las dos primeras. -/
theorem clasifica (bc : Disjoint (B ∩ (A ∩ F)) (C ∩ (A ∩ F)))
    (dd : Disjoint D ((B \ (A ∪ F)) ∩ (C \ (A ∪ F)))) :
    ∀ x ∉ (A \ F) ∪ (F \ A), (x ∉ B ∧ x ∉ C ∧ x ∉ D) ∨
      (x ∈ excepciones (A ∩ F) (A ∪ F) B C D ∧ (x ∉ B ∨ x ∉ C ∨ x ∉ D)) := by
  intro x hx
  by_cases hit : x ∈ B ∨ x ∈ C ∨ x ∈ D
  · right
    by_cases h : x ∈ A ∪ F
    · have hI : x ∈ A ∩ F := by
        simp only [mem_union, mem_sdiff, mem_inter] at h hx ⊢
        tauto
      refine ⟨mem_union_left _ ?_, ?_⟩
      · simp only [mem_union, mem_inter, hI, and_true]
        tauto
      · by_cases xb : x ∈ B
        · exact Or.inr (Or.inl (fun xc =>
            disjoint_left.mp bc (mem_inter.mpr ⟨xb,hI⟩) (mem_inter.mpr ⟨xc,hI⟩)))
        · exact Or.inl xb
    · refine ⟨mem_union_right _ ?_, ?_⟩
      · simp only [mem_union, mem_sdiff, h, not_false_eq_true, and_true] at *
        tauto
      · by_contra! hAll
        exact disjoint_left.mp dd hAll.2.2 (mem_inter.mpr
          ⟨mem_sdiff.mpr ⟨hAll.1,h⟩, mem_sdiff.mpr ⟨hAll.2.1,h⟩⟩)
  · left
    tauto

/-- El sobrecoste q de la tercera traza exterior se cancela al contar la unión. -/
theorem coste (bI : (B ∩ I).card ≤ d+1) (cI : (C ∩ I).card ≤ d+1)
    (dI : (D ∩ I).card ≤ d+1 + ((B \ U) ∩ (C \ U)).card)
    (bZ : (B \ U).card ≤ 2*d) (cZ : (C \ U).card ≤ 2*d)
    (dZ : (D \ U).card ≤ 2*d + ((B \ U) ∩ (C \ U)).card) :
    (excepciones I U B C D).card ≤ 11*d+3 := by
  have q := (card_le_card (inter_subset_left : (B \ U) ∩ (C \ U) ⊆ B \ U)).trans bZ
  have ci := card_union_le (B ∩ I) (C ∩ I)
  have ci' := card_union_le ((B ∩ I) ∪ (C ∩ I)) (D ∩ I)
  have cz := card_union_add_card_inter (B \ U) (C \ U)
  have cz' := card_union_le ((B \ U) ∪ (C \ U)) (D \ U)
  exact (card_union_le _ _).trans (by omega)

#print axioms clasifica
#print axioms coste

end Erdos644.Fano

namespace Erdos644.Fano

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {A F X Y W G R Q : Finset V} {k l m M h d n : ℕ}

abbrev Cruce (H : Finset (Finset V)) (m M h : ℕ) : Prop :=
  ∀ A ∈ H, ∀ J ∈ H, ∀ F ∈ H,
    (J ∩ A).card < m → (A ∩ F).card < M → ((J \ A) \ F).card ≤ h

private theorem amplia (sub : X ⊆ Y) (cx : X.card ≤ n) (cy : n ≤ Y.card) :
    ∃ T ⊆ Y, X ⊆ T ∧ T.card = n := by
  obtain ⟨S, hs, cs⟩ := exists_subset_card_eq
    (show n - X.card ≤ (Y \ X).card by rw [card_sdiff_of_subset sub]; omega)
  have ds : Disjoint X S := (sdiff_disjoint : Disjoint (Y \ X) X).symm.mono_right hs
  refine ⟨X ∪ S, union_subset sub (hs.trans sdiff_subset), subset_union_left, ?_⟩
  rw [card_union_of_disjoint ds]
  omega

private theorem fuerza (cr : Cruce H m M h) (ha : A ∈ H) (hf : F ∈ H)
    (hg : G ∈ H) (w : (F ∩ A).card < m) (hy : Y ⊆ F \ A)
    (cy : Y.card = h+1) (dy : Disjoint G Y) : M ≤ (A ∩ G).card := by
  by_contra! hlow
  have sub : Y ⊆ (F \ A) \ G := fun _ hx =>
    mem_sdiff.mpr ⟨hy hx, fun hxG => disjoint_left.mp dy hxG hx⟩
  have le := (card_le_card sub).trans (cr A ha F hf G hg w hlow)
  omega

private theorem exterior (cg : G.card = k) (hk : k+1 = 2*M+d)
    (al : M ≤ (A ∩ G).card) (fl : M ≤ (F ∩ G).card) :
    (G \ (A ∪ F)).card + 1 ≤ d + (G ∩ (A ∩ F)).card := by
  have c := card_union_add_card_inter (A ∩ G) (F ∩ G)
  have eu : (A ∩ G) ∪ (F ∩ G) = G ∩ (A ∪ F) := by
    ext x
    simp only [mem_union, mem_inter]
    tauto
  have ei : (A ∩ G) ∩ (F ∩ G) = G ∩ (A ∩ F) := by
    ext x
    simp only [mem_inter]
    tauto
  rw [eu, ei] at c
  have := card_sdiff_add_card_inter G (A ∪ F)
  omega

/-- El reparto sólo necesita un límite por lado en las tres primeras posiciones. -/
def Cabe (A F W : Finset V) (h : ℕ) : Prop :=
  ∃ X ⊆ A \ F, ∃ Y ⊆ F \ A, X.card ≤ h+1 ∧ Y.card ≤ h+1 ∧ W ⊆ X ∪ Y

/-- Basta ampliar a h+1 por ambos lados. El veto cuesta a lo sumo l
porque w + 2h + 1 ≤ l + d. Q es vacío para las dos primeras peticiones. -/
theorem control (ht : tau H = l+1) (hu : IsUniform H k) (cr : Cruce H m M h)
    (hk : k+1 = 2*M+d) (hl : h+M = l) (ha : A ∈ H) (hf : F ∈ H)
    (w : (A ∩ F).card < m) (wt : (A ∩ F).card + l ≤ k)
    (cap : Cabe A F W h) (hr : R ⊆ A ∩ F) (nr : R.card = d+1+Q.card) :
    ∃ G ∈ H, Disjoint G W ∧ Disjoint G Q ∧ G ∩ (A ∩ F) ⊆ R ∧
      (G \ (A ∪ F)).card ≤ 2*d + Q.card := by
  obtain ⟨X,hx,Y,hy,cx,cy,sub⟩ := cap
  have ca := hu A ha
  have cf := hu F hf
  have cX := card_sdiff_add_card_inter A F
  have cY := card_sdiff_add_card_inter F A
  rw [inter_comm F A] at cY
  have cnt := card_le_card hr
  obtain ⟨X',hx',sx,cx'⟩ := amplia hx cx (by omega)
  obtain ⟨Y',hy',sy,cy'⟩ := amplia hy cy (by omega)
  have room : (((A ∩ F) \ R) ∪ Q ∪ (X' ∪ Y')).card < tau H := by
    have := card_sdiff_add_card_eq_card hr
    have ci := card_union_le ((A ∩ F) \ R) Q
    have ce := card_union_le X' Y'
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨G,hg,dg⟩ := exists_reply room
  have dq := dg.mono_right (subset_union_right.trans subset_union_left)
  have de := dg.mono_right subset_union_right
  have dw := de.mono_right (sub.trans (union_subset_union sx sy))
  have gi : G ∩ (A ∩ F) ⊆ R := by
    intro x hxi
    obtain ⟨xg,xi⟩ := mem_inter.mp hxi
    by_contra nxr
    exact disjoint_left.mp dg xg (mem_union_left _
      (mem_union_left _ (mem_sdiff.mpr ⟨xi,nxr⟩)))
  have ag := fuerza cr ha hf hg (by rwa [inter_comm F A]) hy' cy'
    (de.mono_right subset_union_right)
  have fg := fuerza cr hf ha hg w hx' cx' (de.mono_right subset_union_left)
  have o := exterior (hu G hg) hk ag fg
  have cc := card_le_card gi
  exact ⟨G,hg,dw,dq,gi,by omega⟩

/-- §§5 y 6. Sólo se presuponen el cruce (3), un par adecuado y el reparto.
Las siete filas son respuestas reales obtenidas con la desigualdad estricta de tau. -/
theorem desde_reparto (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (cr : Cruce H m M h) (hk : k+1 = 2*M+d) (hl : h+M = l)
    (ha : A ∈ H) (hf : F ∈ H) (w : (A ∩ F).card < m)
    (wt : (A ∩ F).card + l ≤ k) (wl : 3*d+3 ≤ (A ∩ F).card)
    (W : Fin 7 → Finset V) (rep : ∀ x ∈ (A \ F) ∪ (F \ A), Contiene (fun i => x ∈ W i))
    (prim : ∀ i : Fin 7, i.val < 3 → Cabe A F (W i) h)
    (ult : ∀ i : Fin 7, 3 ≤ i.val → (W i).card + 11*d+3 ≤ l) : False := by
  obtain ⟨R₁, hr₁, cr₁⟩ := exists_subset_card_eq (show d+1 ≤ (A ∩ F).card by omega)
  obtain ⟨R₂, hr₂, cr₂⟩ := exists_subset_card_eq
    (show d+1 ≤ ((A ∩ F) \ R₁).card by rw [card_sdiff_of_subset hr₁]; omega)
  obtain ⟨B,hb,ab,_,bi,bz⟩ := control (Q := ∅) ht hu cr hk hl ha hf w wt
    (prim 0 (by decide)) hr₁ (by simp [cr₁])
  obtain ⟨C,hc,ac,_,ci,cz⟩ := control (Q := ∅) ht hu cr hk hl ha hf w wt
    (prim 1 (by decide)) (hr₂.trans sdiff_subset) (by simp [cr₂])
  simp only [card_empty, Nat.add_zero] at bz cz
  have dbc : Disjoint (B ∩ (A ∩ F)) (C ∩ (A ∩ F)) :=
    (sdiff_disjoint : Disjoint ((A ∩ F) \ R₁) R₁).symm.mono bi (ci.trans hr₂)
  let Q := (B \ (A ∪ F)) ∩ (C \ (A ∪ F))
  have cq : Q.card ≤ 2*d := (card_le_card inter_subset_left).trans bz
  obtain ⟨R₃, hr₃, cr₃⟩ := exists_subset_card_eq (show d+1+Q.card ≤ (A ∩ F).card by omega)
  obtain ⟨D,hd,ad,dq,di,dz⟩ := control (Q := Q) ht hu cr hk hl ha hf w wt
    (prim 2 (by decide)) hr₃ cr₃
  have count := coste ((card_le_card bi).trans_eq cr₁) ((card_le_card ci).trans_eq cr₂)
    ((card_le_card di).trans_eq cr₃) bz cz dz
  exact cuatro hp ht W _ rep hb hc hd ab ac ad (clasifica dbc dq) count ult

#print axioms control
#print axioms desde_reparto

end Erdos644.Fano

namespace Erdos644.Fano

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {A F X Y Z : Finset V} {k l m M h d a b : ℕ}

private theorem corta (s : Finset V) (n : ℕ) :
    ∃ B : Finset V, ∃ T : Finset V, (∀ x ∈ s, x ∈ B ∨ x ∈ T) ∧
      B.card ≤ n ∧ T.card = s.card - n := by
  obtain ⟨B,hb,cb⟩ := exists_subset_card_eq (min_le_left s.card n)
  refine ⟨B, s \ B, ?_, by omega, ?_⟩
  · intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨hx,h⟩)
  · rw [card_sdiff_of_subset hb]
    omega

private theorem terna_card (hX : X.card ≤ a) (hY : Y.card ≤ b) (hZ : Z.card ≤ b) :
    (X ∪ Y ∪ Z).card ≤ a+2*b := by
  have := card_union_le X Y
  exact (card_union_le _ _).trans (by omega)

/-- Se llenan siete clases con capacidades a,b,b,b,b,b,b. Para obtener
cotas superiores basta llenarlas por orden, sin exigir equilibrio. -/
theorem reparte_lado (s : Finset V) (tam : s.card ≤ a+6*b) :
    ∃ W : Fin 7 → Finset V, (∀ x ∈ s, Contiene (fun i => x ∈ W i)) ∧
      (∀ i : Fin 7, i.val < 3 → (W i).card ≤ a+2*b) ∧
      (∀ i : Fin 7, 3 ≤ i.val → (W i).card ≤ 3*b) := by
  obtain ⟨A, s₁, p₁, ca, c₁⟩ := corta s a
  obtain ⟨B, s₂, p₂, cb, c₂⟩ := corta s₁ b
  obtain ⟨C, s₃, p₃, cc, c₃⟩ := corta s₂ b
  obtain ⟨D, s₄, p₄, cd, c₄⟩ := corta s₃ b
  obtain ⟨E, s₅, p₅, ce, c₅⟩ := corta s₄ b
  obtain ⟨F, G,  p₆, cf, c₆⟩ := corta s₅ b
  have cg : G.card ≤ b := by omega
  let W : Fin 7 → Finset V := ![A ∪ B ∪ C, A ∪ D ∪ E, A ∪ F ∪ G,
    B ∪ D ∪ F, B ∪ E ∪ G, C ∪ D ∪ G, C ∪ E ∪ F]
  refine ⟨W, ?_, ?_, ?_⟩
  · intro x hx
    rcases p₁ x hx with h | hx
    · exact ⟨0, by simp [linea, W, h]⟩
    rcases p₂ x hx with h | hx
    · exact ⟨1, by simp [linea, W, h]⟩
    rcases p₃ x hx with h | hx
    · exact ⟨2, by simp [linea, W, h]⟩
    rcases p₄ x hx with h | hx
    · exact ⟨3, by simp [linea, W, h]⟩
    rcases p₅ x hx with h | hx
    · exact ⟨4, by simp [linea, W, h]⟩
    rcases p₆ x hx with h | h
    · exact ⟨5, by simp [linea, W, h]⟩
    · exact ⟨6, by simp [linea, W, h]⟩
  · intro i hi
    fin_cases i <;> try contradiction
    · exact terna_card ca cb cc
    · exact terna_card ca cd ce
    · exact terna_card ca cf cg
  · intro i hi
    rw [show 3*b = b+2*b by omega]
    fin_cases i <;> try contradiction
    · exact terna_card cb cd cf
    · exact terna_card cb ce cg
    · exact terna_card cc cd cg
    · exact terna_card cc ce cf

/-- La capacidad b de cada una de las seis clases no distinguidas se
redondea hacia abajo, reservando 11d+3 puestos en las cuatro últimas filas. -/
theorem presupuesto (hl : 16*d+9 ≤ l) (hh : l+37*d+20 ≤ 3*h) :
    ∃ a b : ℕ, l+5*d+1 ≤ a+6*b ∧ a+2*b ≤ h+1 ∧ 6*b+11*d+3 ≤ l := by
  refine ⟨16*d+9, (l-11*d-3)/6, ?_⟩
  omega

/-- §§4–6. De un par con el solape requerido y el cruce (3) se obtiene
la contradicción. El reparto y las siete respuestas se construyen aquí. -/
theorem desde_capacidad (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (cr : Cruce H m M h) (hk : k+1 = 2*M+d) (hl : h+M = l)
    (ha : A ∈ H) (hf : F ∈ H) (w : (A ∩ F).card < m)
    (wt : (A ∩ F).card + l ≤ k) (wl : 3*d+3 ≤ (A ∩ F).card)
    (tam : k ≤ (A ∩ F).card + (a+6*b)) (prim : a+2*b ≤ h+1)
    (ult : 6*b+11*d+3 ≤ l) : False := by
  have ca := hu A ha
  have cf := hu F hf
  have cX := card_sdiff_add_card_inter A F
  have cY := card_sdiff_add_card_inter F A
  rw [inter_comm F A] at cY
  obtain ⟨X,px,sx,tx⟩ := reparte_lado (A \ F) (show (A \ F).card ≤ a+6*b by omega)
  obtain ⟨Y,py,sy,ty⟩ := reparte_lado (F \ A) (show (F \ A).card ≤ a+6*b by omega)
  let W := fun i => (X i ∩ (A \ F)) ∪ (Y i ∩ (F \ A))
  apply desde_reparto hp ht hu cr hk hl ha hf w wt wl W
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨j,hj⟩ := px x hx
      exact ⟨j, fun i hi => mem_union_left _ (mem_inter.mpr ⟨hj i hi,hx⟩)⟩
    · obtain ⟨j,hj⟩ := py x hx
      exact ⟨j, fun i hi => mem_union_right _ (mem_inter.mpr ⟨hj i hi,hx⟩)⟩
  · intro i hi
    exact ⟨_, inter_subset_right, _, inter_subset_right,
      (card_le_card inter_subset_left).trans ((sx i hi).trans prim),
      (card_le_card inter_subset_left).trans ((sy i hi).trans prim), Subset.rfl⟩
  · intro i hi
    have x := (card_le_card (inter_subset_left : X i ∩ (A \ F) ⊆ X i)).trans (tx i hi)
    have y := (card_le_card (inter_subset_left : Y i ∩ (F \ A) ⊆ Y i)).trans (ty i hi)
    have le : (W i).card ≤ 6*b := (card_union_le _ _).trans (by omega)
    omega

theorem desde_pareja (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (cr : Cruce H m M h) (hk : k+1 = 2*M+d) (hl : h+M = l)
    (ha : A ∈ H) (hf : F ∈ H) (w : (A ∩ F).card < m)
    (wt : (A ∩ F).card + l ≤ k) (wl : 3*d+3 ≤ (A ∩ F).card)
    (wn : k ≤ (A ∩ F).card + l+5*d+1) (cl : 16*d+9 ≤ l) (ch : l+37*d+20 ≤ 3*h) :
    False := by
  obtain ⟨a,b,tam,prim,ult⟩ := presupuesto cl ch
  exact desde_capacidad hp ht hu cr hk hl ha hf w wt wl
    (a := a) (b := b) (by omega) prim ult

#print axioms reparte_lado
#print axioms presupuesto
#print axioms desde_pareja

end Erdos644.Fano

namespace Erdos644.Fano

open Finset

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {A F X Y S G : Finset V} {k l t m M h d : ℕ}

private theorem evita_sub (hs : S ⊆ X) (ds : Disjoint Y S) :
    (X ∩ Y).card + S.card ≤ X.card := by
  have sub : X ∩ Y ⊆ X \ S := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).1, disjoint_left.mp ds (mem_inter.mp hx).2⟩
  have := card_le_card sub
  have := card_sdiff_add_card_eq_card hs
  omega

private theorem baja (ht : tau H = l+1) (hu : IsUniform H k) (kl : l ≤ k) (ha : A ∈ H) :
    ∃ F ∈ H, (A ∩ F).card + l ≤ k := by
  obtain ⟨S,hs,cs⟩ := exists_subset_card_eq (show l ≤ A.card by rw [hu A ha]; exact kl)
  obtain ⟨F,hf,ds⟩ := exists_reply (show S.card < tau H by omega)
  have := evita_sub hs ds
  rw [cs, hu A ha] at this
  exact ⟨F,hf,this⟩

/-- Primera respuesta auxiliar G de §3. Se cuentan sus puntos en F ∖ A
directamente a partir de |F ∩ G| y de la traza en A ∩ F. -/
theorem auxiliar (ht : tau H = l+1) (hu : IsUniform H k) (cr : Cruce H m M h)
    (hk : k+1 = 2*M+d) (hl : h+M = l) (kt : l+t = k)
    (td : 7*d+3 ≤ t) (ha : A ∈ H) (hf : F ∈ H) (wm : (A ∩ F).card < m)
    (wt : (A ∩ F).card ≤ t) :
    ∃ G ∈ H, M ≤ (A ∩ G).card ∧ (A ∩ G).card + M ≤ k+1 ∧
      M ≤ ((F \ A) ∩ G).card + d+1 ∧ h+1 ≤ ((F \ A) \ G).card := by
  have ca := hu A ha
  have cf := hu F hf
  have cX := card_sdiff_add_card_inter A F
  have cY := card_sdiff_add_card_inter F A
  rw [inter_comm F A] at cY
  obtain ⟨X,hx,cx⟩ := exists_subset_card_eq (show h+1 ≤ (A \ F).card by omega)
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq (show h+1 ≤ (F \ A).card by omega)
  obtain ⟨R,hr,er⟩ := exists_subset_card_eq (min_le_left (A ∩ F).card (d+1))
  have ir := card_sdiff_add_card_eq_card hr
  have sub : X ∪ ((A ∩ F) \ R) ⊆ A :=
    union_subset (hx.trans sdiff_subset) (sdiff_subset.trans inter_subset_left)
  have small : (X ∪ ((A ∩ F) \ R)).card ≤ M-1 := (card_union_le _ _).trans (by omega)
  obtain ⟨S,hs,xs,cs⟩ := amplia sub small (by omega)
  obtain ⟨G,hg,dg⟩ := exists_reply
    (show (S ∪ Y).card < tau H from (card_union_le _ _).trans_lt (by omega))
  have ds := dg.mono_right subset_union_left
  have dy := dg.mono_right subset_union_right
  have ag := fuerza cr ha hf hg (by rwa [inter_comm F A]) hy cy dy
  have fg := fuerza cr hf ha hg wm hx cx (ds.mono_right (subset_union_left.trans xs))
  have le := evita_sub hs ds
  have subG : F ∩ G ⊆ ((F \ A) ∩ G) ∪ R := by
    intro x hxi
    obtain ⟨xf,xg⟩ := mem_inter.mp hxi
    by_cases xa : x ∈ A
    · apply mem_union_right
      by_contra xr
      exact disjoint_left.mp ds xg (xs (mem_union_right _
        (mem_sdiff.mpr ⟨mem_inter.mpr ⟨xa,xf⟩,xr⟩)))
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨xf,xa⟩,xg⟩)
  have lG := (card_le_card subG).trans (card_union_le _ _)
  have subY : Y ⊆ (F \ A) \ G := fun _ hxY =>
    mem_sdiff.mpr ⟨hy hxY, fun hxG => disjoint_left.mp dy hxG hxY⟩
  exact ⟨G,hg,ag,by omega,by omega,cy.symm.le.trans (card_le_card subY)⟩

/-- En T bastan d puntos de G. Los otros h−2d puntos de T quedan fuera
de G y se descuentan de las h omisiones permitidas en F ∖ A. -/
theorem intermedia (ht : tau H = l+1) (hu : IsUniform H k) (cr : Cruce H m M h)
    (hk : k+1 = 2*M+d) (hl : h+M = l) (kt : l+t = k)
    (td : 7*d+3 ≤ t) (hd : 2*d ≤ h) (tm : t < m) :
    ∃ B ∈ H, ∃ G ∈ H, (B ∩ G).card < M ∧ M ≤ (B ∩ G).card + 3*d+1 := by
  obtain ⟨A,ha,_⟩ := exists_reply (H := H) (S := ∅) (by simp [ht])
  obtain ⟨F,hf,wt⟩ := baja ht hu (by omega) ha
  obtain ⟨G,hg,ag,ag',ge,om⟩ := auxiliar ht hu cr hk hl kt td ha hf (by omega) (by omega)
  have ca := hu A ha
  have cg := hu G hg
  obtain ⟨S,hs,ss,cs⟩ := amplia (inter_subset_left : A ∩ G ⊆ A)
    (show (A ∩ G).card ≤ k+1-M by omega) (by omega)
  let E := F \ A
  obtain ⟨U,hu',cu⟩ := exists_subset_card_eq (show d ≤ (E ∩ G).card by
    dsimp [E]; omega)
  obtain ⟨T,ht',ct⟩ := exists_subset_card_eq (show h-2*d ≤ (E \ G).card by
    dsimp [E]; omega)
  have room : (S ∪ (U ∪ T)).card < tau H := by
    have := card_union_le U T
    exact (card_union_le _ _).trans_lt (by omega)
  obtain ⟨B,hb,db⟩ := exists_reply room
  have ds := db.mono_right subset_union_left
  have du := db.mono_right (subset_union_left.trans subset_union_right)
  have dt := db.mono_right (subset_union_right.trans subset_union_right)
  have ab := evita_sub hs ds
  have subU : U ⊆ G \ A := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp (hu' hx)).2, (mem_sdiff.mp (mem_inter.mp (hu' hx)).1).2⟩
  have cU := evita_sub subU du
  have subB : B ∩ G ⊆ (G \ A) ∩ B := by
    intro x hx
    obtain ⟨xb,xg⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xg,fun xa =>
      disjoint_left.mp ds xb (ss (mem_inter.mpr ⟨xa,xg⟩))⟩,xb⟩
  have cB := card_le_card subB
  have cGA := card_sdiff_add_card_inter G A
  rw [inter_comm G A] at cGA
  have eb : (E \ B).card ≤ h := cr A ha F hf B hb
    (by rw [inter_comm F A]; omega) (by omega)
  have subT : T ⊆ E \ B := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (ht' hx)).1, fun xb => disjoint_left.mp dt xb hx⟩
  have subG : E ∩ G ⊆ (B ∩ G) ∪ ((E \ B) \ T) := by
    intro x hx
    obtain ⟨xe,xg⟩ := mem_inter.mp hx
    by_cases xb : x ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨xb,xg⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xe,xb⟩,
        fun xt => (mem_sdiff.mp (ht' xt)).2 xg⟩)
  have cost := (card_le_card subG).trans (card_union_le _ _)
  have := card_sdiff_add_card_eq_card subT
  change M ≤ (E ∩ G).card + d+1 at ge
  exact ⟨B,hb,G,hg,by omega,by omega⟩

/-- Mejora de (4) con la elección anterior. -/
theorem pareja (ht : tau H = l+1) (hu : IsUniform H k) (cr : Cruce H m M h)
    (hk : k+1 = 2*M+d) (hl : h+M = l) (kt : l+t = k)
    (td : 7*d+3 ≤ t) (hd : 2*d ≤ h) (tm : t < m) :
    ∃ B ∈ H, ∃ F ∈ H, (B ∩ F).card ≤ t ∧ t ≤ (B ∩ F).card + 4*d := by
  obtain ⟨B,hb,G,hg,low,high⟩ := intermedia ht hu cr hk hl kt td hd tm
  obtain ⟨F,hf,wt⟩ := baja ht hu (by omega) hb
  have cf := hu F hf
  have cg := hu G hg
  have rest := cr B hb F hf G hg (by rw [inter_comm F B]; omega) low
  have cF := card_sdiff_add_card_inter F B
  have cG := card_sdiff_add_card_inter G B
  rw [inter_comm F B] at cF
  rw [inter_comm G B] at cG
  have c := card_sdiff_add_card_inter (F \ B) G
  have sub : (F \ B) ∩ G ⊆ G \ B := fun _ hx =>
    mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (mem_inter.mp hx).1).2⟩
  have := card_le_card sub
  exact ⟨B,hb,F,hf,by omega,by omega⟩

/-- §§3–6. Condiciones enteras suficientes, algo más débiles que (1). -/
theorem desde_cruce (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (cr : Cruce H m M h) (hk : k+1 = 2*M+d) (hl : h+M = l) (kt : l+t = k)
    (td : 7*d+3 ≤ t) (hd : 2*d ≤ h) (tm : t < m)
    (cl : 11*d+3 ≤ l) (ch : l+34*d+13 ≤ 3*h) : False := by
  obtain ⟨B,hb,F,hf,wt,wn⟩ := pareja ht hu cr hk hl kt td hd tm
  let b := (l-11*d-3)/6
  let a := h+1-2*b
  apply desde_capacidad (a := a) (b := b) hp ht hu cr hk hl hb hf <;>
    (try dsimp [a,b]) <;> omega

#print axioms auxiliar
#print axioms intermedia
#print axioms pareja
#print axioms desde_cruce

end Erdos644.Fano

namespace Erdos644.Fano

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {H P : Finset (Finset V)}
  {J A F G : Finset V} {k l t m p r M h d δ : ℕ}

/-- Se cuenta en J a todos los puntos pertenecientes a alguna transversal
de tamaño a lo sumo dos, incluidos los que podrían suprimirse de ella. -/
noncomputable def vivos (P : Finset (Finset V)) (J : Finset V) : Finset V :=
  J.filter (fun x => ∃ T : Finset V, x ∈ T ∧ T.card ≤ 2 ∧ IsTransversal (insert J P) T)

def MinimoInterior (H : Finset (Finset V)) (m : ℕ) : Prop :=
  ∀ P ⊆ H, P.card ≤ 5 → ∀ J ∈ H, m ≤ (vivos P J).card

private theorem tres_ausencias {x : V} (ha : A ∈ P) (hf : F ∈ P) (hg : G ∈ P)
    (na : x ∉ A) (nf : x ∉ F) (ng : x ∉ G) (dg : Disjoint G (A ∩ F)) :
    x ∉ vivos P J := by
  intro hx
  obtain ⟨T,xt,ct,tr⟩ := (mem_filter.mp hx).2
  obtain ⟨y,yt,ya⟩ := tr A (mem_insert_of_mem ha)
  have ne : x ≠ y := fun e => na (e.symm ▸ ya)
  have sub : {x,y} ⊆ T := insert_subset xt (singleton_subset_iff.mpr yt)
  have eq := eq_of_subset_of_card_le sub (by simpa only [card_pair ne] using ct)
  have hit {E : Finset V} (he : E ∈ P) (nx : x ∉ E) : y ∈ E := by
    obtain ⟨z,zt,ze⟩ := tr E (mem_insert_of_mem he)
    rw [← eq, mem_insert, mem_singleton] at zt
    rcases zt with rfl | rfl
    · exact (nx ze).elim
    · exact ze
  exact disjoint_left.mp dg (hit hg ng) (mem_inter.mpr ⟨ya,hit hf nf⟩)

/-- §2. Si el cruce falla, se eliminan h+1 puntos de J mediante A,F,G
y otros r puntos mediante A y dos respuestas que evitan mitades opuestas. -/
theorem cruce (ht : tau H = l+1) (hu : IsUniform H k) (hm : MinimoInterior H m)
    (pk : p ≤ k) (kp : k ≤ 2*p) (pl : p+r = l)
    (hl : h+M = l) (km : k = m+r+h) : Cruce H m M h := by
  intro A ha J hj F hf small low
  by_contra! big
  have ca := hu A ha
  have cj := hu J hj
  have cja := card_sdiff_add_card_inter J A
  obtain ⟨X,hx,cx⟩ := exists_subset_card_eq (show h+1 ≤ ((J \ A) \ F).card by omega)
  obtain ⟨G,hg,dg⟩ := exists_reply
    (show ((A ∩ F) ∪ X).card < tau H from (card_union_le _ _).trans_lt (by omega))
  have sx : X ⊆ J \ A := hx.trans sdiff_subset
  obtain ⟨Y,hy,cy⟩ := exists_subset_card_eq
    (show r ≤ ((J \ A) \ X).card by rw [card_sdiff_of_subset sx]; omega)
  obtain ⟨L,sl,cl⟩ := exists_subset_card_eq (show p ≤ A.card by omega)
  have cr := card_sdiff_add_card_eq_card sl
  obtain ⟨B,hb,db⟩ := exists_reply
    (show (L ∪ Y).card < tau H from (card_union_le _ _).trans_lt (by omega))
  obtain ⟨C,hc,dc⟩ := exists_reply
    (show ((A \ L) ∪ Y).card < tau H from (card_union_le _ _).trans_lt (by omega))
  let P : Finset (Finset V) := {A,F,G,B,C}
  have sub : P ⊆ H := by simp [P, insert_subset_iff, ha, hf, hg, hb, hc]
  have count := hm P sub card_le_five J hj
  have deadX : Disjoint X (vivos P J) := by
    refine disjoint_left.mpr fun x xx => ?_
    exact tres_ausencias (A := A) (F := F) (G := G) (by simp [P]) (by simp [P])
      (by simp [P]) (mem_sdiff.mp (sx xx)).2 (mem_sdiff.mp (hx xx)).2
      (fun xg => disjoint_left.mp dg xg (mem_union_right _ xx))
      (dg.mono_right subset_union_left)
  have dis : Disjoint C (A ∩ B) := by
    refine disjoint_left.mpr fun x xc xab => ?_
    obtain ⟨xa,xb⟩ := mem_inter.mp xab
    have nl : x ∉ L := fun xl => disjoint_left.mp db xb (mem_union_left _ xl)
    exact disjoint_left.mp dc xc (mem_union_left _ (mem_sdiff.mpr ⟨xa,nl⟩))
  have deadY : Disjoint Y (vivos P J) := by
    refine disjoint_left.mpr fun x xy => ?_
    exact tres_ausencias (A := A) (F := B) (G := C) (by simp [P]) (by simp [P])
      (by simp [P]) (mem_sdiff.mp (mem_sdiff.mp (hy xy)).1).2
      (fun xb => disjoint_left.mp db xb (mem_union_right _ xy))
      (fun xc => disjoint_left.mp dc xc (mem_union_right _ xy)) dis
  have dxy : Disjoint X Y := (sdiff_disjoint : Disjoint ((J \ A) \ X) X).symm.mono_right hy
  have d : Disjoint (X ∪ Y) (vivos P J) := disjoint_union_left.mpr ⟨deadX,deadY⟩
  have sy : Y ⊆ J := hy.trans (sdiff_subset.trans sdiff_subset)
  have sj : X ∪ Y ∪ vivos P J ⊆ J :=
    union_subset (union_subset (sx.trans sdiff_subset) sy) (filter_subset _ _)
  have bound := card_le_card sj
  rw [card_union_of_disjoint d, card_union_of_disjoint dxy] at bound
  omega

/-- Teorema finito. p = ⌈k/2⌉, r = l−p, δ = k−2r−m, M = p−δ,
h = l−M y d = k+1−2M. Sólo es necesario que m sea una cota inferior
del número de vivos, sin asumir la existencia de una sextupla minimizante. -/
theorem finito (ht : tau H = l+1) (hu : IsUniform H k) (hm : MinimoInterior H m)
    (pk : p = (k+1)/2) (pl : p+r = l) (kt : l+t = k)
    (de : m+2*r+δ = k) (me : M+δ = p) (hl : h+M = l) (hk : k+1 = 2*M+d)
    (tm : t < m) (td : 7*d+3 ≤ t) (hd : 2*d ≤ h)
    (cl : 11*d+3 ≤ l) (ch : l+34*d+13 ≤ 3*h) : ¬ P7 H := by
  have rest := cruce ht hu hm (by omega) (by omega) pl hl (by omega)
  exact fun hp => desde_cruce hp ht hu rest hk hl kt td hd tm cl ch

/-- Versión con condiciones numéricas explícitas. -/
theorem linea_finita (ht : tau H = l+1) (hu : IsUniform H k) (hm : MinimoInterior H m)
    (pk : p = (k+1)/2) (pl : p+r = l) (kt : l+t = k)
    (de : m+2*r+δ = k) (me : M+δ = p) (hl : h+M = l) (hk : k+1 = 2*M+d)
    (tm : t < m) (_tM : t < M) (td : 8*d+4 ≤ t) (hd : 2*d+1 ≤ h)
    (cl : 16*d+9 ≤ l) (ch : l+37*d+20 ≤ 3*h) : ¬ P7 H :=
  finito ht hu hm pk pl kt de me hl hk tm (by omega) (by omega) (by omega) (by omega)

#print axioms cruce
#print axioms finito
#print axioms linea_finita

end Erdos644.Fano

namespace Erdos644.Fano

open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {H : Finset (Finset V)}
  {J A X : Finset V} {k l m p r δ : ℕ}

/-- Contrapositiva de finito, con las constantes exactas por paridad.
En el caso par basta 4l−3k ≥ 130δ+94 y en el impar basta ≥ 130δ+29.
La condición sobre t también se expresa por paridad. -/
theorem perdida (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (pdef : p = (k+1)/2)
    (ct : l+14*δ+7*(k+1-2*p)+3 ≤ k)
    (cg : l+65*δ+34*(k+1-2*p)+13 ≤ 3*(l-p)) :
    ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H, (vivos P J).card + 2*(l-p) + δ < k := by
  by_contra! contra
  have pm : 2*p = k ∨ 2*p = k+1 := by omega
  have hm : MinimoInterior H (k-2*(l-p)-δ) := by
    intro P sub cp J hj
    have := contra P sub cp J hj
    omega
  apply finito (r := l-p) (t := k-l) (δ := δ) (M := p-δ) (h := l-p+δ)
    (d := k+1-2*p+2*δ) ht hu hm pdef _ _ _ _ _ _ _ _ _ _ _ hp <;> omega

/-- Forma escalar sin distinguir paridades. -/
theorem perdida_uniforme (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (ct : l+14*δ+10 ≤ k) (cg : 3*((k+1)/2)+65*δ+47 ≤ 2*l) :
    ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H, (vivos P J).card + 2*(l-(k+1)/2) + δ < k :=
  perdida hp ht hu rfl (by omega) (by omega)

/-- Si l ≤ 7k/8 y δ = k−2r−m ≥ 0, se obtiene la cota +92
para todo k. En el caso impar el término independiente baja a 28. -/
theorem cuantitativo (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (hm : MinimoInterior H m) (pdef : p = (k+1)/2) (pl : p+r = l)
    (de : m+2*r+δ = k) (top : 8*l ≤ 7*k) :
    4*l ≤ 3*k+130*δ+92 := by
  by_contra! gt
  have pm : 2*p = k ∨ 2*p = k+1 := by omega
  have ct : l+14*δ+7*(k+1-2*p)+3 ≤ k := by omega
  have cg : l+65*δ+34*(k+1-2*p)+13 ≤ 3*(l-p) := by
    rcases pm with e | e <;> omega
  obtain ⟨P,sub,cp,J,hj,low⟩ := perdida hp ht hu pdef ct cg
  have := hm P sub cp J hj
  omega

private theorem mitades (ht : tau H = l+1) (hu : IsUniform H k) (ha : A ∈ H)
    (pdef : p = (k+1)/2) (pl : p+r = l) (cx : X.card = r) (da : Disjoint A X) :
    ∃ B ∈ H, ∃ C ∈ H, ∀ P : Finset (Finset V), A ∈ P → B ∈ P → C ∈ P →
      ∀ J : Finset V, Disjoint X (vivos P J) := by
  have ca := hu A ha
  obtain ⟨L,sl,cl⟩ := exists_subset_card_eq (show p ≤ A.card by omega)
  have := card_sdiff_add_card_eq_card sl
  obtain ⟨B,hb,db⟩ := exists_reply
    (show (L ∪ X).card < tau H from (card_union_le _ _).trans_lt (by omega))
  obtain ⟨C,hc,dc⟩ := exists_reply
    (show ((A \ L) ∪ X).card < tau H from (card_union_le _ _).trans_lt (by omega))
  have dis : Disjoint C (A ∩ B) := by
    refine disjoint_left.mpr fun x xc xab => ?_
    obtain ⟨xa,xb⟩ := mem_inter.mp xab
    have nl : x ∉ L := fun xl => disjoint_left.mp db xb (mem_union_left _ xl)
    exact disjoint_left.mp dc xc (mem_union_left _ (mem_sdiff.mpr ⟨xa,nl⟩))
  refine ⟨B,hb,C,hc,fun P pa pb pc J => disjoint_left.mpr ?_⟩
  intro x xx
  exact tres_ausencias pa pb pc (fun xa => disjoint_left.mp da xa xx)
    (fun xb => disjoint_left.mp db xb (mem_union_right _ xx))
    (fun xc => disjoint_left.mp dc xc (mem_union_right _ xx)) dis

/-- La pérdida no negativa se obtiene sin P7. -/
theorem dos_grupos (ht : tau H = l+1) (hu : IsUniform H k)
    (pdef : p = (k+1)/2) (pl : p+r = l) (lk : l ≤ k) :
    ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H, (vivos P J).card + 2*r ≤ k := by
  obtain ⟨J,hj,_⟩ := exists_reply (H := H) (S := ∅) (by simp [ht])
  have cj := hu J hj
  obtain ⟨X,sx,cx⟩ := exists_subset_card_eq (show r ≤ J.card by omega)
  obtain ⟨Y,sy,cy⟩ := exists_subset_card_eq
    (show r ≤ (J \ X).card by rw [card_sdiff_of_subset sx]; omega)
  have dxy : Disjoint X Y := (sdiff_disjoint : Disjoint (J \ X) X).symm.mono_right sy
  obtain ⟨A,ha,da⟩ := exists_reply
    (show (X ∪ Y).card < tau H from (card_union_le _ _).trans_lt (by omega))
  obtain ⟨B,hb,C,hc,kx⟩ := mitades ht hu ha pdef pl cx (da.mono_right subset_union_left)
  obtain ⟨D,hd,E,he,ky⟩ := mitades ht hu ha pdef pl cy (da.mono_right subset_union_right)
  let P : Finset (Finset V) := {A,B,C,D,E}
  have sub : P ⊆ H := by simp [P, insert_subset_iff, ha, hb, hc, hd, he]
  have dx := kx P (by simp [P]) (by simp [P]) (by simp [P]) J
  have dy := ky P (by simp [P]) (by simp [P]) (by simp [P]) J
  have d : Disjoint (X ∪ Y) (vivos P J) := disjoint_union_left.mpr ⟨dx,dy⟩
  have sj : X ∪ Y ∪ vivos P J ⊆ J :=
    union_subset (union_subset sx (sy.trans sdiff_subset)) (filter_subset _ _)
  have bound := card_le_card sj
  rw [card_union_of_disjoint d, card_union_of_disjoint dxy] at bound
  exact ⟨P,sub,card_le_five,J,hj,by omega⟩

/-- Conclusión sobre un testigo real, sin suponer un valor de m o de δ.
El caso 4l<3k también queda incluido. -/
theorem testigo_cuantitativo (hp : P7 H) (ht : tau H = l+1) (hu : IsUniform H k)
    (pdef : p = (k+1)/2) (pl : p+r = l) (top : 8*l ≤ 7*k) :
    ∃ P ⊆ H, P.card ≤ 5 ∧ ∃ J ∈ H,
      130*(vivos P J).card + 4*l ≤ 3*k+130*(k-2*r)+92 := by
  obtain ⟨P,sub,cp,J,hj,bound⟩ := dos_grupos ht hu pdef pl (by omega)
  by_cases small : 4*l ≤ 3*k+92
  · exact ⟨P,sub,cp,J,hj,by omega⟩
  let δ := (4*l-3*k-93)/130
  have pm : 2*p = k ∨ 2*p = k+1 := by omega
  have ct : l+14*δ+7*(k+1-2*p)+3 ≤ k := by dsimp [δ]; omega
  have cg : l+65*δ+34*(k+1-2*p)+13 ≤ 3*(l-p) := by
    dsimp [δ]
    rcases pm with e | e <;> omega
  obtain ⟨Q,sq,cq,K,hk,low⟩ := perdida hp ht hu pdef ct cg
  refine ⟨Q,sq,cq,K,hk,?_⟩
  dsimp [δ] at low
  omega

#print axioms perdida
#print axioms perdida_uniforme
#print axioms cuantitativo
#print axioms dos_grupos
#print axioms testigo_cuantitativo

end Erdos644.Fano
