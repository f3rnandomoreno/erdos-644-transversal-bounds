import Erdos644.Defs

/- Acoplamiento de dos respuestas. El supuesto Grafo incluye TODAS las
transversales de tamaño a lo sumo dos, sin descartar compañeros. -/
namespace Erdos644.Acople
open Finset
variable {V : Type*} [DecidableEq V]
  {H S : Finset (Finset V)} {L M P Q U E F G T : Finset V}

def Grafo (S : Finset (Finset V)) (L M P Q : Finset V) : Prop :=
  ∀ T : Finset V, T.card ≤ 2 → IsTransversal S T →
    T ⊆ L ∨ T ⊆ M ∨ ∃ p ∈ P, ∃ q ∈ Q, T = {p,q}

def P8 (H : Finset (Finset V)) : Prop :=
  ∀ S ⊆ H, S.card ≤ 8 → ∃ X : Finset V, X.card ≤ 2 ∧ IsTransversal S X

theorem supervivientes (gr : Grafo S L M P Q)
    (e : Disjoint E (L ∪ U)) (f : Disjoint F (M ∪ U))
    (g : Disjoint G ((P \ U) ∪ Q)) (ct : T.card ≤ 2)
    (ht : IsTransversal (insert G (insert F (insert E S))) T) :
    ∃ p ∈ U ∩ G, ∃ q ∈ (E ∩ F) ∩ Q, T = {p,q} := by
  have hs : IsTransversal S T := fun X h => ht X (by simp [h])
  obtain ⟨x,xt,xe⟩ := ht E (by simp)
  obtain ⟨y,yt,yf⟩ := ht F (by simp)
  obtain ⟨z,zt,zg⟩ := ht G (by simp)
  rcases gr T ct hs with a | b | ⟨p,hp,q,hq,rfl⟩
  · exact (disjoint_left.mp e xe (mem_union_left _ (a xt))).elim
  · exact (disjoint_left.mp f yf (mem_union_left _ (b yt))).elim
  · simp only [mem_insert, mem_singleton] at xt yt zt
    have zp : z = p := zt.resolve_right (fun h => disjoint_left.mp g zg
      (mem_union_right _ (h.symm ▸ hq)))
    subst z
    have pu : p ∈ U := by
      by_contra hn
      exact disjoint_left.mp g zg (mem_union_left _ (mem_sdiff.mpr ⟨hp,hn⟩))
    have xq : x = q := xt.resolve_left (fun h => disjoint_left.mp e xe
      (mem_union_right _ (h.symm ▸ pu)))
    have yq : y = q := yt.resolve_left (fun h => disjoint_left.mp f yf
      (mem_union_right _ (h.symm ▸ pu)))
    subst x
    subst y
    exact ⟨p,mem_inter.mpr ⟨pu,zg⟩,q,mem_inter.mpr ⟨mem_inter.mpr ⟨xe,yf⟩,hq⟩,rfl⟩

private theorem agregar (s : S ⊆ H) (n : S.card ≤ 4) (he : E ∈ H) (hf : F ∈ H)
    (hg : G ∈ H) : insert G (insert F (insert E S)) ⊆ H ∧
    (insert G (insert F (insert E S))).card ≤ 7 := by
  refine ⟨insert_subset hg (insert_subset hf (insert_subset he s)), ?_⟩
  have := card_insert_le E S
  have := card_insert_le F (insert E S)
  have := card_insert_le G (insert F (insert E S))
  omega

theorem cruce (h7 : P7 H) (s : S ⊆ H) (n : S.card ≤ 4) (gr : Grafo S L M P Q)
    (he : E ∈ H) (hf : F ∈ H) (e : Disjoint E (L ∪ U)) (f : Disjoint F (M ∪ U))
    (c : ((P \ U) ∪ Q).card < tau H) : ((E ∩ F) ∩ Q).Nonempty := by
  obtain ⟨G,hg,g⟩ := exists_reply c
  obtain ⟨a,b⟩ := agregar s n he hf hg
  obtain ⟨T,ct,ht⟩ := h7 _ a b
  obtain ⟨_,_,q,hq,_⟩ := supervivientes gr e f g ct ht
  exact ⟨q,hq⟩

theorem coste (h7 : P7 H) (s : S ⊆ H) (n : S.card ≤ 4) (gr : Grafo S L M P Q)
    (he : E ∈ H) (e : Disjoint E (L ∪ U))
    (c : ((P \ U) ∪ Q).card < tau H) :
    tau H ≤ ((M ∪ U) ∪ (E ∩ Q)).card := by
  by_contra! h
  obtain ⟨F,hf,f⟩ := exists_reply h
  have f' : Disjoint F (M ∪ U) :=
    disjoint_left.mpr fun _ x y => disjoint_left.mp f x (mem_union_left _ y)
  obtain ⟨q,hq⟩ := cruce h7 s n gr he hf e f' c
  simp only [mem_inter] at hq
  exact disjoint_left.mp f hq.1.2 (mem_union_right _ (mem_inter.mpr ⟨hq.1.1,hq.2⟩))

theorem ocho (h8 : P8 H) (s : S ⊆ H) (n : S.card ≤ 4) (gr : Grafo S L M P Q)
    (he : E ∈ H) (hf : F ∈ H) (hg : G ∈ H)
    (e : Disjoint E (L ∪ U)) (f : Disjoint F (M ∪ U))
    (g : Disjoint G ((P \ U) ∪ Q)) :
    tau H ≤ ((U ∩ G) ∪ ((E ∩ F) ∩ Q)).card := by
  apply tau_le_card
  intro R hr
  obtain ⟨a,b⟩ := agregar s n he hf hg
  obtain ⟨T,ct,ht⟩ := h8 _ (insert_subset hr a)
    ((card_insert_le _ _).trans (by omega))
  obtain ⟨p,hp,q,hq,eq⟩ := supervivientes gr e f g ct
    (fun X h => ht X (mem_insert_of_mem h))
  obtain ⟨z,hz,zr⟩ := ht R (mem_insert_self _ _)
  rw [eq,mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact ⟨_,mem_union_left _ hp,zr⟩
  · exact ⟨_,mem_union_right _ hq,zr⟩


/-- Una octava fila basta si se cumplen las cuatro capacidades. -/
theorem exclusion (s : S ⊆ H) (n : S.card ≤ 4) (gr : Grafo S L M P Q)
    (a : (L ∪ U).card < tau H) (b : (M ∪ U).card < tau H)
    (c : ((P \ U) ∪ Q).card < tau H) (d : (U ∪ Q).card < tau H) :
    ¬ P8 H := by
  intro h8
  obtain ⟨E,he,e⟩ := exists_reply a
  obtain ⟨F,hf,f⟩ := exists_reply b
  obtain ⟨G,hg,g⟩ := exists_reply c
  have t := ocho h8 s n gr he hf hg e f g
  exact d.not_ge (t.trans (card_le_card (union_subset_union inter_subset_left inter_subset_right)))

/-- Si la segunda respuesta debe evitar W, incluida su parte de E, el
coste de la primera lista acota desde abajo la intersección total. -/
theorem intervalo {W : Finset V} {lo hi : ℕ}
    (h7 : P7 H) (s : S ⊆ H) (n : S.card ≤ 4) (gr : Grafo S L M P Q)
    (hf : F ∈ H) (f : Disjoint F W) (w : M ∪ U ⊆ W)
    (c : ((P \ U) ∪ Q).card < tau H)
    (a : ((L ∪ U) ∪ (Q \ E)).card + lo < tau H) (b : (E \ W).card < hi) :
    lo < (E ∩ F).card ∧ (E ∩ F).card < hi := by
  have f' : Disjoint F (M ∪ U) :=
    disjoint_left.mpr fun _ x y => disjoint_left.mp f x (w y)
  have gr' : Grafo S M L P Q := by
    intro T ct ht
    rcases gr T ct ht with r|r|r
    · exact Or.inr (Or.inl r)
    · exact Or.inl r
    · exact Or.inr (Or.inr r)
  have cost := coste h7 s n gr' hf f' c
  have sub : (L ∪ U) ∪ (F ∩ Q) ⊆ ((L ∪ U) ∪ (Q \ E)) ∪ (E ∩ F) := by
    intro x hx
    rcases mem_union.mp hx with z|z
    · exact mem_union_left _ (mem_union_left _ z)
    · obtain ⟨xf,xq⟩ := mem_inter.mp z
      by_cases xe : x ∈ E
      · exact mem_union_right _ (mem_inter.mpr ⟨xe,xf⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨xq,xe⟩))
  have lb := (cost.trans (card_le_card sub)).trans (card_union_le _ _)
  have ub : E ∩ F ⊆ E \ W := by
    intro x hx
    obtain ⟨xe,xf⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨xe,fun xw => disjoint_left.mp f xf xw⟩
  exact ⟨by omega, lt_of_le_of_lt (card_le_card ub) b⟩


/-- En el caso de Ibáñez a escala k=4a, se elige U DESPUÉS de E. -/
theorem quinta {a l : ℕ} (h7 : P7 H) (s : S ⊆ H) (n : S.card ≤ 4)
    (gr : Grafo S L M P Q) (ht : tau H = l+1) (hl : l ≤ 4*a)
    (p : P.card = 2*a) (q : Q.card = 2*a) (m : M.card ≤ 2*a)
    (he : E ∈ H) (e : Disjoint E L) (ep : (E ∩ P).card ≤ l - 2*a)
    (lo : 3*a ≤ l) : 2*l - 6*a < (E ∩ Q).card := by
  have sz : 4*a - l ≤ (P \ E).card := by
    rw [card_sdiff]
    omega
  obtain ⟨U,hu,hc⟩ := exists_subset_card_eq sz
  have sub : U ⊆ P := fun _ h => (mem_sdiff.mp (hu h)).1
  have d : Disjoint E (L ∪ U) := by
    apply disjoint_left.mpr
    intro x hx h
    rcases mem_union.mp h with z|z
    · exact disjoint_left.mp e hx z
    · exact (mem_sdiff.mp (hu z)).2 hx
  have c : ((P \ U) ∪ Q).card < tau H := by
    have := card_union_le (P \ U) Q
    have r := card_sdiff_of_subset sub
    omega
  have cost := coste h7 s n gr he d c
  have m1 := card_union_le M U
  have m2 := card_union_le (M ∪ U) (E ∩ Q)
  omega

/-- Obstrucción aritmética para cualquier cuádrupla con todos los puntos
de grado dos. a,b,c son tamaños de dobles opuestos, no porcentajes. -/
theorem barrera {a b c k l x h u : ℕ}
    (sum : a+b+c = k) (reg : 5*l ≤ 4*k) (gap : h < x)
    (low : 2*k+1 ≤ h+l+2*x) (xx : x ≤ max a (max b c))
    (seventh : 2*a ≤ l+u) (second : 2*c+u ≤ l)
    (first : 2*b+u+h ≤ l) : False := by
  omega

#print axioms supervivientes
#print axioms cruce
#print axioms coste
#print axioms ocho
#print axioms exclusion
#print axioms intervalo
#print axioms quinta
#print axioms barrera
end Erdos644.Acople
