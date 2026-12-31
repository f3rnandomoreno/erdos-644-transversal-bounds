import TraceBounds

/-!
A minimum over six rows forces shared double points for any two replies
to any four rows. This step uses no assumption on a seventh row.
-/

namespace CrossTraces
open Finset Cobertura Seis Amplitud
variable {α : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {K : Frame α} {R : Lista α} {F G J U V W Z S : Finset α} {T k r : ℕ}

def Frame.core (K : Frame α) := Cuaterna.zona K.a K.b K.c K.d 4

@[simp] theorem core_mem {x : α} : x ∈ K.core ↔ K.deg x = 4 :=
  Cuaterna.pertenece (by decide)

theorem Frame.max_deg (K : Frame α) (x : α) : K.deg x ≤ 4 := by
  unfold Frame.deg grado ind
  split_ifs <;> omega

/-- Two arbitrary replies to the high points extend the four rows to
an admissible list. All newly created quadruples are shared doubles. -/
theorem must_share (mn : Minima H R) (hK : K.In H)
    (f : F ∈ H) (fc : Disjoint F K.high) (g : G ∈ H) (gc : Disjoint G K.high) :
    (quad R).card ≤ K.core.card + ((F ∩ K.doubles) ∩ G).card := by
  have count (x : α) : (occ (lista K.a K.b K.c K.d F G) x).card =
      K.deg x + ind F x + ind G x := seisFilas _ _ _ _ _ _ _
  have low (x : α) (hx : x ∈ F ∨ x ∈ G) : K.deg x ≤ 2 := by
    have ne : x ∉ K.high :=
      hx.elim (fun h => disjoint_left.mp fc h) (fun h => disjoint_left.mp gc h)
    rw [high_mem] at ne
    omega
  have good : Corta H (lista K.a K.b K.c K.d F G) := by
    constructor
    · intro i
      obtain ⟨a,b,c,d⟩ := hK
      fin_cases i <;> simp [lista,a,b,c,d,f,g]
    intro x
    rw [count]
    have b := K.max_deg x
    have l := low x
    unfold ind
    split_ifs <;> grind
  have sub : quad (lista K.a K.b K.c K.d F G) ⊆ K.core ∪ ((F ∩ K.doubles) ∩ G) := by
    intro x hx
    rw [es_quad,count] at hx
    simp only [mem_union,mem_inter,core_mem,doubles_mem]
    have := low x
    unfold ind at hx
    split_ifs at hx <;> grind
  exact (mn.2 _ good).trans ((card_le_card sub).trans (card_union_le _ _))

/-- If every reply meets S in at least r positive points then S also
pays for all remaining capacity in the veto. -/
theorem reserve (hr : Resiste H (T+1)) (pos : 0 < r)
    (g : G ∈ H) (gz : Disjoint G Z)
    (pay : ∀ L ∈ H, Disjoint L Z → r ≤ (S ∩ L).card) :
    r + (T-Z.card) ≤ S.card := by
  have base := (pay G g gz).trans (card_le_card inter_subset_left)
  by_cases small : Z.card ≤ T
  · obtain ⟨L,l,m,z⟩ := prioridad (M := Z ∪ S) (N := Z) hr subset_union_left
    have zl : Disjoint L Z := by
      apply Disjoint.symm
      rw [disjoint_iff_inter_eq_empty,← card_eq_zero]
      omega
    have c := pay L l zl
    have inc : S ∩ L ⊆ (Z ∪ S) ∩ L := inter_subset_inter subset_union_right (Subset.refl _)
    have b := (card_le_card inc).trans m
    have u := card_union_le Z S
    omega
  omega

/-- This applies also to noncanonical vetoes, or to a veto that
costs more than the reserve but admits an actual reply. -/
theorem charge_outside (hr : Resiste H (T+1)) (mn : Minima H R)
    (hK : K.In H) (pos : K.core.card < (quad R).card)
    (f : F ∈ H) (fc : Disjoint F K.high)
    (g : G ∈ H) (gz : Disjoint G Z) (incl : K.high ⊆ Z) :
    (quad R).card - K.core.card + (T-Z.card) ≤ ((F ∩ K.doubles) \ Z).card := by
  apply reserve hr (by omega) g gz
  intro L l lz
  have b := must_share mn hK f fc l (lz.mono_right incl)
  have sub : (F ∩ K.doubles) ∩ L ⊆ ((F ∩ K.doubles) \ Z) ∩ L := by
    intro x hx
    obtain ⟨xd,xl⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨xd,disjoint_left.mp lz xl⟩,xl⟩
  have := card_le_card sub
  omega

/-- Any first reply must spend a fresh portion on the doubles.
No assignment of doubles is needed here. -/
theorem must_touch (hr : Resiste H (T+1)) (mn : Minima H R)
    (hK : K.In H) (pos : K.core.card < (quad R).card)
    (f : F ∈ H) (fc : Disjoint F K.high) :
    (quad R).card - K.core.card + (T-K.high.card) ≤ (F ∩ K.doubles).card := by
  exact (charge_outside hr mn hK pos f fc f fc (Subset.refl _)).trans
    (card_le_card sdiff_subset)

/-- The positive part is essential if there is an actual reply to a set
whose size exceeds the budget. -/
theorem trace_demand_pos (hp : P7 H) (hr : Resiste H (T+1))
    (hK : K.In H) (pack : Assigned K U V W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    1 + (T-(K.high ∪ V).card) + (T-(K.high ∪ W).card) ≤ (trace K U V W F).card := by
  have np : (Proj H (K.high ∪ U) (trace K U V W)).Nonempty :=
    ⟨_,F,f,fu,rfl⟩
  have nq : (Proj H (K.high ∪ V) (trace K U V W)).Nonempty :=
    ⟨_,G,g,gv,rfl⟩
  have nr : (Proj H (K.high ∪ W) (trace K U V W)).Nonempty :=
    ⟨_,J,j,jw,rfl⟩
  have cross := three_projections hp hK pack
  obtain ⟨q,hq⟩ := cross.rotate.number nr np
  obtain ⟨r,hrr⟩ := cross.rotate.rotate.number np nq
  have v := projected_lower (fun _ => trace_sub) hr hq
  have w := projected_lower (fun _ => trace_sub) hr hrr
  have pay := cross.one_size hq.1 hrr.1 (X := trace K U V W F) ⟨F,f,fu,rfl⟩
    (hq.pos nq) (hrr.pos nr)
  have := hq.pos nq
  have := hrr.pos nr
  omega

/-- Two other replies force payments on disjoint portions of F. -/
theorem disjoint_cost (hr : Resiste H (T+1)) (mn : Minima H R)
    (hK : K.In H) (pos : K.core.card < (quad R).card)
    (all : K.doubles ⊆ U ∪ V ∪ W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    2*((quad R).card-K.core.card) + (T-(K.high ∪ V).card) + (T-(K.high ∪ W).card)
      ≤ (F ∩ K.doubles).card := by
  obtain ⟨fc,ui⟩ := disjoint_union_right.mp fu
  have v := charge_outside hr mn hK pos f fc g gv subset_union_left
  have w := charge_outside hr mn hK pos f fc j jw subset_union_left
  have d : Disjoint ((F ∩ K.doubles) \ (K.high ∪ V)) ((F ∩ K.doubles) \ (K.high ∪ W)) := by
    refine disjoint_left.mpr ?_
    intro x xv xw
    obtain ⟨xf,nv⟩ := mem_sdiff.mp xv
    obtain ⟨ff,xd⟩ := mem_inter.mp xf
    have nu := disjoint_left.mp ui ff
    have nw := (mem_sdiff.mp xw).2
    have b := all xd
    simp only [mem_union] at b nv nw
    grind
  have sub : ((F ∩ K.doubles) \ (K.high ∪ V)) ∪ ((F ∩ K.doubles) \ (K.high ∪ W)) ⊆
      F ∩ K.doubles := union_subset sdiff_subset sdiff_subset
  have c := card_le_card sub
  rw [card_union_of_disjoint d] at c
  omega

/-- Two simultaneous lower bounds. The single payment only uses the common
high veto. The double payment also uses the two other classes of replies. -/
theorem joint_price (hp : P7 H) (hr : Resiste H (T+1)) (mn : Minima H R)
    (hK : K.In H) (pos : K.core.card < (quad R).card)
    (pack : Assigned K U V W) (all : K.doubles ⊆ U ∪ V ∪ W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    let b := (T-(K.high ∪ V).card) + (T-(K.high ∪ W).card)
    let e := (quad R).card-K.core.card
    1 + b + max (e+(T-K.high.card)) (2*e+b) ≤ F.card := by
  intro b e
  have fc := (disjoint_union_right.mp fu).1
  have p := must_touch hr mn hK pos f fc
  have q := disjoint_cost hr mn hK pos all f fu g gv j jw
  have r := trace_demand_pos hp hr hK pack f fu g gv j jw
  have sub : (F ∩ K.doubles) ∪ trace K U V W F ⊆ F :=
    union_subset inter_subset_left trace_sub
  have d : Disjoint (F ∩ K.doubles) (trace K U V W F) := by
    refine disjoint_left.mpr ?_
    intro x hx xt
    have := doubles_mem.mp (mem_inter.mp hx).2
    have := trace_low all xt
    omega
  have c := card_le_card sub
  rw [card_union_of_disjoint d] at c
  unfold e b
  omega

/-- A direct inequality for any four rows with a strict core deficit.
It requires three actual replies, even if they are obtained without
any budget argument. -/
theorem charged_general (hp : P7 H) (hr : Resiste H (T+1)) (mn : Minima H R)
    (hK : K.In H) (pos : K.core.card < (quad R).card)
    (pack : Assigned K U V W) (all : K.doubles ⊆ U ∪ V ∪ W)
    (f : F ∈ H) (fu : Disjoint F (K.high ∪ U))
    (g : G ∈ H) (gv : Disjoint G (K.high ∪ V))
    (j : J ∈ H) (jw : Disjoint J (K.high ∪ W)) :
    3*T+1+(quad R).card ≤ (K.high ∪ V).card+(K.high ∪ W).card+F.card+
      K.core.card+K.high.card := by
  have paid := joint_price hp hr mn hK pos pack all f fu g gv j jw
  dsimp only at paid
  omega

#print axioms must_share
#print axioms reserve
#print axioms charge_outside
#print axioms must_touch
#print axioms trace_demand_pos
#print axioms disjoint_cost
#print axioms joint_price
#print axioms charged_general
end CrossTraces
