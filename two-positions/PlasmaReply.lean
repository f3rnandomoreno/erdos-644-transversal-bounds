import PlasmaStock
import ModelContacts

/-!
All common-veto conclusions at q = 0 for the fixed-pair model.
An arbitrary seventh row can be either reference, even if it is
not among the previous rows. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura Seis CrossTraces FocusBridge
open Contact (avoiding)
open LiveMass (Support misses target)
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {K : Frame α} {P S F G J : Finset α}

/-- One more reply can remove at most 3s/2 points from any part
of the base outside the fourth row. -/
theorem remove_bound (k : K.In M.family) (sd : S ⊆ K.d)
    (size : S.card=(3*(10*s)+3)/4) (f : F ∈ avoiding M.family S)
    (pu : P ⊆ M.U \ K.d) :
    2*P.card ≤ 2*(F ∩ P).card + 3*s := by
  have loss := M.outside_loss k.2.2.2 sd size f.1 f.2
  have pay := card_le_card (sdiff_subset_sdiff pu (Subset.refl F))
  have split := card_sdiff_add_card_inter P F
  rw [inter_comm P] at split
  omega

/-- Direct trace estimates. The third one controls points outside D
and on the live side at the same time. -/
theorem trace_sizes (k : K.In M.family) (sd : S ⊆ K.d)
    (size : S.card=(3*(10*s)+3)/4) (supp : Support K M.U P)
    (out : 6*s < (P \ K.d).card)
    (f : F ∈ avoiding M.family S) (g : G ∈ avoiding M.family S)
    (j : J ∈ avoiding M.family S) :
    let Y := side K K.d
    6*s < Y.card ∧ 9*s < 2*(F ∩ Y).card ∧ 3*s < (F ∩ G ∩ Y).card ∧
      3*s < 2*(F ∩ G ∩ J ∩ Y).card := by
  let V := P \ K.d
  have vu : V ⊆ M.U \ K.d := sdiff_subset_sdiff supp.inside (Subset.refl _)
  have vy : V ⊆ side K K.d := sdiff_subset_sdiff supp.alive (Subset.refl _)
  have first := M.remove_bound k sd size f vu
  have second := M.remove_bound k sd size g
    (show F ∩ V ⊆ M.U \ K.d from inter_subset_right.trans vu)
  have third := M.remove_bound k sd size j
    (show G ∩ (F ∩ V) ⊆ M.U \ K.d from
      (inter_subset_right.trans inter_subset_right).trans vu)
  have pair : G ∩ (F ∩ V) ⊆ F ∩ G ∩ side K K.d := by
    intro x h
    obtain ⟨xg,xfv⟩ := mem_inter.mp h
    obtain ⟨xf,xv⟩ := mem_inter.mp xfv
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨xf,xg⟩,vy xv⟩
  have tri : J ∩ (G ∩ (F ∩ V)) ⊆ F ∩ G ∩ J ∩ side K K.d := by
    intro x h
    obtain ⟨xj,xgf⟩ := mem_inter.mp h
    obtain ⟨xfg,xy⟩ := mem_inter.mp (pair xgf)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨xfg,xj⟩,xy⟩
  have := card_le_card vy
  have := card_le_card (inter_subset_inter (Subset.refl F) vy)
  have := card_le_card pair
  have := card_le_card tri
  change 6*s < V.card at out
  dsimp only
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- The neighbour set really meets every row, without assuming P7. -/
theorem all_rows (k : K.In M.family) (et : EmptyTriple K)
    (sd : S ⊆ K.d) (size : S.card=(3*(10*s)+3)/4)
    (supp : Support K M.U P) (full : 12*s < P.card) (out : 6*s < (P \ K.d).card)
    (f : F ∈ avoiding M.family S) (g : G ∈ avoiding M.family S) :
    Hits M.family (target K F G) := by
  have lf := M.outside_loss k.2.2.2 sd size f.1 f.2
  have lg := M.outside_loss k.2.2.2 sd size g.1 g.2
  apply LiveMass.forces et supp k M.cu (fun _ h => M.big h) full out
  unfold misses
  have := card_union_le ((M.U \ K.d) \ F) ((M.U \ K.d) \ G)
  omega

/-- All conclusions for the same reply family, with q = 0. -/
structure Report (K : Frame α) (S : Finset α) (T : ℕ) : Prop where
  resistance : Resiste (avoiding M.family S) ((4*T-3*(10*s))/4+1)
  prices : ∀ F ∈ avoiding M.family S, ∀ G ∈ avoiding M.family S, ∀ J ∈ avoiding M.family S,
    let Y := side K K.d
    let m := (4*T-3*(10*s))/2 + (dead K).card
    T+m < 2*(F ∩ Y).card ∧ 2*m+1 ≤ (F ∩ Y).card ∧ 3*m+1 ≤ Y.card ∧
    m+1 ≤ (F ∩ G ∩ Y).card ∧ (F ∩ G ∩ J ∩ Y).Nonempty ∧
    (4*T-3*(10*s))/2-(4*T-3*(10*s))/4+1 ≤ ((F ∩ G ∩ J) \ K.d).card
  transversal : ∀ F ∈ avoiding M.family S, ∀ G ∈ avoiding M.family S,
    Hits M.family ((F ∩ G ∩ side K K.d) ∪ Partners.nbr K K.d (F ∩ G ∩ side K K.d))
  load : ∀ R : Lista α, (∀ i, R i ∈ avoiding M.family S) → 10*s < 5*Contact.AllRows.load R
  contacts : CommonBridge.Contacts M.family S (10*s) T ((4*T-3*(10*s))/4)

theorem report (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (k : K.In M.family) (et : EmptyTriple K) (none : dead K = ∅)
    (sd : S ⊆ K.d) (size : S.card=(3*(10*s)+3)/4)
    (supp : Support K M.U P) (full : 12*s < P.card) (out : 6*s < (P \ K.d).card) :
    M.Report K S T := by
  obtain ⟨contacts,load⟩ := M.contacts margin small k.2.2.2 sd size
  refine ⟨PairBarrier.residual M.resistant (by omega),?_,
    fun _ f _ g => M.all_rows k et sd size supp full out f g,load,contacts⟩
  intro F f G g J j
  obtain ⟨y,xf,fg,fgj⟩ := M.trace_sizes k sd size supp out f g j
  have sub : F ∩ G ∩ J ∩ side K K.d ⊆ (F ∩ G ∩ J) \ K.d := by
    intro x h
    obtain ⟨xfgj,xy⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨xfgj,(mem_sdiff.mp xy).2⟩
  have := card_le_card sub
  dsimp only
  rw [none,card_empty]
  exact ⟨by omega,by omega,by omega,by omega,card_pos.mp (by omega),by omega⟩

#print axioms remove_bound
#print axioms trace_sizes
#print axioms all_rows
#print axioms report
end PairBarrier.Data
