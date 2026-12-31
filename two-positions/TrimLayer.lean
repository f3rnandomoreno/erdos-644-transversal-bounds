import TrimJoint
import PlasmaReply
import TrimContacts
import Simultaneous

/-!
The precise live-contact conclusions on a subfamily, with zero
minimum. The resistance and contact hypotheses are supplied for the
subfamily itself. Research directed by Fernando Moreno Ruiz.
-/
namespace PairBarrier.Data
open Finset Cobertura Seis CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {s T : ℕ} (M : Data α s)
variable {P S : Finset α} {K : Frame α} {H : Set (Finset α)}

theorem small_layer (sub : H ⊆ M.family) (hr : Resiste H (T+1))
    (margin : 3*(10*s)+2 ≤ 4*T) (small : 3*T < 23*s)
    (k : K.In M.family) (et : EmptyTriple K) (none : dead K = ∅)
    (low : K.d ∩ FocusBridge.base K ⊆ S) (sd : S ⊆ K.d) (size : S.card=(3*(10*s)+3)/4)
    (supp : LiveMass.Support K M.U P) (full : 12*s < P.card) (out : 6*s < (P \ K.d).card)
    (contacts : CommonBridge.Contacts H S (10*s) T ((4*T-3*(10*s))/4)) :
    Simultaneous.Conclusion H K S (10*s) T 0 := by
  have lift (F : Finset α) (f : F ∈ avoiding H S) : F ∈ avoiding M.family S :=
    ⟨sub f.1,f.2⟩
  have rep := M.report margin small k et none sd size supp full out
  have pair (F : Finset α) (f : F ∈ avoiding H S) (G : Finset α) (g : G ∈ avoiding H S) :
      Hits H (LiveMass.target K F G) :=
    fun J j => rep.transversal _ (lift _ f) _ (lift _ g) J (sub j)
  have pay (F : Finset α) (f : F ∈ avoiding H S) (G : Finset α) (g : G ∈ avoiding H S) :=
    (rep.prices _ (lift _ f) _ (lift _ g) _ (lift _ f)).2.2.2.1
  refine ⟨⟨low,sd,by omega,PairBarrier.residual hr (by omega),
    fun _ f => CommonBridge.live_reply low f,?_,?_,contacts⟩,?_,?_,?_⟩
  · intro F f G g J j
    have := (rep.prices _ (lift _ f) _ (lift _ g) _ (lift _ j)).2.2.2.2
    have first : F ∩ side K K.d ⊆ F \ K.d := by
      intro x hx
      obtain ⟨xf,xy⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨xf,(mem_sdiff.mp xy).2⟩
    have next : F ∩ G ∩ side K K.d ⊆ (F ∩ G) \ K.d := by
      intro x hx
      obtain ⟨xfg,xy⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨xfg,(mem_sdiff.mp xy).2⟩
    obtain ⟨_,xf,fg,_⟩ := M.trace_sizes k sd size supp out (lift _ f) (lift _ g) (lift _ j)
    have c := card_le_card first
    have c' := card_le_card next
    exact ⟨this.1,this.2,by omega,by omega⟩
  · intro F f G g
    refine ⟨?_,pay F f G g,.inl (by omega),by omega,by omega⟩
    intro J j
    have inc : LiveMass.target K F G ⊆ cut K K.d ∪ (F ∩ G ∩ side K K.d) :=
      union_subset subset_union_right ((Partners.sub _ _ _).trans subset_union_left)
    exact (pair F f G g J j).mono (inter_subset_inter (Subset.refl _) inc)
  · intro F f
    have h := rep.prices _ (lift _ f) _ (lift _ f) _ (lift _ f)
    exact ⟨h.1,h.2.1⟩
  · intro F f G g
    exact ⟨max_le (pay F f G g) (Nat.zero_le _),pair F f G g⟩
  exact fun R r => rep.load R (fun i => lift _ (r i))

#print axioms small_layer
end PairBarrier.Data
