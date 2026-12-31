import BarrierSix

/-!
The equality case of the inversion argument uses the elementary fact
that an intersecting family of two-element sets is a star or a triangle.
We use missing rows as the two-element sets.
-/
namespace PairBarrier
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private theorem pair_at {S : Finset β} (size : S.card=2) {b : β} (inb : b ∈ S) :
    ∃ c, b ≠ c ∧ S={b,c} := by
  obtain ⟨x,y,h,rfl⟩ := card_eq_two.mp size
  simp only [mem_insert,mem_singleton] at inb
  rcases inb with rfl|rfl
  · exact ⟨y,h,rfl⟩
  · exact ⟨x,h.symm,pair_comm _ _⟩

omit [DecidableEq α] in
private theorem restrict_pairs {V : Finset β} {F : Finset α} (size : V.card=4)
    (p : α → Finset β) (two : ∀ x ∈ F, (p x).card = 2)
    (hit : ∀ x ∈ F, ∀ y ∈ F, ∃ d ∈ p x, d ∈ p y)
    (some : ∀ a ∈ V, ∃ x ∈ F, a ∈ p x)
    (miss : ∀ a ∈ V, ∃ x ∈ F, a ∉ p x)
    (sub : ∀ x ∈ F, p x ⊆ V) : False := by
  obtain ⟨e,ev⟩ := card_pos.mp (show 0<V.card by omega)
  obtain ⟨x,xf,_⟩ := some e ev
  obtain ⟨a,b,ab,ex⟩ := card_eq_two.mp (two x xf)
  have both := sub x xf
  rw [ex] at both
  obtain ⟨y,yf,ny⟩ := miss a (both (by simp))
  obtain ⟨z,zf,nz⟩ := miss b (both (by simp))
  obtain ⟨u,ux,uy⟩ := hit x xf y yf
  obtain ⟨v,vx,vz⟩ := hit x xf z zf
  simp only [ex,mem_insert,mem_singleton] at ux vx
  obtain ⟨c,bc,ey⟩ := pair_at (two y yf) (b:=b) (by grind)
  obtain ⟨d,ad,ez⟩ := pair_at (two z zf) (b:=a) (by grind)
  obtain ⟨w,wy,wz⟩ := hit y yf z zf
  simp only [ey,ez,mem_insert,mem_singleton] at wy wz ny nz
  have cd : c=d := by grind
  subst d
  have small : V ⊆ ({a,b,c} : Finset β) := by
    intro g gv
    obtain ⟨t,tf,gt⟩ := some g gv
    obtain ⟨s,_,et⟩ := pair_at (two t tf) gt
    obtain ⟨i,it,ix⟩ := hit t tf x xf
    obtain ⟨j,jt,jy⟩ := hit t tf y yf
    obtain ⟨l,lt,lz⟩ := hit t tf z zf
    simp only [et,ex,ey,ez,mem_insert,mem_singleton] at it ix jt jy lt lz ⊢
    grind
  have := card_le_card small
  have := card_insert_le a ({b,c} : Finset β)
  have := card_le_two (a:=b) (b:=c)
  omega

namespace Data
variable {L : Finset (Finset α)} {F : Finset α}

/-- Ordered five-row covering pairs are confined to the indicated product. -/
structure ProductCut (L : Finset (Finset α)) (F I O : Finset α) : Prop where
  row : F ∈ L
  independent : ∀ x ∈ F, ∀ y ∈ F, ¬ ∀ R ∈ L, x ∈ R ∨ y ∈ R
  product : ∀ x ∈ F, ∀ y, y ∉ F → (∀ R ∈ L, x ∈ R ∨ y ∈ R) → x ∈ I ∧ y ∈ O

variable {I O : Finset α}

theorem forbid_equality (cut : ProductCut L F I O) (size : L.card=5)
    (inter : ∀ R ∈ L, (F ∩ R).Nonempty)
    (un : ∀ R ∈ L, F.card=R.card)
    (eq : ∀ x ∈ F, (index L x).card=2) : False := by
  have cv : (L.erase F).card=4 := by rw [card_erase_of_mem cut.row,size]
  apply restrict_pairs (F:=F) cv (index L) eq
  · intro x xf y yf
    have := cut.independent x xf y yf
    push Not at this
    obtain ⟨R,r,nx,ny⟩ := this
    exact ⟨R,mem_filter.mpr ⟨r,nx⟩,mem_filter.mpr ⟨r,ny⟩⟩
  · intro R r
    obtain ⟨ne,rl⟩ := mem_erase.mp r
    have ns : ¬ F ⊆ R := fun h => ne (eq_of_subset_of_card_le h (un R rl).ge).symm
    obtain ⟨x,xf,nx⟩ := not_subset.mp ns
    exact ⟨x,xf,mem_filter.mpr ⟨rl,nx⟩⟩
  · intro R r
    obtain ⟨x,h⟩ := inter R (mem_erase.mp r).2
    obtain ⟨xf,xr⟩ := mem_inter.mp h
    exact ⟨x,xf,fun p => (mem_filter.mp p).2 xr⟩
  · intro x xf R r
    obtain ⟨rl,nx⟩ := mem_filter.mp r
    exact mem_erase.mpr ⟨by rintro rfl; exact nx xf,rl⟩

#print axioms forbid_equality
end Data
end PairBarrier
