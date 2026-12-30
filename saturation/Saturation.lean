import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Saturation
open Finset
variable {α : Type*} [DecidableEq α]

-- E is a finite list of pair representatives (one orientation per pair).
def lost (E : Finset (α × α)) (Z : Finset α) :=
  E.filter fun p => p.1 ∈ Z ∧ p.2 ∈ Z

def kept (E : Finset (α × α)) (G : Finset α) :=
  E.filter fun p => p.1 ∈ G ∨ p.2 ∈ G

theorem prefixLoss (C D S G : Finset α) (E : Finset (α × α)) (q T e s : ℕ)
    (cd : Disjoint C D) (sd : S ⊆ D) (size : S.card + C.card = T)
    (tr : D.card + 2*C.card = T + q + s)
    (reply : Disjoint G (C ∪ S))
    (first : q ≤ C.card + (G ∩ D).card)
    (second : C.card + (G ∩ D).card = q → e ≤ (kept E G).card) :
    C.card + (G ∩ D).card ≤ q + s ∧
    (s = 0 → G ∩ D = D \ S ∧ (lost E (C ∪ S)).card + e ≤ E.card) ∧
    (E.card < (lost E (C ∪ S)).card + e →
       q < C.card + (G ∩ D).card ∧ (s = 1 → G ∩ D = D \ S)) := by
  have split := card_sdiff_add_card_eq_card sd
  have sub : G ∩ D ⊆ D \ S := by
    simp only [disjoint_left] at reply
    intro x hx
    obtain ⟨g,d⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨d,fun z => reply g (mem_union_right _ z)⟩
  have bound := card_le_card sub
  have di : Disjoint (lost E (C ∪ S)) (kept E G) := by
    simp only [lost,kept,disjoint_left,mem_filter] at *
    grind
  have pay := card_le_card (union_subset (filter_subset (fun p : α × α =>
    p.1 ∈ C ∪ S ∧ p.2 ∈ C ∪ S) E) (filter_subset (fun p : α × α =>
    p.1 ∈ G ∨ p.2 ∈ G) E))
  change (lost E (C ∪ S) ∪ kept E G).card ≤ E.card at pay
  rw [card_union_of_disjoint di] at pay
  have cz : (C ∪ S).card = T := by
    rw [card_union_of_disjoint (cd.mono_right sd)]
    omega
  refine ⟨by omega,fun hs => ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩,?_⟩
  intro h
  exact ⟨by omega,fun _ => eq_of_subset_of_card_le sub (by omega)⟩

-- Omission identities. All variables below are integer counts.
theorem triangle (x y z w : ℤ)
    (a : x+y=w) (b : x+z=w) (c : y+z=w) :
    2*x=w ∧ 2*y=w ∧ 2*z=w := by omega

theorem capacity (w r b g x y : ℤ) (bg : g ≤ b) (yb : 0 ≤ y)
    (ww : 2*w=r-b) (deg : w-3*g ≤ 2*(x-y)) : r-7*b ≤ 4*x := by omega

-- f = floor(T²/4), b = 4B, m = |M|. Input is four times the average bound,
-- multiplied once more by two to clear the factor in B.
theorem exclusion (d l r a h w k T b m f : ℤ)
    (dd : 2 ≤ d) (ll : 0 ≤ l) (rr : 0 ≤ r) (range : l+r < d)
    (aa : 0 ≤ a) (hh : 0 ≤ h)
    (base : k=4*d+l) (target : T=3*d+l) (half : 2*w=r)
    (balance : a+h=l+w) (width : b=4*d+4*l+r)
    (mass : 4*m=8*a+5*r)
    (rounding : T*T-1 ≤ 4*f)
    (pairs : 8*f ≤ 2*h*k+8*h*w+b*m+8*a*(a+w)) : False := by
  have bh : 2*h*k+8*h*w ≤ 2*h*(b+4*d) := by
    nlinarith only [mul_nonneg hh (show 0 ≤ b+4*d-k-4*w by omega)]
  have ba : 8*a*(a+w) ≤ 8*a*d := by
    nlinarith only [mul_nonneg aa (show 0 ≤ d-a-w by omega)]
  have upper : 32*f ≤ 4*(b+4*d)*(2*l+r)+5*b*r := by
    linarith only [pairs,bh,ba,congrArg (fun x => b*x) mass,
      congrArg (fun x => (b+4*d)*x) (show 2*(a+h)=2*l+r by omega)]
  have inc : 4*(b+4*d)*(2*l+r)+5*b*r ≤
      4*(9*d+3*l)*(d+l)+5*(5*d+3*l)*(d-l) := by
    have h1 := mul_le_mul_of_nonneg_right (show b+4*d ≤ 9*d+3*l by omega)
      (show 0 ≤ 2*l+r by omega)
    have h2 := mul_le_mul_of_nonneg_left (show 2*l+r ≤ d+l by omega)
      (show 0 ≤ 9*d+3*l by omega)
    have h3 := mul_le_mul_of_nonneg_right (show b ≤ 5*d+3*l by omega) rr
    have h4 := mul_le_mul_of_nonneg_left (show r ≤ d-l by omega)
      (show 0 ≤ 5*d+3*l by omega)
    linarith
  subst T
  nlinarith only [rounding,upper,inc,mul_nonneg (show 0 ≤ d-2 by omega)
    (show 0 ≤ d+2 by omega),mul_nonneg (show 0 ≤ d by omega) ll,sq_nonneg l]

-- J5 in integer homogeneous coordinates, normalized by d² in the text.
theorem endpoint (d r h : ℤ) (dr : r ≤ d)
    (hh : 0 ≤ h) (hr : 4*h ≤ r) :
    6*r*d+2*r*r+h*(4*d-7*r)+12*h*h ≤ 8*d*d := by
  nlinarith only [mul_nonneg hh (show 0 ≤ r-4*h by omega),
    mul_nonneg (show 0 ≤ d-r by omega) (show 0 ≤ r-4*h by omega),
    mul_nonneg (show 0 ≤ d-r by omega) (show 0 ≤ 8*d+r by omega)]

#print axioms prefixLoss
#print axioms triangle
#print axioms capacity
#print axioms exclusion
#print axioms endpoint
end Saturation
