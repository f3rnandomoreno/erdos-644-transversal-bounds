import DualWeak
import DualLone

namespace FractionalDual

/-- Geometric inputs from F. Moreno Ruiz, Mean intersections and
fractional transversals, triangle and linear four-row lemmas, plus the refined test in DualFour.
Contacts are
in units of m. The inputs include repeated positions. -/
structure Geometry (ι : Type*) where
  w : ι → ι → ℚ
  nn : ∀ i j, 0 ≤ w i j
  sym : ∀ i j, w i j = w j i
  tri : ∀ i j k, w i j ≤ 5/3 → w i k ≤ 5/3 → w j k ≤ 5/3 →
    Weak (w i j) (w i k) (w j k)
  geom : ∀ i j k l, 5/3 ≤ w i k → w i k ≤ w j l →
    24+1/22 < 8*w i k + 4*w j l + 3*(w i j+w k l+w i l+w j k)

  fine : ∀ i j k l, 5/3 ≤ w i k → w i k ≤ w j l →
    1/31+5*(w j l-w i k)/31 < w i k+w j l+(w i j+w k l+w i l+w j k)/2-4

variable {ι : Type*} (G : Geometry ι)

structure Potential where
  val : ι → ℚ
  pos : ∀ i, 0 ≤ val i
  covers : ∀ i j, 19/20 - G.w i j ≤ val i + val j

variable {G} (L : Potential G)

structure Pair where
  a : ι
  b : ι
  bind : L.val a + L.val b = 19/20 - G.w a b

variable {L}
namespace Pair

def flip (P : Pair L) : Pair L := ⟨P.b, P.a, by rw [add_comm, P.bind, G.sym]⟩
def s (P : Pair L) := G.w P.a P.b
def x (P : Pair L) := L.val P.a - L.val P.b
def u (P : Pair L) := P.x / (9/2-P.s)

theorem cert (P : Pair L) : End P.s P.x P.u := by
  have p := L.pos P.a
  have q := L.pos P.b
  have cap : P.s ≤ 19/20 := by unfold s; linarith only [p,q,P.bind]
  refine ⟨G.nn _ _, cap, ?_, ?_, ?_⟩
  · unfold x s
    linarith only [p,P.bind]
  · unfold x s
    linarith only [q,P.bind]
  unfold u
  rw [mul_div_cancel₀ _ (show (9:ℚ)/2-P.s ≠ 0 by linarith only [cap])]

theorem flip_u (P : Pair L) : P.flip.u = -P.u := by
  unfold u x s flip
  change (L.val P.b-L.val P.a)/(9/2-G.w P.b P.a) =
    -((L.val P.a-L.val P.b)/(9/2-G.w P.a P.b))
  rw [G.sym P.b P.a, ← neg_div, neg_sub]

def cross (P Q : Pair L) := cost P.u Q.u (G.w P.a Q.a) (G.w P.a Q.b) (G.w P.b Q.a) (G.w P.b Q.b)
def one (P : Pair L) (i : ι) := halfCost P.u (G.w P.a i) (G.w P.b i)

theorem row (P Q : Pair L) : P.flip.cross Q = P.cross Q := by
  unfold cross
  rw [flip_u]
  exact rowFlip _ _ _ _ _ _

theorem col (P Q : Pair L) : P.cross Q.flip = P.cross Q := by
  unfold cross
  rw [flip_u]
  exact colFlip _ _ _ _ _ _

theorem symm (P Q : Pair L) : Q.cross P = P.cross Q := by
  unfold cross
  rw [G.sym Q.a P.a, G.sym Q.a P.b, G.sym Q.b P.a, G.sym Q.b P.b]
  exact swap _ _ _ _ _ _

theorem loneRow (P : Pair L) (i : ι) (hi : L.val i = 0) : 1/62 < P.one i := by
  apply mixed P.cert
  · unfold s x
    linarith only [L.covers P.a i,hi,P.bind]
  · unfold s x
    linarith only [L.covers P.b i,hi,P.bind]
  have sp : G.w P.a P.b ≤ 5/3 := by have c := P.cert.cap; unfold s at c; linarith only [c]
  by_cases a : 5/3 < G.w P.a i
  · exact Or.inl a
  by_cases b : 5/3 < G.w P.b i
  · exact Or.inr (Or.inl b)
  exact Or.inr (Or.inr (G.tri P.a P.b i sp (le_of_not_gt a) (le_of_not_gt b)))

private theorem ordered (P Q : Pair L) (ha : 5/3 < G.w P.a Q.a)
    (ad : G.w P.a Q.a ≤ G.w P.b Q.b) : 1/31 < P.cross Q := by
  apply opposite P.cert Q.cert _ _ ha.le ad (G.geom _ _ _ _ ha.le ad) (G.fine _ _ _ _ ha.le ad)
  · unfold s x
    linarith only [L.covers P.a Q.b, P.bind, Q.bind]
  unfold s x
  linarith only [L.covers P.b Q.a, P.bind, Q.bind]

private theorem diagonal (P Q : Pair L) (ha : 5/3 < G.w P.a Q.a)
    (hd : 5/3 < G.w P.b Q.b) : 1/31 < P.cross Q := by
  rcases le_total (G.w P.a Q.a) (G.w P.b Q.b) with h | h
  · exact ordered P Q ha h
  rw [← row, ← col]
  exact ordered P.flip Q.flip hd h

private theorem top (P Q : Pair L) (ha : 5/3 < G.w P.a Q.a)
    (hb : 5/3 < G.w P.a Q.b) (hc : G.w P.b Q.a ≤ 5/3)
    (hd : G.w P.b Q.b ≤ 5/3) : 1/31 < P.cross Q := by
  apply adjacent P.cert Q.cert ha.le hb.le (G.nn _ _) (G.nn _ _)
  have q : G.w Q.a Q.b ≤ 5/3 := by have c := Q.cert.cap; unfold s at c; linarith only [c]
  rw [G.sym P.b Q.a] at hc ⊢
  rw [G.sym P.b Q.b] at hd ⊢
  exact G.tri Q.a Q.b P.b q hc hd

private theorem first (P Q : Pair L) (ha : 5/3 < G.w P.a Q.a) : 1/31 < P.cross Q := by
  by_cases d : 5/3 < G.w P.b Q.b
  · exact diagonal P Q ha d
  have hd := le_of_not_gt d
  by_cases b : 5/3 < G.w P.a Q.b
  · by_cases c : 5/3 < G.w P.b Q.a
    · rw [← col]
      exact diagonal P Q.flip b c
    exact top P Q ha b (le_of_not_gt c) hd
  have hb := le_of_not_gt b
  by_cases c : 5/3 < G.w P.b Q.a
  · rw [← symm]
    rw [G.sym P.a Q.a] at ha
    rw [G.sym P.b Q.a] at c
    rw [G.sym P.a Q.b] at hb
    rw [G.sym P.b Q.b] at hd
    exact top Q P ha c hb hd
  have hc := le_of_not_gt c
  have sp : G.w P.a P.b ≤ 5/3 := by have z := P.cert.cap; unfold s at z; linarith only [z]
  have sq : G.w Q.a Q.b ≤ 5/3 := by have z := Q.cert.cap; unfold s at z; linarith only [z]
  apply lone P.cert Q.cert _ _ _ ha.le hd
  · exact (G.tri _ _ _ sp hb hd).sum (G.nn _ _) (G.nn _ _) (G.nn _ _)
  · rw [G.sym P.b Q.a] at hc ⊢
    rw [G.sym P.b Q.b] at hd ⊢
    exact (G.tri _ _ _ sq hc hd).sum (G.nn _ _) (G.nn _ _) (G.nn _ _)
  · unfold s x
    linarith only [L.covers P.a Q.b, P.bind, Q.bind]
  · unfold s x
    linarith only [L.covers P.b Q.a, P.bind, Q.bind]
  unfold s x
  linarith only [L.covers P.b Q.b, P.bind, Q.bind]

theorem compare (P Q : Pair L) : 1/31 < P.cross Q := by
  by_cases a : 5/3 < G.w P.a Q.a
  · exact first P Q a
  by_cases b : 5/3 < G.w P.a Q.b
  · rw [← col]
    exact first P Q.flip b
  by_cases c : 5/3 < G.w P.b Q.a
  · rw [← row]
    exact first P.flip Q c
  by_cases d : 5/3 < G.w P.b Q.b
  · rw [← row, ← col]
    exact first P.flip Q.flip d
  have ha := le_of_not_gt a
  have hb := le_of_not_gt b
  have hc := le_of_not_gt c
  have hd := le_of_not_gt d
  have sp : G.w P.a P.b ≤ 5/3 := by have z := P.cert.cap; unfold s at z; linarith only [z]
  have sq : G.w Q.a Q.b ≤ 5/3 := by have z := Q.cert.cap; unfold s at z; linarith only [z]
  apply weak P.cert Q.cert
  refine ⟨P.cert.cap, Q.cert.cap, ?_, ?_, G.tri _ _ _ sp ha hc,
    G.tri _ _ _ sp hb hd, ?_, ?_⟩
  · unfold s
    linarith only [L.covers P.a Q.a, L.covers P.b Q.b, P.bind,Q.bind]
  · unfold s
    linarith only [L.covers P.a Q.b, L.covers P.b Q.a, P.bind,Q.bind]
  · rw [G.sym P.a Q.a] at ha ⊢
    rw [G.sym P.a Q.b] at hb ⊢
    exact G.tri _ _ _ sq ha hb
  rw [G.sym P.b Q.a] at hc ⊢
  rw [G.sym P.b Q.b] at hd ⊢
  exact G.tri _ _ _ sq hc hd

#print axioms compare
#print axioms loneRow
end Pair
end FractionalDual
