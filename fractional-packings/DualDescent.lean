import DualPotential

open Finset
namespace FractionalDual
variable {ι : Type*} {G : Geometry ι} {L : Potential G}
variable {p : Vec ι}

namespace Pair

def descent (P : Pair L) (p : Vec ι) : Vec ι := fun i => (1/62-P.one i) / p i

theorem descent_eq (P : Pair L) (hp : ∀ i, p i = 71/40+L.val i) (i : ι) :
    p i * P.descent p i = 1/62 - P.one i := by
  have pos : 0 < p i := by linarith only [hp i,L.pos i]
  exact mul_div_cancel₀ _ pos.ne'

theorem descent_pair (P Q : Pair L) (hp : ∀ i, p i = 71/40+L.val i) :
    P.descent p Q.a + P.descent p Q.b < 0 := by
  have a : 0 < p Q.a := by linarith only [hp Q.a,L.pos Q.a]
  have b : 0 < p Q.b := by linarith only [hp Q.b,L.pos Q.b]
  have S : p Q.a+p Q.b = 9/2-Q.s := by
    unfold s
    linarith only [hp Q.a,hp Q.b,Q.bind]
  have D : (p Q.a+p Q.b)*Q.u = p Q.a - p Q.b := by
    rw [S, ← Q.cert.tilt]
    unfold x
    linarith only [hp Q.a,hp Q.b]
  have cross : P.cross Q = (1-Q.u)*P.one Q.a+(1+Q.u)*P.one Q.b := by
    unfold cross cost one halfCost
    ring
  have k := P.compare Q
  rw [cross] at k
  have hi := mul_lt_mul_of_pos_left k (add_pos a b)
  have f := congrArg (fun z : ℚ => z*(P.one Q.a-P.one Q.b)) D
  have g := congrArg (fun z : ℚ => z*p Q.b) (P.descent_eq hp Q.a)
  have h := congrArg (fun z : ℚ => z*p Q.a) (P.descent_eq hp Q.b)
  apply lt_of_mul_lt_mul_left _ (mul_pos a b).le
  linarith only [hi,f,g,h]

end Pair
namespace Law

variable [Fintype ι] (M : Law ι)

def rowMean (G : Geometry ι) (i : ι) := ∑ j, M.mass j * G.w i j

private theorem gain (P : Pair L) (hp : ∀ i, p i = 71/40+L.val i)
    (low : ∀ i, M.rowMean G i ≤ 1+1/124) : 0 ≤ M.dot p (P.descent p) := by
  have a := mul_le_mul_of_nonneg_left (low P.a)
    (show 0 ≤ 1-P.u by linarith only [P.cert.upper])
  have b := mul_le_mul_of_nonneg_left (low P.b) P.cert.positive.le
  have eq : M.dot p (P.descent p) =
      (2+1/62)*(∑ i, M.mass i) -
      (1-P.u)*M.rowMean G P.a - (1+P.u)*M.rowMean G P.b := by
    unfold rowMean dot
    rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc, P.descent_eq hp]
    unfold Pair.one halfCost
    ring
  rw [eq,M.total]
  linarith only [a,b]

private theorem fall [DecidableEq ι] (P : Pair L) (hp : ∀ i, p i = 71/40+L.val i)
    (pi : M.ok (M.cuts G) p) (least : ∀ z, M.ok (M.cuts G) z → M.dot p p ≤ M.dot z z) :
    M.dot p (P.descent p) < 0 := by
  have pos : ∀ i, 0 < p i := fun i => by linarith only [hp i,L.pos i]
  have pp : 0 < M.dot p p := sum_pos
    (fun i _ => mul_pos (mul_pos (M.pos i) (pos i)) (pos i)) M.support
  apply M.strictVariation pi pp least
  intro j hj eq
  rcases mem_union.mp hj with e|e
  · obtain ⟨i,_,rfl⟩ := mem_image.mp e
    have low : p i = 71/40 := (M.unit i p).symm.trans eq
    have hi := P.loneRow i (by linarith only [hp i,low])
    change M.dot (M.basis i) _ < _
    rw [M.unit]
    apply lt_of_mul_lt_mul_left _ (pos i).le
    rw [P.descent_eq hp,mul_zero]
    linarith only [hi]
  obtain ⟨⟨i,k⟩,_,rfl⟩ := mem_image.mp e
  have low : p i+p k = 9/2-G.w i k := (M.both i k p).symm.trans eq
  let Q : Pair L := ⟨i,k,by linarith only [hp i,hp k,low]⟩
  change M.dot (M.pairDir i k) _ < _
  rw [M.both]
  exact P.descent_pair Q hp

/-- If all contact means are at most 125/124, all contacts exceed 19/20.
No integral support or six-row minimum restriction is used. -/
theorem floor (low : ∀ i, M.rowMean G i ≤ 1+1/124) : ∀ i j, 19/20 < G.w i j := by
  classical
  by_contra! h
  obtain ⟨L,p,hp,pi,least⟩ := M.potential G
  obtain ⟨P⟩ := M.active_pair G hp pi least h
  exact (M.fall P hp pi least).not_ge (M.gain P hp low)

#print axioms floor
end Law
end FractionalDual
