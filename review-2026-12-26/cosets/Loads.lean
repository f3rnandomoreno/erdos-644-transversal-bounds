import Std
/-!
Numerical core of the pencil-and-line bound. Integers are used throughout,
including for the two intermediate ceilings which can have negative inputs.
The placement and syndrome-repair arguments are separate from the arithmetic.
-/
namespace CosetLoads
def eps (d : Int) : Int := if d = 0 then 2 else d % 2
def threshold (k n d : Int) : Int := (4*k-n+d+eps d+2)/3
def target (k : Int) : Int := (3*k+5)/4
def Room (k n d r : Int) : Prop :=
  3*k+d ≤ 2*n ∧ 12*r+7*d+12 ≤ 4*(n-k) ∧
  2*n ≤ 5*k+2*d-6*r-6 ∧ 18*r+8 ≤ 2*(n-k)+d

theorem clean {k n d r : Int} (hk : 70 ≤ k) (hr : 13*r ≤ k)
    (hd : 0 ≤ d) (hs : d ≤ r+1) (lo : 7*k ≤ 4*n) (hi : 5*n ≤ 11*k) :
    Room k n d r := by
  unfold Room
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem eps_range (d : Int) : 0 ≤ eps d ∧ eps d ≤ 2 := by
  unfold eps
  split <;> omega

theorem split_parity (d base : Int) (hd : 0 ≤ d) :
    ∃ b c : Int, 0 ≤ b ∧ 0 ≤ c ∧ b+c=d ∧
      d-2 ≤ 2*b ∧ 2*b ≤ d+2 ∧ d-2 ≤ 2*c ∧ 2*c ≤ d+2 ∧
      (base+b)%2 + (base+c)%2 ≤ eps d := by
  unfold eps
  by_cases z : d = 0
  · subst d
    refine ⟨0,0,?_⟩
    simp only [ite_true]
    omega
  rw [ite_eq_right z]
  by_cases odd : d % 2 = 1
  · refine ⟨d/2,d-d/2,?_⟩
    have e : d-d/2 = d/2+1 := by omega
    rw [e]
    omega
  by_cases even : (base+d/2)%2 = 0
  · refine ⟨d/2,d/2,?_⟩
    omega
  refine ⟨d/2-1,d/2+1,?_⟩
  omega

/-- Nine class sizes, with X1 = u-x, Y1 = u-y, Z1 = v-z, R = h.
The three displayed bounds are the loads of Fa, Fb, Fc in that order. -/
def Layout (k n d r q : Int) : Prop :=
  ∃ u v h x y z b c : Int,
   0 ≤ b ∧ 0 ≤ c ∧ b+c=d ∧ 0 ≤ x ∧ 0 ≤ y ∧
   r ≤ u-x ∧ r ≤ u-y ∧ r ≤ z ∧ 3*r ≤ v-z ∧ 0 ≤ h ∧
   (u-x)+x+(u-y)+y+(v-z)+z+h+b+c=n ∧
   2*u+b+c=k ∧ u+v=k ∧ h+x+y+z=k ∧
   (v-z)+y+x ≤ q ∧ z+(u-y)+b+x ≤ q ∧ z+y+(u-x)+c ≤ q

theorem load_bound {k n d r : Int} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hs : d ≤ r+1) (parity : k%2=d%2) (room : Room k n d r) :
    Layout k n d r (threshold k n d) := by
  obtain ⟨h0,h1,h2,h3⟩ := room
  let u := (k-d)/2
  let v := k-u
  let h := n-2*u-v-d
  let delta := k-h
  let q := threshold k n d
  have he := eps_range d
  have hq : 4*k-n+d+eps d ≤ 3*q ∧ 3*q ≤ 4*k-n+d+4 := by
    unfold q threshold
    omega
  have hu : 2*u=k-d := by omega
  obtain ⟨b,c,hb,hc,bc,b1,b2,c1,c2,hp⟩ := split_parity d (u+delta-q) hd
  let B := u+delta-q+b
  let G := u+delta-q+c
  let x := (G+1)/2
  let y := (B+1)/2
  let z := delta-x-y
  have hx : 2*x=G+G%2 := by unfold x; omega
  have hy : 2*y=B+B%2 := by unfold y; omega
  have hp' : B%2 + G%2 ≤ eps d := hp
  have hv : 2*v=k+d := by omega
  have hh : 2*h=2*n-3*k-d := by omega
  have hg : -1 ≤ G := by omega
  have hB : -1 ≤ B := by omega
  refine ⟨u,v,h,x,y,z,b,c,hb,hc,bc,?_⟩
  repeat' apply And.intro
  all_goals omega

theorem closes {k n d q : Int} (_hd : 0 ≤ d)
    (room : k+q ≤ n) (short : d ≤ n-q-k+1) (budget : 3*k+2 ≤ 4*q) :
    threshold k n d ≤ q := by
  unfold threshold eps
  split <;> omega

/-- Class bound for seven near-equal sizes, by residue mod 7. -/
def cb (n : Int) : Int :=
  3*(n/7) + if n%7=0 then 0 else if n%7=1 then 1 else if n%7≤4 then 2 else 3

theorem cb_bound (n : Int) : 7*cb n ≤ 3*n+8 := by
  unfold cb
  split <;> first | omega | (split <;> first | omega | (split <;> omega))

/-- The arithmetic consequence of the seven-line test in Section 6. -/
theorem ground_bound {k n r : Int} (hk : 70 ≤ k) (hr : 0 ≤ r) (small : 13*r ≤ k)
    (test : r ≤ k → 2*r ≤ n/7 → cb n ≤ n-k-r → False) :
    4*n ≤ 7*(k+r)+1 := by
  have hc := cb_bound n
  by_cases lo : 7*k ≤ 4*n
  · have bad : ¬ cb n ≤ n-k-r := test (by omega) (by omega)
    omega
  · omega

/-- Numerical reduction of the all-n upper bound to three combinatorial inputs:
the dense test, a short syndrome when no small transversal exists, and the
realization of a layout as a certificate together with the Fano obstruction. -/
theorem reduction {k n d r t : Int} (hk : 70 ≤ k) (hr : 0 ≤ r)
    (small : 13*r ≤ k) (hd : 0 ≤ d) (hs : d ≤ r+1) (parity : k%2=d%2)
    (trivialBound : t ≤ n-k+1)
    (test : r ≤ k → 2*r ≤ n/7 → cb n ≤ n-k-r → False)
    (short : ∀ q : Int, q < t → r ≤ q → r+1 ≤ n-q → d ≤ n-q-k+1)
    (certificate : ∀ q : Int, Layout k n d r q → t ≤ q) :
    4*n ≤ 7*(k+r)+1 ∧ t ≤ target k := by
  have ground := ground_bound hk hr small test
  refine ⟨ground, ?_⟩
  let q := target k
  have hq : 3*k+2 ≤ 4*q := by unfold q target; omega
  by_cases ht : q < t
  · have hw : k+q ≤ n := by omega
    have room : Room k n d r := clean hk small hd hs (by omega) (by omega)
    have h := certificate _ (load_bound hd hr hs parity room)
    have close := closes hd hw (short q ht (by omega) (by omega)) hq
    change t ≤ q; omega
  · exact Int.le_of_not_gt ht

inductive Point where
  | o | a | ap | b | bp | c | cp
  deriving DecidableEq, Repr
inductive Line where
  | LA | LB | LC | LD | Fa | Fb | Fc
  deriving DecidableEq, Repr
open Point Line

def onLine (l : Line) (v : Point) : Bool :=
  match l with
  | LA => [o,a,ap].contains v
  | LB => [o,b,bp].contains v
  | LC => [o,c,cp].contains v
  | LD => [a,b,c].contains v
  | Fa => [a,bp,cp].contains v
  | Fb => [ap,b,cp].contains v
  | Fc => [ap,bp,c].contains v

theorem common (x y : Point) : ∃ l, onLine l x = true ∧ onLine l y = true := by
  cases x <;> cases y <;> first
    | exact ⟨LA, rfl, rfl⟩
    | exact ⟨LB, rfl, rfl⟩
    | exact ⟨LC, rfl, rfl⟩
    | exact ⟨LD, rfl, rfl⟩
    | exact ⟨Fa, rfl, rfl⟩
    | exact ⟨Fb, rfl, rfl⟩
    | exact ⟨Fc, rfl, rfl⟩

variable {V : Type}
def P7 (H : (V → Prop) → Prop) : Prop :=
  ∀ E : Line → V → Prop, (∀ l, H (E l)) → ∃ x y, ∀ l, E l x ∨ E l y

def load (U : List V) (lab : V → Point) (l : Line) : Int :=
  ((U.countP (fun x => onLine l (lab x))) : Int)

def hasRow (H : (V → Prop) → Prop) (lab : V → Point) (l : Line) : Prop :=
  ∃ E, H E ∧ ∀ x, E x → onLine l (lab x) = false

theorem fano {U : List V} {H : (V → Prop) → Prop} {lab : V → Point} {q : Int}
    (localSeven : P7 H)
    (known : ∀ l, hasRow H lab l ∨ load U lab l ≤ q) :
    ∃ T : V → Bool, (U.countP T : Int) ≤ q ∧ ∀ E, H E → ∃ x, E x ∧ T x = true := by
  classical
  apply Classical.byContradiction
  intro neg
  have avail (l : Line) : hasRow H lab l := by
    rcases known l with a | b
    · exact a
    · apply Classical.byContradiction
      intro no
      refine neg ⟨fun x => onLine l (lab x), b, ?_⟩
      intro E he
      apply Classical.byContradiction
      intro hn
      refine no ⟨E,he,?_⟩
      intro x hx
      cases h : onLine l (lab x) with
      | false => rfl
      | true => exact (hn ⟨x,hx,h⟩).elim
  let E := fun l => Classical.choose (avail l)
  obtain ⟨x,y,hits⟩ := localSeven E (fun l => (Classical.choose_spec (avail l)).1)
  obtain ⟨l,hx,hy⟩ := common (lab x) (lab y)
  have miss := (Classical.choose_spec (avail l)).2
  rcases hits l with ex | ey
  · exact Bool.noConfusion (hx.symm.trans (miss x ex))
  · exact Bool.noConfusion (hy.symm.trans (miss y ey))

def pop (U : List V) (lab : V → Point) (v : Point) : Int :=
  ((U.countP (fun x => lab x == v)) : Int)

theorem free_counts (U : List V) (lab : V → Point) :
    load U lab Fa = pop U lab a + pop U lab bp + pop U lab cp ∧
    load U lab Fb = pop U lab ap + pop U lab b + pop U lab cp ∧
    load U lab Fc = pop U lab ap + pop U lab bp + pop U lab c := by
  induction U with
  | nil => simp [load,pop]
  | cons x xs ih =>
    unfold load pop at *
    cases h : lab x <;> simp [h, onLine] at * <;> omega

/-- Input to the realization step. The four named lines have actual edges,
and the populations after repair are exactly those of the nine slots. -/
def Realized (U : List V) (H : (V → Prop) → Prop) (lab : V → Point)
    (u v x y z tb tc : Int) : Prop :=
  hasRow H lab LA ∧ hasRow H lab LB ∧ hasRow H lab LC ∧ hasRow H lab LD ∧
  pop U lab a = v-z ∧ pop U lab ap = z ∧ pop U lab b = u-y+tb ∧
  pop U lab bp = y ∧ pop U lab c = u-x+tc ∧ pop U lab cp = x

theorem certificate_bound {U : List V} {H : (V → Prop) → Prop} {lab : V → Point}
    {u v x y z tb tc q : Int} (localSeven : P7 H)
    (placed : Realized U H lab u v x y z tb tc)
    (ha : (v-z)+y+x ≤ q) (hb : z+(u-y)+tb+x ≤ q) (hc : z+y+(u-x)+tc ≤ q) :
    ∃ T : V → Bool, (U.countP T : Int) ≤ q ∧ ∀ E, H E → ∃ j, E j ∧ T j = true := by
  obtain ⟨A,B,C,D,h1,h2,h3,h4,h5,h6⟩ := placed
  have loads := free_counts U lab
  apply fano (lab := lab) localSeven
  intro l
  cases l with
  | LA => exact .inl A
  | LB => exact .inl B
  | LC => exact .inl C
  | LD => exact .inl D
  | Fa => right; omega
  | Fb => right; omega
  | Fc => right; omega

structure Mark where
  pt : Point
  A : Bool
  B : Bool
  C : Bool
  D : Bool

def allowed (m : Mark) : Prop :=
  (m.A = true → onLine LA m.pt = false) ∧ (m.B = true → onLine LB m.pt = false) ∧
  (m.C = true → onLine LC m.pt = false) ∧ (m.D = true → onLine LD m.pt = false)
instance (m : Mark) : Decidable (allowed m) := by unfold allowed; infer_instance

def single (m : Mark) : Bool := m.A.toNat + m.B.toNat + m.C.toNat == 1
def absent (m : Mark) : Bool := !(m.A || m.B || m.C || m.D)

theorem point_lower (m : Mark) : allowed m →
    m.A.toNat+m.B.toNat+m.C.toNat+m.D.toNat+(single m).toNat+(absent m).toNat ≤
    1+(onLine Fa m.pt).toNat+(onLine Fb m.pt).toNat+(onLine Fc m.pt).toNat := by
  obtain ⟨p,A,B,C,D⟩ := m
  cases p <;> cases A <;> cases B <;> cases C <;> cases D <;> decide

theorem total_lower (U : List Mark) (ha : ∀ i ∈ U, allowed i) :
    (U.countP Mark.A : Int)+U.countP Mark.B+U.countP Mark.C+U.countP Mark.D+
      U.countP single+U.countP absent ≤
    U.length + load U Mark.pt Fa + load U Mark.pt Fb + load U Mark.pt Fc := by
  induction U with
  | nil => simp [load]
  | cons m ms ih =>
    have step := point_lower m (ha m (by simp))
    have tail := ih (fun i hi => ha i (by simp [hi]))
    unfold load at *
    simp only [List.countP_cons, List.length_cons] at *
    have bin (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
    simp only [bin] at step
    omega

theorem lower_bound (U : List Mark) (ha : ∀ i ∈ U, allowed i) (k d q : Int)
    (A : (U.countP Mark.A : Int) = k) (B : (U.countP Mark.B : Int) = k)
    (C : (U.countP Mark.C : Int) = k) (D : (U.countP Mark.D : Int) = k)
    (syndrome : d ≤ U.countP single)
    (fa : load U Mark.pt Fa ≤ q) (fb : load U Mark.pt Fb ≤ q)
    (fc : load U Mark.pt Fc ≤ q) :
    (4*k-U.length+d+2)/3 ≤ q := by
  have lower := total_lower U ha
  omega

/-- The nonnumerical placement hypothesis only requires four actual
edges in the stated complements and the six noncentral populations.
It does not assume any inequalities for the three free loads. -/
def Placement (U : List V) (H : (V → Prop) → Prop) (k n d r : Int) : Prop :=
  ∀ u v h x y z tb tc : Int,
   0 ≤ tb → 0 ≤ tc → tb+tc=d → 0 ≤ x → 0 ≤ y →
   r ≤ u-x → r ≤ u-y → r ≤ z → 3*r ≤ v-z → 0 ≤ h →
   (u-x)+x+(u-y)+y+(v-z)+z+h+tb+tc=n →
   2*u+tb+tc=k → u+v=k → h+x+y+z=k →
   ∃ lab, Realized U H lab u v x y z tb tc

theorem upper_from_placement {U : List V} {H : (V → Prop) → Prop} {k d r t : Int}
    (hk : 70 ≤ k) (hr : 0 ≤ r) (small : 13*r ≤ k)
    (hd : 0 ≤ d) (hs : d ≤ r+1) (parity : k%2=d%2)
    (trivialBound : t ≤ (U.length : Int)-k+1)
    (test : r ≤ k → 2*r ≤ (U.length : Int)/7 →
      cb U.length ≤ (U.length : Int)-k-r → False)
    (short : ∀ q : Int, q < t → r ≤ q → r+1 ≤ (U.length : Int)-q →
      d ≤ (U.length : Int)-q-k+1)
    (localSeven : P7 H)
    (minHit : ∀ T : V → Bool, (∀ E, H E → ∃ j, E j ∧ T j = true) →
      t ≤ (U.countP T : Int))
    (place : Placement U H k U.length d r) :
    4*(U.length : Int) ≤ 7*(k+r)+1 ∧ t ≤ target k := by
  apply reduction hk hr small hd hs parity trivialBound test short
  intro q hq
  obtain ⟨u,v,h,x,y,z,tb,tc,hb,hc,bc,hx,hy,h1,h2,h3,h4,h5,all,aa,bb,dd,fa,fb,fc⟩ := hq
  obtain ⟨lab,placed⟩ := place u v h x y z tb tc hb hc bc hx hy h1 h2 h3 h4 h5 all aa bb dd
  obtain ⟨T,sz,hits⟩ := certificate_bound localSeven placed fa fb fc
  exact Int.le_trans (minHit T hits) sz

#print axioms clean
#print axioms eps_range
#print axioms split_parity
#print axioms load_bound
#print axioms closes
#print axioms cb_bound
#print axioms ground_bound
#print axioms reduction
#print axioms common
#print axioms fano
#print axioms free_counts
#print axioms certificate_bound
#print axioms point_lower
#print axioms total_lower
#print axioms lower_bound
#print axioms upper_from_placement
end CosetLoads

namespace CosetLoads
/-- Each position contributes its excess omissions to three lines.
The lower bound b for every triple XOR therefore costs at least 7*b. -/
theorem line_excess {x₁ x₂ x₃ x₄ x₅ x₆ x₇ b k n : Int}
    (total : x₁+x₂+x₃+x₄+x₅+x₆+x₇ = 4*n-7*k)
    (l1 : b ≤ x₁+x₂+x₃) (l2 : b ≤ x₁+x₄+x₅)
    (l3 : b ≤ x₁+x₆+x₇) (l4 : b ≤ x₂+x₄+x₆)
    (l5 : b ≤ x₂+x₅+x₇) (l6 : b ≤ x₃+x₄+x₇)
    (l7 : b ≤ x₃+x₅+x₆) : 7*b ≤ 3*(4*n-7*k) := by omega

theorem sharp_arithmetic {k : Int} (hk : 70 ≤ k) :
    let b := if k%2=0 then (2 : Int) else 1
    let n := if k%2=0 then k+target k else k+target k-1
    6*n ≤ 11*k ∧ 3*(4*n-7*k) < 7*b ∧ k < n ∧ n ≤ 2*k := by
  dsimp [target]
  split <;> omega
#print axioms line_excess
#print axioms sharp_arithmetic
end CosetLoads
