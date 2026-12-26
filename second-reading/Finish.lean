import Std

/-! Integer parts of Lemma 12 and the final query in Sections 8 and 9.
The combinatorial interpretation of the counts is given in the paper. -/
namespace Finish

def Cuts (k M K p₁ p₂ p₃ q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃ : Int) : Prop :=
  let s := h₁+h₂+h₃+a₁+a₂+a₃
  let Q := 2*M-k
  p₂+p₃+q₁ = k ∧ p₁+p₃+q₂ = k ∧ p₁+p₂+q₃ = k ∧
  K = p₁+p₂+p₃+q₁+q₂+q₃ ∧
  s ≤ 3*M-K ∧
  2*h₁+a₂+a₃ ≤ Q ∧ 2*h₂+a₁+a₃ ≤ Q ∧ 2*h₃+a₁+a₂ ≤ Q ∧
  s+(h₂+h₃+a₁)-h₁+q₁ ≤ 2*Q ∧
  s+(h₁+h₃+a₂)-h₂+q₂ ≤ 2*Q ∧
  s+(h₁+h₂+a₃)-h₃+q₃ ≤ 2*Q

/-- An explicit integral substitute for the three-colour Hall invocation.
The three outputs go from 1 to 2, 2 to 3 and 3 to 1 respectively.
Send each remaining unit to the other available colour. -/
theorem distribute {k M K p₁ p₂ p₃ q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃ : Int}
    (qc : 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ q₃)
    (c : Cuts k M K p₁ p₂ p₃ q₁ q₂ q₃ h₁ h₂ h₃ a₁ a₂ a₃) :
    let l := K-2*M
    let b₁ := p₁-2*h₁-a₂-a₃
    let b₂ := p₂-2*h₂-a₁-a₃
    let b₃ := p₃-2*h₃-a₁-a₂
    ∃ r₁ r₂ r₃ : Int, 0 ≤ r₁ ∧ r₁ ≤ q₁ ∧ 0 ≤ r₂ ∧ r₂ ≤ q₂ ∧
      0 ≤ r₃ ∧ r₃ ≤ q₃ ∧ l ≤ b₁+r₃+q₂-r₂ ∧
      l ≤ b₂+r₁+q₃-r₃ ∧ l ≤ b₃+r₂+q₁-r₁ := by
  intro l b₁ b₂ b₃
  let x := l-b₁-q₂
  let y := l-b₂-q₃
  let z := l-b₃-q₁
  refine ⟨max 0 (max y (y+x)), max 0 (max z (z+y)), max 0 (max x (x+z)), ?_⟩
  unfold Cuts at c
  simp only [x,y,z,b₁,b₂,b₃,l] at *
  repeat' apply And.intro
  all_goals omega

/-- Realizing a split of a private region. The output counts unmarked
and marked points initially sent to one of the two allowed colours. -/
theorem split_private {a q r : Int} (ha : 0 ≤ a ∧ a ≤ q) (hr : 0 ≤ r ∧ r ≤ q) :
    ∃ u v : Int, 0 ≤ u ∧ u ≤ q-a ∧ 0 ≤ v ∧ v ≤ a ∧
      u-v = r-a ∧ (q-a-u)-(a-v) = q-r-a := by
  exact ⟨max 0 (r-a),max 0 (a-r),by omega⟩

theorem marks {B u l : Int} (h : -1 ≤ l ∧ l ≤ B ∧ B ≤ u) (hu : 0 ≤ u) :
    let m := (B-l)/2
    0 ≤ m ∧ m ≤ u ∧ l ≤ B-2*m ∧ B-2*m ≤ l+1 := by
  dsimp
  omega

/-- After marking, z is the total number of marks. -/
theorem loads {K M z c₁ c₂ c₃ : Int}
    (h : c₁+c₂+c₃ = K-2*z)
    (a : K-2*M ≤ c₁ ∧ c₁ ≤ K-2*M+1)
    (b : K-2*M ≤ c₂ ∧ c₂ ≤ K-2*M+1)
    (c : K-2*M ≤ c₃ ∧ c₃ ≤ K-2*M+1) :
    z+c₁ ≤ M ∧ z+c₂ ≤ M ∧ z+c₃ ≤ M := by omega

/-- X,Y,w are the normalized offsets multiplied by 4k. All other
lengths in the conclusion are in units of 1/748 of a point. -/
theorem threshold {k x e X Y w b d : Int} (hk : 0 < k)
    (coords : 0 < w ∧ w < Y ∧ Y ≤ X ∧ 2*X+Y ≤ 64*k)
    (row : x = 268*k+X ∨ x = 268*k+Y)
    (small : 0 < e ∧ e < X+Y-28*k-2*w)
    (data : x+b+d = 988*k-e ∧ b ≤ 748*k-x ∧ d < 388*k)
    (priv : 0 ≤ 748*k-x-d ∧ 0 ≤ 748*k-b-d)
    {m u v t : Int} (params : 2*m = 240*k+x+e ∧ u = x+120*k-m ∧
      2*v = m+d-b ∧ 2*t = m-d+b) :
    0 < u ∧ u < x ∧ 0 < v ∧ v ≤ d ∧ 0 < t ∧ t ≤ b ∧
    240*k+2*e < m ∧ m < 272*k ∧
    m+(748*k-x-b) < 508*k ∧ m+(748*k-x-d) < 508*k ∧
    (748*k-x-b)+(748*k-x-d)+u+v+t = 628*k+e := by
  repeat' apply And.intro
  all_goals omega

/-- The three actual amounts left in BE, EW, BW are i,j,l points.
u,v,t are still in 748ths of a point. -/
theorem query {k K M qB qE u v t i j l : Int}
    (nom : 748*(qB+qE)+u+v+t = 748*K-628*k)
    (rnd : u ≤ 748*i ∧ 748*i < u+748 ∧
           v-748 < 748*j ∧ 748*j ≤ v ∧ t-748 < 748*l ∧ 748*l ≤ t)
    (budget : M = (157*k+186)/187+1) :
    K-qB-qE-i-j-l ≤ M := by omega

/-- The actual traces on BE, EW, BW are h,g,f. The hypothesis gap
is Corollary 10 applied to the single pair (H,W). -/
theorem finish {k K M x b d qW qB qE m u v t h g f aB aE : Int}
    (sizes : qW = k-b-d ∧ qB = k-x-b ∧ qE = k-x-d ∧ K = 3*k-x-b-d)
    (hk : 0 < k) (hm : 2*m = 240*k+748*x+(748*K-1256*k))
    (pars : u = 748*x+120*k-m ∧ 2*v = m+748*(d-b) ∧ 2*t = m-748*(d-b))
    (bounds : 240*k+2*(748*K-1256*k) < m ∧ m < 272*k ∧
      m+748*qB < 508*k ∧ m+748*qE < 508*k)
    (tr : 748*h < u+748 ∧ 748*g ≤ v ∧ 748*f ≤ t ∧ aB ≤ qB ∧ aE ≤ qE)
    (gap : 187*(g+f) ≤ 60*k ∨ 68*k < 187*(g+f))
    (budget : 157*k+187 ≤ 187*M) :
    Cuts k M K x d b qW qB qE h g f 0 aB aE := by
  unfold Cuts
  dsimp
  repeat' apply And.intro
  all_goals omega

theorem half_split {K M load : Int} (tooSmall : K < 2*M-1)
    (rounding : 2*load ≤ K+3) : load ≤ M := by omega

/-- One interface in point counts, except for X,Y,w (scaled by 4k).
Rounding is internal. Either selected row is allowed. For each trace
satisfying the gap and the actual query restrictions, all cuts follow. -/
theorem adaptive {k K x b d X Y w : Int}
    (hk : 0 < k) (coords : 0 < w ∧ w < Y ∧ Y ≤ X ∧ 2*X+Y ≤ 64*k)
    (row : 748*x = 268*k+X ∨ 748*x = 268*k+Y)
    (small : 0 < 748*K-1256*k ∧ 748*K-1256*k < X+Y-28*k-2*w)
    (data : K = 3*k-x-b-d ∧ b ≤ k-x ∧ 187*d < 97*k)
    (priv : 0 ≤ k-x-d ∧ 0 ≤ k-b-d) :
    let M := (157*k+186)/187+1
    let qW := k-b-d
    let qB := k-x-b
    let qE := k-x-d
    ∃ i j l : Int, 0 ≤ i ∧ i ≤ x ∧ 0 ≤ j ∧ j ≤ d ∧ 0 ≤ l ∧ l ≤ b ∧
      K-qB-qE-i-j-l ≤ M ∧
      ∀ h g f aB aE : Int, h ≤ i → g ≤ j → f ≤ l → aB ≤ qB → aE ≤ qE →
      (187*(g+f) ≤ 60*k ∨ 68*k < 187*(g+f)) →
      Cuts k M K x d b qW qB qE h g f 0 aB aE := by
  intro M qW qB qE
  let e := 748*K-1256*k
  let m := 120*k+374*x+374*K-628*k
  let u := 748*x+120*k-m
  let v := 60*k+187*x+187*K-314*k+374*(d-b)
  let t := 60*k+187*x+187*K-314*k-374*(d-b)
  have ps : 2*m = 240*k+748*x+e ∧ u = 748*x+120*k-m ∧
      2*v = m+748*d-748*b ∧ 2*t = m-748*d+748*b := by
    dsimp [m,u,v,t,e]
    omega
  have th := threshold (b := 748*b) (d := 748*d) hk coords row small
    (by omega) (by omega) ps
  let i := (u+747)/748
  let j := v/748
  let l := t/748
  have rnd : u ≤ 748*i ∧ 748*i < u+748 ∧ v-748 < 748*j ∧
      748*j ≤ v ∧ t-748 < 748*l ∧ 748*l ≤ t := by
    dsimp [i,j,l]
    omega
  refine ⟨i,j,l,by omega,by omega,by omega,by omega,by omega,by omega,
    query (by omega) rnd rfl, ?_⟩
  intro h g f aB aE hh hg hf ha hb gap
  apply finish (m := m) (u := u) (v := v) (t := t) (by omega) hk ps.1
    (by omega) (by omega) (by omega) gap
  dsimp [M]
  omega

/-- The newer integer estimate implies the older numerical bound.
This does not certify the older proof. -/
theorem earlier_bound {k tau : Int} (hk : 0 < k)
    (refined : tau ≤ (157*k+186)/187+1) : tau ≤ (21*k+24)/25+1 := by
  omega

#print axioms earlier_bound
#print axioms adaptive
#print axioms distribute
#print axioms split_private
#print axioms marks
#print axioms loads
#print axioms threshold
#print axioms query
#print axioms finish
#print axioms half_split
end Finish
