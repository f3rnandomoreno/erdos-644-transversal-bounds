import LockGates

/-!
Quantify the exceptional replies by an actual transversal.
One veto works simultaneously against all first-row failures on
a fixed frame. For a prescribed first row, after deletion one
veto works against all failing second rows on the available side.
Research directed by Fernando Moreno Ruiz.
-/
namespace Lock
open Finset Cobertura Seis Escape CrossTraces FocusBridge
open Contact (avoiding)
variable {α : Type*} [DecidableEq α] {H M N : Set (Finset α)}
variable {T k s t q : ℕ} {D F G S W : Finset α} {K : Frame α} {P : Relation α}

omit [DecidableEq α] in
theorem lastMono (sub : M ⊆ N) (last : Last M P t F G) :
    Last N P t F G := by
  intro X x
  obtain ⟨R,⟨o,p⟩,d⟩ := last X x
  exact ⟨R,⟨sub o,p⟩,d⟩

omit [DecidableEq α] in
theorem nextMono (sub : M ⊆ N) (next : Next M P s t F) :
    Next N P s t F := by
  intro X x
  obtain ⟨G,⟨g,l⟩,d⟩ := next X x
  exact ⟨G,⟨sub g,lastMono sub l⟩,d⟩

/-- S and K stay fixed. A single additional veto covers every first
row that could fail for even one adaptive deletion. -/
theorem firstExceptions (fx : Fixed H D S K k T q) (sub : N ⊆ avoiding H S) (s t : ℕ) :
    ∃ X : Finset α, X.card ≤ 31*s+465*t ∧
      ∀ F ∈ N, Disjoint F X → ∀ W : Finset α, 4*(F ∩ side K D ∩ W).card ≤ k →
        Next N (Heavy (side K D \ W) (k/15000)) s t F := by
  let M := {F | F ∈ N ∧ F ∉ Flexible N (side K D) (k/4) (k/15000) s t}
  have inc : M ⊆ N := fun _ h => h.1
  have stop : ¬ Resiste M (31*s+465*t+1) := by
    intro res
    obtain ⟨F,⟨f,n⟩,_⟩ := (fx.extras M (inc.trans sub) (r:=0) (s:=s) (t:=t) res
      (by omega)).1 ∅ (by simp)
    exact f.2 ⟨f.1,fun W w => nextMono inc (n W w)⟩
  obtain ⟨X,x,h⟩ := failed stop
  refine ⟨X,x,?_⟩
  intro F f sep W w
  have ready : F ∈ Flexible N (side K D) (k/4) (k/15000) s t := by
    by_contra no
    exact h F ⟨f,no⟩ sep
  exact ready.2 W (by omega)

/-- Here F is prescribed, and the frame may depend on the point.
The additional veto is selected after W but before G. -/
theorem secondExceptions (later : Later H D S k T q) (f : F ∈ avoiding H S)
    (sub : N ⊆ avoiding H S) (t : ℕ) (small : 8*(available H D S F k T q ∩ W).card ≤ k) :
    ∃ X : Finset α, X.card ≤ 12*t ∧
      ∀ G ∈ N, Disjoint G X → Last N (Heavy (available H D S F k T q \ W) (k/104)) t F G := by
  let Q := Heavy (available H D S F k T q \ W) (k/104)
  let M := {G | G ∈ N ∧ ¬ Last N Q t F G}
  have inc : M ⊆ N := fun _ h => h.1
  have stop : ¬ Resiste M (12*t+1) := by
    intro res
    obtain ⟨G,⟨g,l⟩,_⟩ := later F f M (inc.trans sub) (s:=0) (t:=t) res (by omega)
      W small ∅ (by simp)
    exact g.2 (lastMono inc l)
  obtain ⟨X,x,h⟩ := failed stop
  refine ⟨X,x,?_⟩
  intro G g sep
  by_contra no
  exact h G ⟨g,no⟩ sep

#print axioms firstExceptions
#print axioms secondExceptions
end Lock
