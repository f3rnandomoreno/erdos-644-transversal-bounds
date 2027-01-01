import MassUnion

/-!
Select the veto once. Every residual admissible list and every family
of six original admissible lists obey the same inequality. The six
indices may label equal lists.
Research directed by Fernando Moreno Ruiz.
-/
namespace ManyContacts
open Finset Cobertura Seis Amplitud TripleCharge Positive ContactPrice ContactWeights CoverWeights Presion
variable {α β : Type*} [DecidableEq α] {H : Set (Finset α)}
variable {A B C D E F I J P Q U V Z L X Y : Finset α} {k T a b t d m e z r c : ℕ} {R S : Lista α}
variable {ω : α → ℚ} {μ δ : ℚ} {ι : Finset β} {L' D' : β → Finset α}

theorem six (h : Cover H V ω δ) (nn : 0 ≤ δ) (top : Top k V Z ω μ)
    (good : Charged V Z U ω δ) (count : 2*Z.card+k+k%2 = 2*T)
    (R' : β → Lista α) (n : ι.card=6) (ok : ∀ i ∈ ι, Corta H (R' i)) :
    12*(T : ℚ) ≤ 9*k+6*(k%2 : ℕ)+
      2*((common ι (fun i => triples (R' i)) U).card : ℚ)+
      2*(∑ i ∈ ι, toll U (R' i))+48*k*δ := by
  have ct : 2*(Z.card : ℚ)+k+(k%2 : ℕ)=2*T := by exact_mod_cast count
  have b := unrestricted h nn top good ok (by omega)
  rw [n] at b
  push_cast at b
  linarith only [ct,b]

theorem uniform (h : Cover H V ω δ) (nn : 0 ≤ δ)
    (hr : Resiste H (T+1)) (un : ∀ F ∈ H, F.card=k)
    (pk : 0 < k) (tk : T ≤ k) (rank : k ≤ 2*T) :
    ∃ Z : Finset α, Z.card = T-(k+1)/2 ∧
      Resiste (remaining H Z) ((k+1)/2 + 1) ∧
      (∃ S, Minima (remaining H Z) S) ∧
      ∃ μ : ℚ, Top k V Z ω μ ∧
      ∀ S, Corta (remaining H Z) S →
      Charged V Z (positive ω (quad S)) ω δ ∧
      ∀ (ι : Finset β) (R' : β → Lista α), ι.card=6 → (∀ i ∈ ι, Corta H (R' i)) →
        12*(T : ℚ) ≤ 9*k+6*(k%2 : ℕ)+
          2*((common ι (fun i => triples (R' i)) (positive ω (quad S))).card : ℚ)+
          2*(∑ i ∈ ι, toll (positive ω (quad S)) (R' i))+48*k*δ := by
  let z := T-(k+1)/2
  obtain ⟨Z,cz,μ,top⟩ := select h hr un pk (by unfold z;omega : z ≤ T) tk
  have res := leftOver (Z:=Z) hr (by unfold z at cz;omega)
  have cut : T-Z.card=(k+1)/2 := by unfold z at cz; omega
  rw [cut] at res
  have ct : 2*Z.card+k+k%2=2*T := by unfold z at cz;omega
  refine ⟨Z,cz,res,Seis.existe res (fun F f => un F f.1) (by omega),μ,top,?_⟩
  intro S s
  have good := chargedQuad h top.sub s
  exact ⟨good,fun _ R' n ok => six h nn top good ct R' n ok⟩

#print axioms six
#print axioms uniform
end ManyContacts
