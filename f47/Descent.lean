import Std
/- Abstract soundness of the reply certificate. The finite transition table
   and its interpretation as extensions of embedded nodes are external. -/
namespace Replies
theorem sound {V : Type} (H : (V → Prop) → Prop)
    (present : Nat → Prop)
    (root : ∀ F, H F → ∃ i, present i)
    (step : ∀ i, present i → ∃ a b c : V, ∀ F, H F →
      ¬ F a → ¬ F b → ¬ F c → ∃ j, j < i ∧ present j) :
    (¬ ∃ F, H F) ∨ ∃ a b c : V, ∀ F, H F → F a ∨ F b ∨ F c := by
  classical
  by_cases hem : ∃ F, H F
  · right
    obtain ⟨F, hF⟩ := hem
    obtain ⟨i, hi⟩ := root F hF
    induction i using Nat.strongRecOn with
    | ind i ih =>
      obtain ⟨a,b,c,hs⟩ := step i hi
      by_cases cover : ∀ G, H G → G a ∨ G b ∨ G c
      · exact ⟨a,b,c,cover⟩
      · have bad : ∃ G, H G ∧ ¬ (G a ∨ G b ∨ G c) := by
          apply Classical.byContradiction
          intro hb
          exact cover fun G hG => Classical.byContradiction fun h => hb ⟨G,hG,h⟩
        obtain ⟨G,hG,hn⟩ := bad
        obtain ⟨j,hj,hp⟩ := hs G hG (fun h => hn (.inl h))
          (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr h)))
        exact ih j hj hp
  · exact .inl hem
#print axioms sound
end Replies
