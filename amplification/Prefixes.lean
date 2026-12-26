import Std

/-!
# Rounding clone counts in ordered chains

Run with Lean 4.36.0 from the directory containing this file:
`lean +leanprover/lean4:v4.36.0 Prefixes.lean`

The types are listed once in `I`. The table `N j i` counts clones of type
`i` in the first `j` groups of size `L` in one chain. The same word realizes
all the rounded demands, with unused positions at the end left unlabelled.

For projection, chain positions start at zero. The first clone of position
`x` is at `L * x`. The hypotheses supply the cloned prefix transversal and
the lower bound for residual transversals. Neither shifting to prefixes nor
the selection of maximal signatures is assumed to follow from arithmetic.
-/

namespace ChainPrefixes

/-- Ceiling of n/L for L positive. -/
def up (L n : Nat) : Nat := (n + (L - 1)) / L

theorem up_mono {L a b : Nat} (h : a ≤ b) : up L a ≤ up L b :=
  Nat.div_le_div_right (Nat.add_le_add_right h _)

theorem up_bounds {L : Nat} (hL : 0 < L) (n : Nat) :
    n ≤ L * up L n ∧ L * up L n ≤ n + (L - 1) := by
  unfold up
  have := Nat.mod_add_div (n + (L - 1)) L
  have := Nat.mod_lt (n + (L - 1)) hL
  omega

theorem up_le_iff {L n b : Nat} (hL : 0 < L) : up L n ≤ b ↔ n ≤ L * b := by
  have h := up_bounds hL n
  constructor
  · intro hb
    exact Nat.le_trans h.1 (Nat.mul_le_mul_left L hb)
  · intro hn
    apply Nat.le_of_not_gt
    intro hlt
    have := Nat.mul_le_mul_left L (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at this
    omega

variable {ι : Type}

/-- Total excess in clone units, allowing arbitrary counts and empty chains. -/
theorem rounding_loss {L : Nat} (hL : 0 < L) (I : List ι) (n : ι → Nat) :
    L * (I.map (fun i => up L (n i))).sum ≤
      (I.map n).sum + (L - 1) * I.length := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add,
      Nat.mul_one]
    have := (up_bounds hL (n i)).2
    omega

/-- The strict saving of one position comes from a total divisible by L. -/
theorem ceiling_sum {L j : Nat} (hL : 0 < L) {I : List ι}
    (hm : 0 < I.length) {n : ι → Nat} (ht : (I.map n).sum = j * L) :
    (I.map (fun i => up L (n i))).sum ≤ j + (I.length - 1) := by
  have hl := rounding_loss hL I n
  rw [ht, Nat.mul_comm j L] at hl
  have hs := Nat.add_mul (L - 1) 1 I.length
  rw [Nat.sub_add_cancel hL, Nat.one_mul] at hs
  have hlt : L * (I.map (fun i => up L (n i))).sum < L * (j + I.length) := by
    rw [Nat.mul_add]
    omega
  have := Nat.lt_of_mul_lt_mul_left hlt
  omega

/-- Simultaneous monotonicity and capacity, up to the last group d. -/
theorem prefix_rounding {L d : Nat} (hL : 0 < L) {I : List ι}
    (hm : 0 < I.length) {N : Nat → ι → Nat}
    (total : ∀ j, j ≤ d → (I.map (N j)).sum = j * L)
    (mono : ∀ j, j < d → ∀ i ∈ I, N j i ≤ N (j + 1) i) :
    (∀ j, j ≤ d → (I.map (fun i => up L (N j i))).sum ≤ j + (I.length - 1)) ∧
    (∀ j, j < d → ∀ i ∈ I, up L (N j i) ≤ up L (N (j + 1) i)) :=
  ⟨fun j hj => ceiling_sum hL hm (total j hj),
   fun j hj i hi => up_mono (mono j hj i hi)⟩

/-- Counts needed in one increment of a word. -/
def block (I : List ι) (f : ι → Nat) : List ι :=
  I.flatMap (fun i => List.replicate (f i) i)

theorem block_length (I : List ι) (f : ι → Nat) :
    (block I f).length = (I.map f).sum := by
  induction I with
  | nil => rfl
  | cons i I ih => simp [block] at ih ⊢

theorem block_subset (I : List ι) (f : ι → Nat) : block I f ⊆ I := by
  intro i hmem
  obtain ⟨a, ha, he⟩ := List.mem_flatMap.mp hmem
  have := (List.mem_replicate.mp he).2
  exact this ▸ ha

theorem block_count [DecidableEq ι] {I : List ι} (hd : I.Nodup)
    (f : ι → Nat) {i : ι} (hi : i ∈ I) : (block I f).count i = f i := by
  induction I with
  | nil => contradiction
  | cons x I ih =>
    obtain ⟨hx, hd'⟩ := List.nodup_cons.mp hd
    change (List.replicate (f x) x ++ block I f).count i = f i
    rw [List.count_append, List.count_replicate]
    by_cases h : x = i
    · subst x
      have ha : i ∉ block I f := fun hmem => hx (block_subset I f hmem)
      simp [List.count_eq_zero_of_not_mem ha]
    · have hmem : i ∈ I := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      simp [h, ih hd' hmem]

theorem sum_increment {I : List ι} {f g : ι → Nat} (h : ∀ i ∈ I, f i ≤ g i) :
    (I.map f).sum + (I.map (fun i => g i - f i)).sum = (I.map g).sum := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have := h i (by simp)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The different prefix requests have a common realization. Each stage adds
only the new occurrences and leaves earlier positions unchanged. -/
theorem realize [DecidableEq ι] {I : List ι} (hd : I.Nodup)
    (b : Nat → ι → Nat) (d : Nat)
    (mono : ∀ j, j < d → ∀ i ∈ I, b j i ≤ b (j + 1) i) :
    ∃ word : List ι, word ⊆ I ∧ word.length = (I.map (b d)).sum ∧
      (∀ i ∈ I, word.count i = b d i) ∧
      ∀ j, j ≤ d → ∃ p : List ι, p <+: word ∧ p.length = (I.map (b j)).sum ∧
        ∀ i ∈ I, p.count i = b j i := by
  induction d with
  | zero =>
    refine ⟨block I (b 0), block_subset _ _, block_length _ _, fun _ hi => block_count hd _ hi, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    exact ⟨_, ⟨[], List.append_nil _⟩, block_length _ _, fun _ hi => block_count hd _ hi⟩
  | succ d ih =>
    obtain ⟨w, hsub, hw, hc, hp⟩ := ih (fun j hj => mono j (by omega))
    let diff := fun i => b (d + 1) i - b d i
    let u := w ++ block I diff
    have hu : u.length = (I.map (b (d + 1))).sum := by
      unfold u
      rw [List.length_append, hw, block_length]
      exact sum_increment (mono d (by omega))
    have hcount : ∀ i ∈ I, u.count i = b (d + 1) i := by
      intro i hi
      unfold u
      rw [List.count_append, hc i hi, block_count hd _ hi]
      exact Nat.add_sub_of_le (mono d (by omega) i hi)
    have hus : u ⊆ I := by
      intro i hi
      exact (List.mem_append.mp hi).elim (fun h => hsub h) (fun h => block_subset I diff h)
    refine ⟨u, hus, hu, hcount, ?_⟩
    intro j hj
    by_cases h : j = d + 1
    · subst j
      exact ⟨u, ⟨[], List.append_nil _⟩, hu, hcount⟩
    · obtain ⟨p, hpw, hlen, hi⟩ := hp j (by omega)
      exact ⟨p, hpw.trans ⟨block I diff, rfl⟩, hlen, hi⟩

/-- After reserving C positions, one chain of length d+C accommodates
all signature demands, even if some signatures never occur on this chain. -/
theorem label_chain [DecidableEq ι] {L d C : Nat} (hL : 0 < L)
    {I : List ι} (hd : I.Nodup) (hm : 0 < I.length) (hC : I.length - 1 ≤ C)
    {N : Nat → ι → Nat} (total : ∀ j, j ≤ d → (I.map (N j)).sum = j * L)
    (mono : ∀ j, j < d → ∀ i ∈ I, N j i ≤ N (j + 1) i) :
    ∃ word : List ι, word ⊆ I ∧ word.length ≤ d + C ∧
      ∀ j, j ≤ d → ∀ i ∈ I, up L (N j i) ≤ (word.take (j + C)).count i := by
  obtain ⟨bound, inc⟩ := prefix_rounding hL hm total mono
  let b := fun j i => up L (N j i)
  obtain ⟨word, hsub, hlen, _, hp⟩ := realize hd b d inc
  have cap (j : Nat) (hj : j ≤ d) : (I.map (b j)).sum ≤ j + C :=
    Nat.le_trans (bound j hj) (Nat.add_le_add_left hC _)
  refine ⟨word, hsub, hlen ▸ cap d (by omega), ?_⟩
  intro j hj i hi
  obtain ⟨p, hpw, hsize, hc⟩ := hp j hj
  have hpt : p <+: word.take (j + C) :=
    List.prefix_take_iff.mpr ⟨hpw, hsize ▸ cap j hj⟩
  exact Nat.le_trans (Nat.le_of_eq (hc i hi).symm) (hpt.count_le i)

/-- An edge meets the chosen prefixes of lengths t. The vertices of a chain
are indexed starting at zero. -/
def hits (t : ι → Nat) (edge : ι → Nat → Prop) : Prop :=
  ∃ i x, edge i x ∧ x < t i

/-- Literal cloning replaces position x by [L*x, L*(x+1)). -/
def clones (L : Nat) (edge : ι → Nat → Prop) (i : ι) (y : Nat) : Prop :=
  ∃ x, edge i x ∧ L * x ≤ y ∧ y < L * (x + 1)

theorem project_hit {L : Nat} (hL : 0 < L) {t : ι → Nat}
    {edge : ι → Nat → Prop} (ht : hits t (clones L edge)) :
    hits (fun i => up L (t i)) edge := by
  obtain ⟨i, y, ⟨x, he, hlo, _⟩, hy⟩ := ht
  refine ⟨i, x, he, Nat.lt_of_not_ge ?_⟩
  intro h
  have := (up_le_iff hL).mp h
  omega

/-- Applying the residual lower bound to the projected prefixes gives
L * residual ≤ total clone cost + (L - 1) * number of chains. -/
theorem project_transversal {α : Type} {L residual : Nat} (hL : 0 < L)
    (I : List ι) (E : α → ι → Nat → Prop) (t : ι → Nat)
    (base : ∀ s : ι → Nat, (∀ a, hits s (E a)) → residual ≤ (I.map s).sum)
    (cover : ∀ a, hits t (clones L (E a))) :
    L * residual ≤ (I.map t).sum + (L - 1) * I.length := by
  have lower := base (fun i => up L (t i)) (fun a => project_hit hL (cover a))
  exact Nat.le_trans (Nat.mul_le_mul_left L lower) (rounding_loss hL I t)

/-- If the clone incidences of a row in a prefix are at least L times its
seed demand, the same prefix with C extra positions meets that demand.
For the application, R lists the types containing the row once each
and p is the corresponding prefix of the word from label_chain. -/
theorem row_demand [DecidableEq ι] {L required : Nat} (hL : 0 < L)
    (R : List ι) (n : ι → Nat) (p : List ι)
    (cap : ∀ i ∈ R, up L (n i) ≤ p.count i)
    (seed : L * required ≤ (R.map n).sum) :
    required ≤ (R.map (fun i => p.count i)).sum := by
  apply Nat.le_of_mul_le_mul_left _ hL
  apply Nat.le_trans seed
  clear seed
  induction R with
  | nil => simp
  | cons i R ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    exact Nat.add_le_add ((up_le_iff hL).mp (cap i (by simp)))
      (ih (fun a ha => cap a (List.mem_cons_of_mem _ ha)))

end ChainPrefixes

#print axioms ChainPrefixes.up_mono
#print axioms ChainPrefixes.up_bounds
#print axioms ChainPrefixes.up_le_iff
#print axioms ChainPrefixes.rounding_loss
#print axioms ChainPrefixes.ceiling_sum
#print axioms ChainPrefixes.prefix_rounding
#print axioms ChainPrefixes.block_length
#print axioms ChainPrefixes.block_subset
#print axioms ChainPrefixes.block_count
#print axioms ChainPrefixes.sum_increment
#print axioms ChainPrefixes.realize
#print axioms ChainPrefixes.label_chain
#print axioms ChainPrefixes.project_hit
#print axioms ChainPrefixes.project_transversal
#print axioms ChainPrefixes.row_demand
