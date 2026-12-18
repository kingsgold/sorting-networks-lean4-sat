import SortNet.Structural

/-!
# Dependency cones, suffix hitting-set obstructions, window replacement, and subsumption

Pure Lean 4 Core formalization (zero Mathlib) of the Round 3 structural and
reachability theory for comparator networks:

1. **Dependency-cone doubling & `D(n) ≥ ⌈log₂ n⌉`**: wire fan-in sets through
   arbitrary networks and parallel layers (`depCone`, `IsLayeredNet`), exact
   `2 ^ steps` doubling bound, `n ≤ 2 ^ depth n net` via single-1 probe vectors,
   and `ceilLog2` / explicit lower-bound corollaries.
2. **Exact `r`-layer suffix hitting-set obstruction**: any `r`-layer suffix `S`
   sorting a Boolean output set `O` yields, for each wire `w < n`, a duplicate-free
   list `M_w` of at most `2 ^ r` wires in `{0, …, n - 1}` hitting `{u | b u = true}`
   whenever `hammingWeight n b ≥ n - w` and dually hitting `{u | b u = false}`
   whenever `hammingWeight n b < n - w` (plus contrapositive obstruction and
   `Fin n` wrappers).
3. **Window-replacement soundness**: `OutputSet`, `depth_append_le`, and exact
   soundness of replacing the middle window `M` of `A ++ M ++ D` by `M'` via
   `OutputSet n A` verification, `D`-equivalence, or pointwise output equality,
   with size and depth upper-bound corollaries.
4. **Bundala–Závodný / Ehlers–Müller permutation subsumption soundness**:
   whenever `P₁` is permutation-subsumed by `P₂` via a bijection `π` on
   `{0, …, n - 1}`, any sorting suffix `S` of `P₂` lifts via `mapNet π` and
   Knuth's `standardize` to a strictly standard suffix `permSuffix π S` of `P₁`
   preserving suffix size, suffix depth, per-wire step bounds, and total sorting.
5. **Pure-kernel exact upper bounds** via `checkBitSliced` + `decide`:
   `S(11) ≤ 35`, `D(11) ≤ 8`, `S(12) ≤ 39`, `D(12) ≤ 8`, `S(13) ≤ 45`, `D(13) ≤ 9`.
6. **Conditional depth & trace-deletion lifting**: monotonicity of
   `DepthUpperBound` and `SizeUpperBound`, sharp trace-deletion `size_upper_of_prune`
   corollaries, and conditional `DepthLowerBound` / `SizeLowerBound` lifting for
   `n ≥ 18`.
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 0. Shared basic predicates and helpers -/

/-- A wire-value vector `v` is sorted in non-decreasing order on wires `0, …, n - 1`. -/
def IsSortedOn (n : Nat) (v : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → j < n → v i ≤ v j

/-- Hamming weight (number of `true` wires among `0, …, n - 1`) of a Boolean vector. -/
def hammingWeight (n : Nat) (b : Nat → Bool) : Nat :=
  sumRange n (boolToNatVec b)

/-- `S` sorts every `{0, 1}` vector in `O` on wires `0, …, n - 1`. -/
def SortsOn (n : Nat) (O : (Nat → Bool) → Prop) (S : List (Nat × Nat)) : Prop :=
  ∀ b : Nat → Bool, O b → IsSortedOn n (run S (boolToNatVec b))

/-- The set of `{0, 1}` Boolean wire vectors reachable on `0, …, n - 1` after `P`. -/
def OutputSet (n : Nat) (P : List (Nat × Nat)) (y : Nat → Bool) : Prop :=
  ∃ x : Nat → Bool, ∀ k < n, run P (boolToNatVec x) k = boolToNatVec y k

private theorem boolToNatVec_le_one (b : Nat → Bool) (k : Nat) :
    boolToNatVec b k ≤ 1 := by
  simp only [boolToNatVec]
  split <;> omega

private theorem boolToNatVec_decide_eq {v : Nat → Nat} (hv : ∀ k, v k ≤ 1) (k : Nat) :
    boolToNatVec (fun j => decide (v j = 1)) k = v k := by
  have hk := hv k
  simp only [boolToNatVec, decide_eq_true_eq]
  split <;> omega

theorem hammingWeight_le (n : Nat) (b : Nat → Bool) : hammingWeight n b ≤ n := by
  have h := sumRange_le_sumRange (n := n) (f := boolToNatVec b) (g := fun _ => 1)
    (fun k _ => boolToNatVec_le_one b k)
  rw [sumRange_const, Nat.mul_one] at h
  exact h

theorem run_sumRange {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (v : Nat → Nat) : sumRange n (run net v) = sumRange n v := by
  rw [← drun_orientNet]
  exact drun_sumRange (orientNet_isNetwork hn) v

theorem run_const (net : List (Nat × Nat)) (c : Nat) :
    run net (fun _ => c) = fun _ => c := by
  induction net with
  | nil => rfl
  | cons comp cs ih =>
    simp only [run_cons]
    have hstep : applyComparator (fun _ => c) comp = fun _ => c := by
      funext k
      simp only [applyComparator, Nat.min_self, Nat.max_self]
      split
      · rfl
      · split <;> rfl
    rw [hstep]
    exact ih

theorem sorted_bool_at {n w : Nat} {v : Nat → Nat} (hw : w < n)
    (hb : ∀ k < n, v k ≤ 1) (hs : IsSortedOn n v) :
    v w = if n - sumRange n v ≤ w then 1 else 0 := by
  have hsum_le : sumRange n v ≤ n := by
    have h := sumRange_le_sumRange hb
    rwa [sumRange_const, Nat.mul_one] at h
  have ht : n - sumRange n v ≤ n := by omega
  have huniq := sorted_bool_unique ht hb hs (by omega)
  exact huniq w hw

private theorem drun_append (g₁ g₂ : List (Nat × Nat)) (v : Nat → Nat) :
    drun (g₁ ++ g₂) v = drun g₂ (drun g₁ v) := by
  simp [drun, List.foldl_append]

private theorem isSortedOn_congr {n : Nat} {u v : Nat → Nat}
    (huv : ∀ k < n, u k = v k) : IsSortedOn n u ↔ IsSortedOn n v := by
  constructor
  · intro hu i j hij hj
    rw [← huv i (by omega), ← huv j hj]
    exact hu i j hij hj
  · intro hv i j hij hj
    rw [huv i (by omega), huv j hj]
    exact hv i j hij hj

private theorem stepsFrom_mono_on {n : Nat} {t₁ t₂ : Nat → Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (h : ∀ k < n, t₁ k ≤ t₂ k) :
    ∀ k < n, stepsFrom t₁ net k ≤ stepsFrom t₂ net k := by
  induction net generalizing t₁ t₂ with
  | nil => exact h
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    apply ih hcs
    intro k hk
    simp only [stepOne]
    have ht1 := h c.1 h1
    have ht2 := h c.2 h2
    have htk := h k hk
    split <;> omega

private theorem stepsFrom_add_const (t : Nat → Nat) (d : Nat) (net : List (Nat × Nat)) :
    ∀ k, stepsFrom (fun x => t x + d) net k = stepsFrom t net k + d := by
  induction net generalizing t with
  | nil => intro _; rfl
  | cons c cs ih =>
    intro k
    simp only [stepsFrom_cons]
    have hstep : stepOne (fun x => t x + d) c = fun x => stepOne t c x + d := by
      funext x
      simp only [stepOne]
      split <;> omega
    rw [hstep]
    exact ih (stepOne t c) k

private theorem orientNet_standard {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsStandard (orientNet net) := by
  intro c hc
  simp only [orientNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨_, _, hne⟩ := hn d hd
  dsimp only; omega

private theorem orientNet_le (net : List (Nat × Nat)) :
    ∀ c ∈ orientNet net, c.1 ≤ c.2 := by
  intro c hc
  simp only [orientNet, List.mem_map] at hc
  let ⟨d, _, hcd⟩ := hc
  subst hcd
  dsimp only; omega

/-! ### Duplicate-free list helpers (pure Lean 4 Core) -/

private def listDedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then listDedup xs else x :: listDedup xs

private theorem listDedup_mem (xs : List Nat) (u : Nat) :
    u ∈ listDedup xs ↔ u ∈ xs := by
  induction xs with
  | nil => simp [listDedup]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp only [listDedup, hx, ite_true, List.mem_cons, ih]
      exact ⟨Or.inr, fun h => h.elim (fun heq => heq ▸ hx) id⟩
    · simp only [listDedup, hx, ite_false, List.mem_cons, ih]

private theorem listDedup_length_le (xs : List Nat) :
    (listDedup xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [listDedup]
  | cons x xs ih =>
    simp only [listDedup]
    split <;> simp only [List.length_cons] <;> omega

private theorem listDedup_nodup (xs : List Nat) : (listDedup xs).Nodup := by
  induction xs with
  | nil => simp [listDedup]
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · simp [listDedup, hx, ih]
    · simp [listDedup, hx, listDedup_mem, ih]

private theorem filter_ne_length_lt {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    (xs.filter (fun y => decide (y ≠ x))).length < xs.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    by_cases hxy : y = x
    · subst hxy
      have hff : decide (y ≠ y) = false := by simp
      rw [List.filter_cons, hff]
      simp only [Bool.false_eq_true, ite_false, List.length_cons]
      have hle := List.length_filter_le (fun z => decide (z ≠ y)) ys
      omega
    · have htt : decide (y ≠ x) = true := decide_eq_true hxy
      rw [List.filter_cons, htt]
      simp only [ite_true, List.length_cons]
      have hx' : x ∈ ys := hx.elim (fun h => absurd h.symm hxy) id
      have hlt := ih hx'
      omega

private theorem le_length_of_forall_lt_mem :
    ∀ (n : Nat) (xs : List Nat), (∀ i < n, i ∈ xs) → n ≤ xs.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, xs, h => by
    have hk : k ∈ xs := h k (Nat.lt_succ_self k)
    have hsub : ∀ i < k, i ∈ xs.filter (fun y => decide (y ≠ k)) := by
      intro i hi
      simp only [List.mem_filter, ne_eq, decide_eq_true_eq]
      exact ⟨h i (by omega), by omega⟩
    have ih := le_length_of_forall_lt_mem k _ hsub
    have hlt := filter_ne_length_lt hk
    omega

/-! ### 1. Dependency-cone doubling & `D(n) ≥ ⌈log₂ n⌉` -/

/-- Forward update of raw wire dependency lists across one comparator `c`. -/
def depStep (C : Nat → List Nat) (c : Nat × Nat) : Nat → List Nat :=
  fun k => if k = c.1 ∨ k = c.2 then C c.1 ++ C c.2 else C k

/-- Forward propagation of raw wire dependency lists starting from `C`. -/
def depConesFrom (C : Nat → List Nat) (net : List (Nat × Nat)) : Nat → List Nat :=
  net.foldl depStep C

/-- Duplicate-free input-wire dependency (fan-in) cone of output wire `w` in `net`. -/
def depCone (net : List (Nat × Nat)) (w : Nat) : List Nat :=
  listDedup (depConesFrom (fun u => [u]) net w)

/-- A sequence of parallel layers on `n` wires: each layer is a valid, pairwise-disjoint
list of comparators. -/
def IsLayeredNet (n : Nat) (layers : List (List (Nat × Nat))) : Prop :=
  ∀ L ∈ layers, IsNetwork n L ∧ PairwiseDisjoint L

/-- Dependency cone of output wire `w` through a layered comparator network. -/
def depConeLayers (layers : List (List (Nat × Nat))) (w : Nat) : List Nat :=
  depCone layers.flatten w

/-- Ceiling base-2 logarithm: `⌈log₂ n⌉` (with `ceilLog2 0 = ceilLog2 1 = 0`). -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

private theorem depConesFrom_length_le_pow {C : Nat → List Nat} {t : Nat → Nat}
    (h : ∀ k, (C k).length ≤ 2 ^ t k) (net : List (Nat × Nat)) :
    ∀ k, (depConesFrom C net k).length ≤ 2 ^ stepsFrom t net k := by
  induction net generalizing C t with
  | nil => exact h
  | cons c cs ih =>
    apply ih
    intro k
    simp only [depStep, stepOne]
    split
    · rw [List.length_append, Nat.pow_succ]
      have h1 := h c.1
      have h2 := h c.2
      have hp1 : 2 ^ t c.1 ≤ 2 ^ max (t c.1) (t c.2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hp2 : 2 ^ t c.2 ≤ 2 ^ max (t c.1) (t c.2) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      omega
    · exact h k

private theorem depConesFrom_lt {n : Nat} {C : Nat → List Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hC : ∀ k < n, ∀ u ∈ C k, u < n) :
    ∀ k < n, ∀ u ∈ depConesFrom C net k, u < n := by
  induction net generalizing C with
  | nil => exact hC
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    apply ih hcs
    intro k hk u hu
    simp only [depStep] at hu
    split at hu
    · rcases List.mem_append.mp hu with hu1 | hu2
      · exact hC c.1 h1 u hu1
      · exact hC c.2 h2 u hu2
    · exact hC k hk u hu

private theorem depConesFrom_self_mem {C : Nat → List Nat} (hC : ∀ k, k ∈ C k)
    (net : List (Nat × Nat)) : ∀ k, k ∈ depConesFrom C net k := by
  induction net generalizing C with
  | nil => exact hC
  | cons c cs ih =>
    apply ih
    intro k
    simp only [depStep]
    split
    · next hc =>
      rcases hc with heq | heq
      · rw [heq]; exact List.mem_append_left _ (hC c.1)
      · rw [heq]; exact List.mem_append_right _ (hC c.2)
    · exact hC k

private theorem depConesFrom_congr {u v : Nat → Nat} {C : Nat → List Nat}
    {u' v' : Nat → Nat} (h : ∀ k, (∀ x ∈ C k, u x = v x) → u' k = v' k)
    (net : List (Nat × Nat)) :
    ∀ k, (∀ x ∈ depConesFrom C net k, u x = v x) → run net u' k = run net v' k := by
  induction net generalizing C u' v' with
  | nil => exact h
  | cons c cs ih =>
    apply ih
    intro k hagree
    simp only [depStep] at hagree
    by_cases hk : k = c.1 ∨ k = c.2
    · simp only [hk, ite_true, List.mem_append] at hagree
      have ha : u' c.1 = v' c.1 := h c.1 (fun x hx => hagree x (Or.inl hx))
      have hb : u' c.2 = v' c.2 := h c.2 (fun x hx => hagree x (Or.inr hx))
      have hmin : u' (min c.1 c.2) = v' (min c.1 c.2) := by
        by_cases hle : c.1 ≤ c.2
        · rwa [Nat.min_eq_left hle]
        · rwa [Nat.min_eq_right (by omega)]
      have hmax : u' (max c.1 c.2) = v' (max c.1 c.2) := by
        by_cases hle : c.1 ≤ c.2
        · rwa [Nat.max_eq_right hle]
        · rwa [Nat.max_eq_left (by omega)]
      have hself : u' k = v' k := hk.elim (fun heq => heq ▸ ha) (fun heq => heq ▸ hb)
      simp only [applyComparator, hmin, hmax, hself]
    · simp only [hk, ite_false] at hagree
      have h1 : k ≠ c.1 := fun heq => hk (Or.inl heq)
      have h2 : k ≠ c.2 := fun heq => hk (Or.inr heq)
      rw [applyComparator_other u' c h1 h2, applyComparator_other v' c h1 h2]
      exact h k hagree

theorem depCone_nodup (net : List (Nat × Nat)) (w : Nat) : (depCone net w).Nodup :=
  listDedup_nodup _

theorem self_mem_depCone (net : List (Nat × Nat)) (w : Nat) : w ∈ depCone net w := by
  rw [depCone, listDedup_mem]
  exact depConesFrom_self_mem (fun k => by simp) net w

theorem depCone_lt {n w : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (hw : w < n) : ∀ u ∈ depCone net w, u < n := by
  intro u hu
  rw [depCone, listDedup_mem] at hu
  exact depConesFrom_lt hn (fun k hk x hx => by simp at hx; omega) w hw u hu

/-- Doubling bound: the dependency cone of wire `w` has at most `2 ^ steps net w` wires. -/
theorem depCone_length_le_two_pow_steps (net : List (Nat × Nat)) (w : Nat) :
    (depCone net w).length ≤ 2 ^ steps net w := by
  have h1 := listDedup_length_le (depConesFrom (fun u => [u]) net w)
  have h2 := depConesFrom_length_le_pow (C := fun u => [u]) (t := fun _ => 0)
    (fun _ => by simp) net w
  exact Nat.le_trans h1 h2

/-- Depth doubling bound: every wire's dependency cone has at most `2 ^ depth n net` wires. -/
theorem depCone_length_le_two_pow_depth {n w : Nat} (net : List (Nat × Nat)) (hw : w < n) :
    (depCone net w).length ≤ 2 ^ depth n net :=
  Nat.le_trans (depCone_length_le_two_pow_steps net w)
    (Nat.pow_le_pow_right (by omega) (steps_le_depth net hw))

/-- Output wire `w` depends solely on the input values in `depCone net w`. -/
theorem run_eq_of_eq_on_depCone (net : List (Nat × Nat)) {u v : Nat → Nat} {w : Nat}
    (h : ∀ x ∈ depCone net w, u x = v x) : run net u w = run net v w := by
  apply depConesFrom_congr (u := u) (v := v) (C := fun x => [x])
  · intro k hk; exact hk k (by simp)
  · intro x hx; exact h x ((listDedup_mem _ x).mpr hx)

/-- If output wire `w` differs from `0`, some input wire in its dependency cone is nonzero. -/
theorem exists_mem_depCone_ne_zero {net : List (Nat × Nat)} {v : Nat → Nat} {w : Nat}
    (hne : run net v w ≠ 0) : ∃ u ∈ depCone net w, v u ≠ 0 := by
  have h := fun hall => hne (by
    rw [run_eq_of_eq_on_depCone net hall, run_const])
  exact Classical.byContradiction fun hno => h fun u hu =>
    Classical.byContradiction fun hvu => hno ⟨u, hu, hvu⟩

/-- If output wire `w` differs from `1`, some input wire in its dependency cone is not `1`. -/
theorem exists_mem_depCone_ne_one {net : List (Nat × Nat)} {v : Nat → Nat} {w : Nat}
    (hne : run net v w ≠ 1) : ∃ u ∈ depCone net w, v u ≠ 1 := by
  have h := fun hall => hne (by
    rw [run_eq_of_eq_on_depCone net hall, run_const])
  exact Classical.byContradiction fun hno => h fun u hu =>
    Classical.byContradiction fun hvu => hno ⟨u, hu, hvu⟩

private theorem stepsFrom_pairwiseDisjoint_le {L : List (Nat × Nat)}
    (hL : PairwiseDisjoint L) {t : Nat → Nat} {r : Nat}
    (hdisj : ∀ d ∈ L, t d.1 ≤ r ∧ t d.2 ≤ r) (hall : ∀ k, t k ≤ r + 1) :
    ∀ k, stepsFrom t L k ≤ r + 1 := by
  induction L generalizing t with
  | nil => exact hall
  | cons c cs ih =>
    simp only [PairwiseDisjoint, List.pairwise_cons] at hL
    have ⟨hc_disj, hcs⟩ := hL
    have hc_le := hdisj c (by simp)
    apply ih hcs
    · intro d hd
      have hd_disj := hc_disj d hd
      have hd_le := hdisj d (by simp [hd])
      simp only [stepOne]
      have h1 : ¬ (d.1 = c.1 ∨ d.1 = c.2) := by
        intro ho; rcases ho with heq | heq
        · exact hd_disj.1 heq.symm
        · exact hd_disj.2.2.1 heq.symm
      have h2 : ¬ (d.2 = c.1 ∨ d.2 = c.2) := by
        intro ho; rcases ho with heq | heq
        · exact hd_disj.2.1 heq.symm
        · exact hd_disj.2.2.2 heq.symm
      simp [h1, h2, hd_le.1, hd_le.2]
    · intro k
      simp only [stepOne]
      have hk := hall k
      split <;> omega

private theorem stepsFrom_layers_le {layers : List (List (Nat × Nat))}
    (hl : ∀ L ∈ layers, PairwiseDisjoint L) :
    ∀ (t : Nat → Nat) (r : Nat), (∀ k, t k ≤ r) →
      ∀ k, stepsFrom t layers.flatten k ≤ r + layers.length := by
  induction layers with
  | nil => intro t r ht k; simpa using ht k
  | cons L rest ih =>
    intro t r ht k
    simp only [List.flatten_cons, stepsFrom_append, List.length_cons]
    have hL := hl L (by simp)
    have hrest : ∀ M ∈ rest, PairwiseDisjoint M := fun M hM => hl M (by simp [hM])
    have ht' : ∀ j, stepsFrom t L j ≤ r + 1 :=
      stepsFrom_pairwiseDisjoint_le hL (fun d _ => ⟨ht d.1, ht d.2⟩) (fun j => by have := ht j; omega)
    have hfin := ih hrest (stepsFrom t L) (r + 1) ht' k
    omega

theorem isNetwork_flatten_of_layered {n : Nat} {layers : List (List (Nat × Nat))}
    (hl : IsLayeredNet n layers) : IsNetwork n layers.flatten := by
  intro c hc
  rw [List.mem_flatten] at hc
  let ⟨L, hL, hcL⟩ := hc
  exact (hl L hL).1 c hcL

theorem depth_flatten_le_layers {n : Nat} {layers : List (List (Nat × Nat))}
    (hl : ∀ L ∈ layers, PairwiseDisjoint L) : depth n layers.flatten ≤ layers.length := by
  rw [depth_le_iff]
  intro k _
  rw [steps_eq_stepsFrom]
  have h := stepsFrom_layers_le hl (fun _ => 0) 0 (fun _ => Nat.le_refl 0) k
  omega

/-- Each parallel layer at most doubles every wire's dependency-cone cardinality. -/
theorem depConeLayers_length_le {layers : List (List (Nat × Nat))}
    (hl : ∀ L ∈ layers, PairwiseDisjoint L) (w : Nat) :
    (depConeLayers layers w).length ≤ 2 ^ layers.length := by
  have h1 := depCone_length_le_two_pow_steps layers.flatten w
  have h2 := stepsFrom_layers_le hl (fun _ => 0) 0 (fun _ => Nat.le_refl 0) w
  rw [steps_eq_stepsFrom] at h1
  exact Nat.le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))

/-- Every input wire `i < n` lies in the dependency cone of the maximum output wire `n - 1`. -/
theorem mem_depCone_last_of_sorts {n i : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hi : i < n) :
    i ∈ depCone net (n - 1) := by
  let v : Nat → Nat := fun k => if k = i then 1 else 0
  have hv_le : ∀ k, v k ≤ 1 := fun k => by dsimp only [v]; split <;> omega
  have hsum : sumRange n (run net v) = 1 := by
    rw [run_sumRange hn, sumRange_ite_eq]
    simp [hi]
  have hlast : run net v (n - 1) = 1 := by
    have hat := sorted_bool_at (n := n) (w := n - 1) (v := run net v) (by omega)
      (fun k _ => run_le_bound net hv_le k) (hs v)
    rw [hsum] at hat
    simpa [Nat.le_refl] using hat
  let ⟨u, hu, hvu⟩ := exists_mem_depCone_ne_zero (net := net) (v := v) (w := n - 1)
    (by omega)
  dsimp only [v] at hvu
  by_cases hui : u = i
  · exact hui ▸ hu
  · simp [hui] at hvu

/-- Dually, every input wire `i < n` lies in the dependency cone of output wire `0`. -/
theorem mem_depCone_zero_of_sorts {n i : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hi : i < n) :
    i ∈ depCone net 0 := by
  let v : Nat → Nat := fun k => if k = i then 0 else 1
  have hv_le : ∀ k, v k ≤ 1 := fun k => by dsimp only [v]; split <;> omega
  have hsum : sumRange n (run net v) = n - 1 := by
    rw [run_sumRange hn]
    have hadd : ∀ m, sumRange m v + sumRange m (fun k => if k = i then 1 else 0) = m := by
      intro m
      induction m with
      | zero => rfl
      | succ r ih =>
        simp only [sumRange]
        change sumRange r v + (if r = i then 0 else 1) +
          (sumRange r (fun k => if k = i then 1 else 0) + (if r = i then 1 else 0)) = r + 1
        split <;> omega
    have h1 := hadd n
    rw [sumRange_ite_eq] at h1
    simp only [hi, ite_true] at h1
    omega
  have hzero : run net v 0 = 0 := by
    have hat := sorted_bool_at (n := n) (w := 0) (v := run net v) (by omega)
      (fun k _ => run_le_bound net hv_le k) (hs v)
    rw [hsum] at hat
    have hnot : ¬ (n - (n - 1) ≤ 0) := by omega
    simpa [hnot] using hat
  let ⟨u, hu, hvu⟩ := exists_mem_depCone_ne_one (net := net) (v := v) (w := 0)
    (by omega)
  dsimp only [v] at hvu
  by_cases hui : u = i
  · exact hui ▸ hu
  · simp [hui] at hvu

/-- Classic dependency-cone lower bound: `n ≤ 2 ^ depth n net` for every sorting
network on `n ≥ 1` wires. -/
theorem le_two_pow_depth : ∀ n ≥ 1, ∀ net, IsNetwork n net → Sorts n net → n ≤ 2 ^ depth n net := by
  intro n hn1 net hn hs
  have hlen : n ≤ (depCone net (n - 1)).length :=
    le_length_of_forall_lt_mem n _ (fun i hi => mem_depCone_last_of_sorts hn hs hi)
  exact Nat.le_trans hlen (depCone_length_le_two_pow_depth net (by omega))

theorem ceilLog2_le_of_le_two_pow {n d : Nat} (h : n ≤ 2 ^ d) :
    ceilLog2 n ≤ d := by
  simp only [ceilLog2]
  by_cases h1 : n ≤ 1
  · simp [h1]
  · simp only [h1, ite_false]
    have hne : n - 1 ≠ 0 := by omega
    have hpow := Nat.log2_self_le hne
    by_cases hlt : Nat.log2 (n - 1) + 1 ≤ d
    · exact hlt
    · have hle : d ≤ Nat.log2 (n - 1) := by omega
      have hp : 2 ^ d ≤ 2 ^ Nat.log2 (n - 1) := Nat.pow_le_pow_right (by omega) hle
      omega

theorem le_two_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  simp only [ceilLog2]
  by_cases h1 : n ≤ 1
  · simp [h1]
  · simp only [h1, ite_false]
    have hlt := (Nat.log2_lt (n := n - 1) (k := Nat.log2 (n - 1) + 1) (by omega)).mp
      (Nat.lt_succ_self _)
    omega

/-- Unconditional logarithmic depth bound `D(n) ≥ ⌈log₂ n⌉`. -/
theorem depth_lower_ceilLog2 : ∀ n ≥ 1, DepthLowerBound n (ceilLog2 n) := by
  intro n hn1 net hn hs
  exact ceilLog2_le_of_le_two_pow (le_two_pow_depth n hn1 net hn hs)

/-- Unconditional logarithmic depth bound `D(n) ≥ ⌊log₂ n⌋`. -/
theorem depth_lower_log2 : ∀ n ≥ 1, DepthLowerBound n (Nat.log2 n) := by
  intro n hn1
  have hle : Nat.log2 n ≤ ceilLog2 n := by
    by_cases h1 : n = 1
    · subst h1; decide
    · have hpow := Nat.log2_self_le (n := n) (by omega)
      have hceil := le_two_pow_ceilLog2 n
      by_cases hc : Nat.log2 n ≤ ceilLog2 n
      · exact hc
      · have : 2 ^ (ceilLog2 n + 1) ≤ 2 ^ Nat.log2 n :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at this
        have hpos := Nat.two_pow_pos (ceilLog2 n)
        omega
  intro net hn hs
  exact Nat.le_trans hle (depth_lower_ceilLog2 n hn1 net hn hs)

theorem depth_lower_two_pow_succ (k : Nat) : DepthLowerBound (2 ^ k + 1) (k + 1) := by
  intro net hn hs
  have hpos : 1 ≤ 2 ^ k + 1 := Nat.le_add_left 1 _
  have h := le_two_pow_depth (2 ^ k + 1) hpos net hn hs
  by_cases hle : k + 1 ≤ depth (2 ^ k + 1) net
  · exact hle
  · have := Nat.pow_le_pow_right (n := 2) (by omega) (show depth (2 ^ k + 1) net ≤ k by omega)
    omega

theorem depth_lower_17_log2 : DepthLowerBound 17 5 :=
  depth_lower_two_pow_succ 4

theorem depth_lower_33_log2 : DepthLowerBound 33 6 :=
  depth_lower_two_pow_succ 5

theorem depth_lower_65_log2 : DepthLowerBound 65 7 :=
  depth_lower_two_pow_succ 6

/-! ### 2. Exact `r`-layer suffix hitting-set obstruction -/

/-- Exact `r`-layer suffix hitting-set theorem: if a network `S` of depth at most `r`
sorts every Boolean vector `b ∈ O`, then every wire `w < n` admits a single list `M_w`
of pairwise-distinct wires in `{0, …, n - 1}` of length at most `2 ^ r` that hits
`{u | b u = true}` whenever `hammingWeight n b ≥ n - w` and hits `{u | b u = false}`
whenever `hammingWeight n b < n - w`. -/
theorem suffix_hitting_set {n r w : Nat} {O : (Nat → Bool) → Prop} {S : List (Nat × Nat)}
    (hS : IsNetwork n S) (hd : depth n S ≤ r) (hsort : SortsOn n O S) (hw : w < n) :
    ∃ M : List Nat,
      M.Nodup ∧
      (∀ u ∈ M, u < n) ∧
      M.length ≤ 2 ^ r ∧
      (∀ b, O b → n - w ≤ hammingWeight n b → ∃ u ∈ M, b u = true) ∧
      (∀ b, O b → hammingWeight n b < n - w → ∃ u ∈ M, b u = false) := by
  refine ⟨depCone S w, depCone_nodup S w, depCone_lt hS hw, ?_, ?_, ?_⟩
  · exact Nat.le_trans (depCone_length_le_two_pow_depth S hw)
      (Nat.pow_le_pow_right (by omega) hd)
  · intro b hb hwgt
    have hhw : sumRange n (run S (boolToNatVec b)) = hammingWeight n b :=
      run_sumRange hS (boolToNatVec b)
    have hle_n := hammingWeight_le n b
    have hat := sorted_bool_at hw
      (fun k _ => run_le_bound S (boolToNatVec_le_one b) k) (hsort b hb)
    rw [hhw] at hat
    have hcond : n - hammingWeight n b ≤ w := by omega
    simp only [hcond, ite_true] at hat
    let ⟨u, hu, hvu⟩ := exists_mem_depCone_ne_zero (net := S) (v := boolToNatVec b) (w := w)
      (by omega)
    have hbt : b u = true := by
      simp only [boolToNatVec] at hvu
      cases hbu : b u
      · simp [hbu] at hvu
      · rfl
    exact ⟨u, hu, hbt⟩
  · intro b hb hwgt
    have hhw : sumRange n (run S (boolToNatVec b)) = hammingWeight n b :=
      run_sumRange hS (boolToNatVec b)
    have hat := sorted_bool_at hw
      (fun k _ => run_le_bound S (boolToNatVec_le_one b) k) (hsort b hb)
    rw [hhw] at hat
    have hcond : ¬ (n - hammingWeight n b ≤ w) := by omega
    simp only [hcond, ite_false] at hat
    let ⟨u, hu, hvu⟩ := exists_mem_depCone_ne_one (net := S) (v := boolToNatVec b) (w := w)
      (by omega)
    have hbf : b u = false := by
      simp only [boolToNatVec] at hvu
      cases hbu : b u
      · rfl
      · simp [hbu] at hvu
    exact ⟨u, hu, hbf⟩

/-- Dual two-set form returning explicit ones-hitting list `M_w` and zeros-hitting list `Z_w`
for every wire `w < n`. -/
theorem suffix_hitting_sets_dual {n r : Nat} {O : (Nat → Bool) → Prop} {S : List (Nat × Nat)}
    (hS : IsNetwork n S) (hd : depth n S ≤ r) (hsort : SortsOn n O S) :
    ∀ w < n,
      (∃ M : List Nat, M.Nodup ∧ (∀ u ∈ M, u < n) ∧ M.length ≤ 2 ^ r ∧
        ∀ b, O b → n - w ≤ hammingWeight n b → ∃ u ∈ M, b u = true) ∧
      (∃ Z : List Nat, Z.Nodup ∧ (∀ u ∈ Z, u < n) ∧ Z.length ≤ 2 ^ r ∧
        ∀ b, O b → hammingWeight n b < n - w → ∃ u ∈ Z, b u = false) := by
  intro w hw
  let ⟨M, hnd, hlt, hlen, hone, hzero⟩ := suffix_hitting_set hS hd hsort hw
  exact ⟨⟨M, hnd, hlt, hlen, hone⟩, ⟨M, hnd, hlt, hlen, hzero⟩⟩

/-- Layered-network form of the `r`-layer suffix hitting-set theorem. -/
theorem layered_suffix_hitting_set {n r w : Nat} {O : (Nat → Bool) → Prop}
    {layers : List (List (Nat × Nat))} (hl : IsLayeredNet n layers) (hr : layers.length ≤ r)
    (hsort : SortsOn n O layers.flatten) (hw : w < n) :
    ∃ M : List Nat,
      M.Nodup ∧
      (∀ u ∈ M, u < n) ∧
      M.length ≤ 2 ^ r ∧
      (∀ b, O b → n - w ≤ hammingWeight n b → ∃ u ∈ M, b u = true) ∧
      (∀ b, O b → hammingWeight n b < n - w → ∃ u ∈ M, b u = false) :=
  suffix_hitting_set (isNetwork_flatten_of_layered hl)
    (Nat.le_trans (depth_flatten_le_layers (fun L hL => (hl L hL).2)) hr) hsort hw

/-- Hitting-set obstruction (ones): if for some wire `w < n` no set of at most `2 ^ r`
distinct wires hits `{u | b u = true}` for every `b ∈ O` of weight `≥ n - w`, then no
depth-`≤ r` suffix sorts `O`. -/
theorem no_suffix_of_unhit_ones {n r w : Nat} {O : (Nat → Bool) → Prop} (hw : w < n)
    (hobs : ∀ M : List Nat, M.Nodup → (∀ u ∈ M, u < n) → M.length ≤ 2 ^ r →
      ∃ b, O b ∧ n - w ≤ hammingWeight n b ∧ ∀ u ∈ M, b u = false) :
    ¬ ∃ S : List (Nat × Nat), IsNetwork n S ∧ depth n S ≤ r ∧ SortsOn n O S := by
  rintro ⟨S, hS, hd, hsort⟩
  let ⟨M, hnd, hlt, hlen, hone, _⟩ := suffix_hitting_set hS hd hsort hw
  let ⟨b, hb, hwgt, hall⟩ := hobs M hnd hlt hlen
  let ⟨u, huM, hbu⟩ := hone b hb hwgt
  have := hall u huM
  rw [hbu] at this
  exact Bool.noConfusion this

/-- Hitting-set obstruction (zeros): dual contrapositive on vectors of weight `< n - w`. -/
theorem no_suffix_of_unhit_zeros {n r w : Nat} {O : (Nat → Bool) → Prop} (hw : w < n)
    (hobs : ∀ Z : List Nat, Z.Nodup → (∀ u ∈ Z, u < n) → Z.length ≤ 2 ^ r →
      ∃ b, O b ∧ hammingWeight n b < n - w ∧ ∀ u ∈ Z, b u = true) :
    ¬ ∃ S : List (Nat × Nat), IsNetwork n S ∧ depth n S ≤ r ∧ SortsOn n O S := by
  rintro ⟨S, hS, hd, hsort⟩
  let ⟨Z, hnd, hlt, hlen, _, hzero⟩ := suffix_hitting_set hS hd hsort hw
  let ⟨b, hb, hwgt, hall⟩ := hobs Z hnd hlt hlen
  let ⟨u, huZ, hbu⟩ := hzero b hb hwgt
  have := hall u huZ
  rw [hbu] at this
  exact Bool.noConfusion this

/-- Prefix specialization: a prefix `P` whose `OutputSet` fails the `r`-layer
hitting-set condition cannot be extended by any depth-`≤ r` suffix to a sorting network. -/
theorem no_prefix_extension_of_unhit_ones {n r w : Nat} {P : List (Nat × Nat)} (hw : w < n)
    (hobs : ∀ M : List Nat, M.Nodup → (∀ u ∈ M, u < n) → M.length ≤ 2 ^ r →
      ∃ b, OutputSet n P b ∧ n - w ≤ hammingWeight n b ∧ ∀ u ∈ M, b u = false) :
    ¬ ∃ S : List (Nat × Nat), IsNetwork n S ∧ depth n S ≤ r ∧ Sorts n (P ++ S) := by
  rintro ⟨S, hS, hd, hsort⟩
  apply no_suffix_of_unhit_ones (O := OutputSet n P) hw hobs
  refine ⟨S, hS, hd, ?_⟩
  rintro b ⟨x, hx⟩ i j hij hj
  have hcongr := run_congr_lt hS hx
  rw [← hcongr i (by omega), ← hcongr j hj, ← run_append]
  exact hsort (boolToNatVec x) i j hij hj

private def liftFinList (n : Nat) : (xs : List Nat) → (∀ u ∈ xs, u < n) → List (Fin n)
  | [], _ => []
  | x :: xs, h => ⟨x, h x (by simp)⟩ :: liftFinList n xs (fun u hu => h u (by simp [hu]))

private theorem liftFinList_length (n : Nat) (xs : List Nat) (h : ∀ u ∈ xs, u < n) :
    (liftFinList n xs h).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [liftFinList, ih]

private theorem mem_liftFinList_iff (n : Nat) (xs : List Nat) (h : ∀ u ∈ xs, u < n)
    (u : Fin n) : u ∈ liftFinList n xs h ↔ u.val ∈ xs := by
  induction xs with
  | nil => simp [liftFinList]
  | cons x xs ih =>
    simp only [liftFinList, List.mem_cons, ih]
    exact ⟨fun hm => hm.elim (fun heq => Or.inl (heq ▸ rfl)) Or.inr,
      fun hm => hm.elim (fun heq => Or.inl (Fin.ext heq)) Or.inr⟩

private theorem liftFinList_nodup (n : Nat) (xs : List Nat) (h : ∀ u ∈ xs, u < n)
    (hnd : xs.Nodup) : (liftFinList n xs h).Nodup := by
  induction xs with
  | nil => simp [liftFinList]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [liftFinList, List.nodup_cons, mem_liftFinList_iff]
    exact ⟨hnd.1, ih _ hnd.2⟩

/-- `Fin n`-indexed wrapper for `suffix_hitting_set`. -/
theorem suffix_hitting_set_fin {n r : Nat} {O : (Fin n → Bool) → Prop} {S : List (Nat × Nat)}
    (hS : IsNetwork n S) (hd : depth n S ≤ r)
    (hsort : ∀ x : Fin n → Bool, O x →
      IsSortedOn n (run S (boolToNatVec (fun k => if hk : k < n then x ⟨k, hk⟩ else false))))
    (w : Fin n) :
    ∃ M : List (Fin n),
      M.Nodup ∧
      M.length ≤ 2 ^ r ∧
      (∀ x : Fin n → Bool, O x →
        n - w.val ≤ hammingWeight n (fun k => if hk : k < n then x ⟨k, hk⟩ else false) →
        ∃ u ∈ M, x u = true) ∧
      (∀ x : Fin n → Bool, O x →
        hammingWeight n (fun k => if hk : k < n then x ⟨k, hk⟩ else false) < n - w.val →
        ∃ u ∈ M, x u = false) := by
  let O' : (Nat → Bool) → Prop :=
    fun b => ∃ x : Fin n → Bool, O x ∧ b = fun k => if hk : k < n then x ⟨k, hk⟩ else false
  have hsort' : SortsOn n O' S := by
    rintro b ⟨x, hx, rfl⟩
    exact hsort x hx
  let ⟨M, hnd, hlt, hlen, hone, hzero⟩ := suffix_hitting_set hS hd hsort' w.isLt
  refine ⟨liftFinList n M hlt, liftFinList_nodup n M hlt hnd, ?_, ?_, ?_⟩
  · rwa [liftFinList_length]
  · intro x hx hwgt
    let ⟨u, huM, hbu⟩ := hone _ ⟨x, hx, rfl⟩ hwgt
    have hu : u < n := hlt u huM
    simp only [hu, dite_true] at hbu
    exact ⟨⟨u, hu⟩, (mem_liftFinList_iff n M hlt ⟨u, hu⟩).mpr huM, hbu⟩
  · intro x hx hwgt
    let ⟨u, huM, hbu⟩ := hzero _ ⟨x, hx, rfl⟩ hwgt
    have hu : u < n := hlt u huM
    simp only [hu, dite_true] at hbu
    exact ⟨⟨u, hu⟩, (mem_liftFinList_iff n M hlt ⟨u, hu⟩).mpr huM, hbu⟩

/-! ### 3. Window-replacement soundness -/

/-- Subadditivity of network depth under concatenation (when `net₂` stays within `0..n-1`). -/
theorem depth_append_le {n : Nat} (net₁ net₂ : List (Nat × Nat)) (hn₂ : IsNetwork n net₂) :
    depth n (net₁ ++ net₂) ≤ depth n net₁ + depth n net₂ := by
  rw [depth_le_iff]
  intro k hk
  rw [steps_eq_stepsFrom, stepsFrom_append]
  have hmono := stepsFrom_mono_on hn₂ (t₁ := stepsFrom (fun _ => 0) net₁)
    (t₂ := fun _ => 0 + depth n net₁) (fun x hx => by
      rw [Nat.zero_add]; exact steps_le_depth net₁ hx) k hk
  rw [stepsFrom_add_const] at hmono
  have h2 := steps_le_depth net₂ hk
  rw [steps_eq_stepsFrom] at h2
  omega

theorem depth_append3_le {n : Nat} (A M D : List (Nat × Nat))
    (hM : IsNetwork n M) (hD : IsNetwork n D) :
    depth n (A ++ M ++ D) ≤ depth n A + depth n M + depth n D := by
  have h1 := depth_append_le (A ++ M) D hD
  have h2 := depth_append_le A M hM
  omega

theorem depth_append_left_le {n : Nat} (net₁ net₂ : List (Nat × Nat)) :
    depth n net₁ ≤ depth n (net₁ ++ net₂) := by
  apply depth_le_of_steps_le
  intro k hk
  refine ⟨k, hk, ?_⟩
  rw [steps_eq_stepsFrom, steps_eq_stepsFrom, stepsFrom_append]
  exact le_stepsFrom _ net₂ k

theorem depth_append_right_le {n : Nat} (net₁ net₂ : List (Nat × Nat)) :
    depth n net₂ ≤ depth n (net₁ ++ net₂) := by
  apply depth_le_of_steps_le
  intro k hk
  refine ⟨k, hk, ?_⟩
  rw [steps_eq_stepsFrom, steps_eq_stepsFrom, stepsFrom_append]
  exact stepsFrom_mono (fun _ => Nat.zero_le _) net₂ k

theorem mem_outputSet_of_run (n : Nat) (P : List (Nat × Nat)) (x : Nat → Bool) :
    OutputSet n P (fun k => decide (run P (boolToNatVec x) k = 1)) := by
  refine ⟨x, fun k _ => ?_⟩
  exact (boolToNatVec_decide_eq (run_le_bound P (boolToNatVec_le_one x)) k).symm

/-- `A ++ S` sorts all inputs iff `S` sorts every Boolean output in `OutputSet n A`. -/
theorem sorts_iff_sortsOn_outputSet {n : Nat} {A S : List (Nat × Nat)} (hS : IsNetwork n S) :
    Sorts n (A ++ S) ↔ SortsOn n (OutputSet n A) S := by
  rw [sorts_iff_sortsBool]
  constructor
  · rintro hs y ⟨x, hx⟩ i j hij hj
    have hc := run_congr_lt hS hx
    rw [← hc i (by omega), ← hc j hj, ← run_append]
    exact hs x i j hij hj
  · intro hs x i j hij hj
    let y : Nat → Bool := fun k => decide (run A (boolToNatVec x) k = 1)
    have hxy : ∀ k < n, run A (boolToNatVec x) k = boolToNatVec y k :=
      fun k _ => (boolToNatVec_decide_eq (run_le_bound A (boolToNatVec_le_one x)) k).symm
    have hc := run_congr_lt hS hxy
    rw [run_append, hc i (by omega), hc j hj]
    exact hs y ⟨x, hxy⟩ i j hij hj

/-- Window-replacement soundness via the Boolean `OutputSet n A` characterization. -/
theorem window_replace_sorts_iff {n : Nat} {A M' D : List (Nat × Nat)}
    (hM' : IsNetwork n M') (hD : IsNetwork n D) :
    Sorts n (A ++ M' ++ D) ↔
      ∀ y : Nat → Bool, OutputSet n A y → IsSortedOn n (run D (run M' (boolToNatVec y))) := by
  rw [List.append_assoc, sorts_iff_sortsOn_outputSet (isNetwork_append.mpr ⟨hM', hD⟩)]
  constructor
  · intro h y hy
    simpa [run_append] using h y hy
  · intro h y hy
    simpa [run_append] using h y hy

theorem window_replace_sorts {n : Nat} {A M' D : List (Nat × Nat)}
    (hM' : IsNetwork n M') (hD : IsNetwork n D)
    (h : ∀ y : Nat → Bool, OutputSet n A y → IsSortedOn n (run D (run M' (boolToNatVec y)))) :
    Sorts n (A ++ M' ++ D) :=
  (window_replace_sorts_iff hM' hD).mpr h

theorem size_upper_of_window_replace {n L : Nat} (A M' D : List (Nat × Nat))
    (hA : IsNetwork n A) (hM' : IsNetwork n M') (hD : IsNetwork n D)
    (h : ∀ y : Nat → Bool, OutputSet n A y → IsSortedOn n (run D (run M' (boolToNatVec y))))
    (hlen : A.length + M'.length + D.length ≤ L) :
    SizeUpperBound n L := by
  refine ⟨A ++ M' ++ D, isNetwork_append.mpr ⟨isNetwork_append.mpr ⟨hA, hM'⟩, hD⟩,
    window_replace_sorts hM' hD h, ?_⟩
  simp only [List.length_append]
  omega

theorem depth_upper_of_window_replace {n d : Nat} (A M' D : List (Nat × Nat))
    (hA : IsNetwork n A) (hM' : IsNetwork n M') (hD : IsNetwork n D)
    (h : ∀ y : Nat → Bool, OutputSet n A y → IsSortedOn n (run D (run M' (boolToNatVec y))))
    (hd : depth n (A ++ M' ++ D) ≤ d) :
    DepthUpperBound n d :=
  ⟨A ++ M' ++ D, isNetwork_append.mpr ⟨isNetwork_append.mpr ⟨hA, hM'⟩, hD⟩,
    window_replace_sorts hM' hD h, hd⟩

theorem depth_upper_of_window_replace_sum {n d : Nat} (A M' D : List (Nat × Nat))
    (hA : IsNetwork n A) (hM' : IsNetwork n M') (hD : IsNetwork n D)
    (h : ∀ y : Nat → Bool, OutputSet n A y → IsSortedOn n (run D (run M' (boolToNatVec y))))
    (hd : depth n A + depth n M' + depth n D ≤ d) :
    DepthUpperBound n d :=
  depth_upper_of_window_replace A M' D hA hM' hD h
    (Nat.le_trans (depth_append3_le A M' D hM' hD) hd)

/-- `D`-implication replacement on Boolean vectors in `OutputSet n A`. -/
theorem window_replace_of_D_imp {n : Nat} {A M M' D : List (Nat × Nat)}
    (hM : IsNetwork n M) (hM' : IsNetwork n M') (hD : IsNetwork n D)
    (hs : Sorts n (A ++ M ++ D))
    (himp : ∀ y : Nat → Bool, OutputSet n A y →
      IsSortedOn n (run D (run M (boolToNatVec y))) →
      IsSortedOn n (run D (run M' (boolToNatVec y)))) :
    Sorts n (A ++ M' ++ D) := by
  apply window_replace_sorts hM' hD
  intro y hy
  exact himp y hy ((window_replace_sorts_iff hM hD).mp hs y hy)

/-- `D`-implication replacement quantified over all Boolean inputs `x`. -/
theorem window_replace_of_sorted_imp_bool {n : Nat} {A M M' D : List (Nat × Nat)}
    (hs : Sorts n (A ++ M ++ D))
    (himp : ∀ b : Nat → Bool,
      IsSortedOn n (run D (run M (run A (boolToNatVec b)))) →
      IsSortedOn n (run D (run M' (run A (boolToNatVec b))))) :
    Sorts n (A ++ M' ++ D) := by
  rw [sorts_iff_sortsBool]
  intro b
  have hsb : IsSortedOn n (run D (run M (run A (boolToNatVec b)))) := by
    simpa [IsSortedOn, run_append] using hs (boolToNatVec b)
  simpa [IsSortedOn, run_append] using himp b hsb

/-- `A`-restricted semantic equivalence on `Nat` wire vectors preserves `Sorts`. -/
theorem window_replace_of_equiv {n : Nat} {A M M' D : List (Nat × Nat)}
    (hs : Sorts n (A ++ M ++ D))
    (heq : ∀ x : Nat → Nat, run M' (run A x) = run M (run A x)) :
    Sorts n (A ++ M' ++ D) := by
  intro v i j hij hj
  simp only [run_append, heq v]
  have := hs v i j hij hj
  simpa only [run_append] using this

/-- `OutputSet n A`-restricted equivalence on `{0, 1}` vectors preserves `Sorts`. -/
theorem window_replace_of_outputSet_eq {n : Nat} {A M M' D : List (Nat × Nat)}
    (hM : IsNetwork n M) (hM' : IsNetwork n M') (hD : IsNetwork n D)
    (hs : Sorts n (A ++ M ++ D))
    (heq : ∀ y : Nat → Bool, OutputSet n A y →
      ∀ k < n, run M' (boolToNatVec y) k = run M (boolToNatVec y) k) :
    Sorts n (A ++ M' ++ D) := by
  apply window_replace_of_D_imp hM hM' hD hs
  intro y hy hsort
  exact (isSortedOn_congr (run_congr_lt hD (heq y hy))).mpr hsort

/-! ### 4. Bundala–Závodný / Ehlers–Müller permutation subsumption soundness -/

/-- `π` is a bijection on `{0, …, n - 1}`. -/
def IsBijectionOn (n : Nat) (π : Nat → Nat) : Prop :=
  (∀ k < n, π k < n) ∧
  (∀ a b, a < n → b < n → π a = π b → a = b) ∧
  (∀ y < n, ∃ x < n, π x = y)

/-- `P₁` is permutation-subsumed by `P₂` via `π`: every Boolean output `y` of `P₁`
gives `y ∘ π ∈ OutputSet n P₂`. -/
def SubsumedBy (n : Nat) (P₁ P₂ : List (Nat × Nat)) (π : Nat → Nat) : Prop :=
  IsBijectionOn n π ∧
    ∀ y : Nat → Bool, OutputSet n P₁ y → OutputSet n P₂ (fun k => y (π k))

/-- Standardized suffix obtained by conjugating `orientNet S` by `π` and applying
Knuth's standardization. -/
def permSuffix (π : Nat → Nat) (S : List (Nat × Nat)) : List (Nat × Nat) :=
  standardize (mapNet π (orientNet S))

private theorem sumRange_comp_swap {n a b : Nat} (ha : a < n) (hb : b < n) (f : Nat → Nat) :
    sumRange n (fun x => f (swapNat a b x)) = sumRange n f := by
  by_cases hab : a = b
  · subst hab
    apply sumRange_congr
    intro x _
    simp only [swapNat]
    split
    · next h => subst h; rfl
    · rfl
  · apply sumRange_eq_of_update_two ha hb hab
    · intro k _ hka hkb; simp [swapNat, hka, hkb]
    · simp only [swapNat, ite_true, Ne.symm hab, ite_false]; omega

theorem sumRange_comp_bij {n : Nat} {π : Nat → Nat} (hπ : IsBijectionOn n π) (f : Nat → Nat) :
    sumRange n (fun j => f (π j)) = sumRange n f := by
  induction n generalizing π f with
  | zero => rfl
  | succ m ih =>
    let ⟨hlt, hinj, hsurj⟩ := hπ
    let a := π m
    have ha : a < m + 1 := hlt m (Nat.lt_succ_self m)
    have hm : m < m + 1 := Nat.lt_succ_self m
    let τ : Nat → Nat := fun x => swapNat a m (π x)
    have hτ_bij : IsBijectionOn m τ := by
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hpk : π k < m + 1 := hlt k (by omega)
        have hne : π k ≠ a := fun heq => by
          have := hinj k m (by omega) hm heq; omega
        simp only [τ, swapNat, hne, ite_false]
        split <;> omega
      · intro x y hx hy heq
        have h1 := congrArg (swapNat a m) heq
        dsimp only [τ] at h1
        rw [swapNat_involutive, swapNat_involutive] at h1
        exact hinj x y (by omega) (by omega) h1
      · intro y hy
        let z := swapNat a m y
        have hz : z < m + 1 := swapNat_lt ha hm (by omega)
        let ⟨x, hx, hpx⟩ := hsurj z hz
        have hxm : x ≠ m := by
          intro heq
          subst heq
          have h2 := congrArg (swapNat a x) hpx
          dsimp only [z] at h2
          rw [swapNat_involutive] at h2
          have hsa : swapNat a x a = x := by simp [swapNat]
          rw [show π x = a from rfl, hsa] at h2
          omega
        refine ⟨x, by omega, ?_⟩
        dsimp only [τ, z] at hpx ⊢
        rw [hpx, swapNat_involutive]
    have hstep : sumRange (m + 1) (fun j => f (π j)) =
        sumRange m (fun j => f (swapNat a m (τ j))) + f (swapNat a m m) := by
      simp only [sumRange]
      have h1 : sumRange m (fun j => f (π j)) = sumRange m (fun j => f (swapNat a m (τ j))) :=
        sumRange_congr fun j _ => by dsimp only [τ]; rw [swapNat_involutive]
      have h2 : swapNat a m m = a := by
        simp only [swapNat]
        split
        · next h => exact h
        · simp
      rw [h1, h2]
    rw [hstep, ih hτ_bij (fun y => f (swapNat a m y))]
    exact sumRange_comp_swap ha hm f

private theorem isNetwork_mapNet_bij {n : Nat} {π : Nat → Nat} (hπ : IsBijectionOn n π)
    {g : List (Nat × Nat)} (hg : IsNetwork n g) : IsNetwork n (mapNet π g) := by
  intro c hc
  simp only [mapNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hg d hd
  refine ⟨hπ.1 d.1 h1, hπ.1 d.2 h2, ?_⟩
  intro heq
  exact hne (hπ.2.1 d.1 d.2 h1 h2 heq)

private theorem stdPerm_append_of_le (A B : List (Nat × Nat))
    (hA : ∀ c ∈ A, c.1 ≤ c.2) : stdPerm (A ++ B) = stdPerm B := by
  induction A with
  | nil => rfl
  | cons c cs ih =>
    have hc : c.1 ≤ c.2 := hA c (by simp)
    have hcs : ∀ d ∈ cs, d.1 ≤ d.2 := fun d hd => hA d (by simp [hd])
    simp only [List.cons_append]
    rw [stdPerm]
    simp only [hc, ite_true, ih hcs]

theorem permSuffix_length (π : Nat → Nat) (S : List (Nat × Nat)) :
    (permSuffix π S).length = S.length := by
  simp [permSuffix, standardize_length]

theorem permSuffix_isNetwork {n : Nat} {π : Nat → Nat} (hπ : IsBijectionOn n π)
    {S : List (Nat × Nat)} (hS : IsNetwork n S) :
    IsNetwork n (permSuffix π S) :=
  standardize_isNetwork (isNetwork_mapNet_bij hπ (orientNet_isNetwork hS))

theorem permSuffix_standard {n : Nat} {π : Nat → Nat} (hπ : IsBijectionOn n π)
    {S : List (Nat × Nat)} (hS : IsNetwork n S) :
    IsStandard (permSuffix π S) := by
  intro c hc
  have hle := standardize_std (mapNet π (orientNet S)) c hc
  have hne := (permSuffix_isNetwork hπ hS c hc).2.2
  omega

theorem permSuffix_depth_le {n : Nat} {π : Nat → Nat} (hπ : IsBijectionOn n π)
    {S : List (Nat × Nat)} (hS : IsNetwork n S) :
    depth n (permSuffix π S) ≤ depth n S := by
  have ho := orientNet_isNetwork hS
  have h1 := standardize_depth_le (isNetwork_mapNet_bij hπ ho)
  have h2 : depth n (mapNet π (orientNet S)) ≤ depth n (orientNet S) := by
    apply depth_le_of_steps_le
    intro k hk
    let ⟨j, hj, hjk⟩ := hπ.2.2 k hk
    refine ⟨j, hj, ?_⟩
    rw [← hjk, steps_eq_stepsFrom, steps_eq_stepsFrom,
      stepsFrom_mapNet (P := fun x => x < n) hπ.2.1
        (fun d hd => ⟨(ho d hd).1, (ho d hd).2.1⟩) (fun _ => 0) j hj]
    exact Nat.le_refl _
  rw [orientNet_depth] at h2
  exact Nat.le_trans h1 h2

private theorem subsumption_gen_run_eq {n : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hS : IsNetwork n S) (hsub : SubsumedBy n P₁ P₂ π) (b : Nat → Bool) :
    ∃ b' : Nat → Bool, ∀ k < n,
      drun (mapNet π (orientNet S)) (run P₁ (boolToNatVec b)) (π k) =
        run (P₂ ++ S) (boolToNatVec b') k := by
  let y : Nat → Bool := fun k => decide (run P₁ (boolToNatVec b) k = 1)
  have hy : OutputSet n P₁ y := mem_outputSet_of_run n P₁ b
  let ⟨b', hb'⟩ := hsub.2 y hy
  refine ⟨b', fun k hk => ?_⟩
  have ho := orientNet_isNetwork hS
  rw [drun_mapNet (P := fun x => x < n) hsub.1.2.1
    (fun d hd => ⟨(ho d hd).1, (ho d hd).2.1⟩) _ k hk]
  have hagree : ∀ x < n, run P₁ (boolToNatVec b) (π x) = run P₂ (boolToNatVec b') x := by
    intro x hx
    have h1 := boolToNatVec_decide_eq (run_le_bound P₁ (boolToNatVec_le_one b)) (π x)
    have h2 := hb' x hx
    exact h1.symm.trans h2.symm
  rw [drun_congr (P := fun x => x < n) (fun d hd => ⟨(ho d hd).1, (ho d hd).2.1⟩) hagree k hk,
    drun_orientNet, run_append]

private theorem subsumption_gen_sorted {n : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hS : IsNetwork n S) (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S))
    (b : Nat → Bool) :
    ∀ i j, i ≤ j → j < n →
      drun (orientNet P₁ ++ mapNet π (orientNet S)) (boolToNatVec b) (π i) ≤
        drun (orientNet P₁ ++ mapNet π (orientNet S)) (boolToNatVec b) (π j) := by
  let ⟨b', hb'⟩ := subsumption_gen_run_eq hS hsub b
  intro i j hij hj
  rw [drun_append, drun_orientNet, hb' i (by omega), hb' j hj]
  exact hsort (boolToNatVec b') i j hij hj

private theorem subsumption_stdPerm_eq {n : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S)) :
    ∀ k < n, stdPerm (mapNet π (orientNet S)) k = π k := by
  let G := mapNet π (orientNet S)
  let H := orientNet P₁ ++ G
  have hG : IsNetwork n G := isNetwork_mapNet_bij hsub.1 (orientNet_isNetwork hS)
  have hH : IsNetwork n H := isNetwork_append.mpr ⟨orientNet_isNetwork hP₁, hG⟩
  have hstep : ∀ t ≤ n, ∀ j < n,
      (if t ≤ drun H id (π j) then 1 else 0) = if t ≤ j then 1 else 0 := by
    intro t ht
    let b : Nat → Bool := fun x => decide (t ≤ x)
    have htb : threshold t id = boolToNatVec b := by
      funext x
      simp only [threshold, id, boolToNatVec, b]
      by_cases htx : t ≤ x <;> simp [htx]
    have hcomp : drun H (boolToNatVec b) = fun x => if t ≤ drun H id x then 1 else 0 := by
      rw [← htb]
      exact drun_comp_mono (threshold_mono t) H id
    have huniq := sorted_bool_unique ht
      (f := fun j => drun H (boolToNatVec b) (π j))
      (fun j hj => drun_le_one hH (fun x _ => boolToNatVec_le_one b x) (π j) (hsub.1.1 j hj))
      (subsumption_gen_sorted hS hsub hsort b)
      (by
        rw [sumRange_comp_bij hsub.1, drun_sumRange hH, ← htb]
        exact sumRange_stepVec n t)
    intro j hj
    have hj' := huniq j hj
    rwa [hcomp] at hj'
  have hid : ∀ j < n, drun H id (π j) = j := by
    intro j hj
    have h1 := hstep j (by omega) j hj
    have h2 := hstep (j + 1) (by omega) j hj
    simp only [Nat.le_refl, ite_true] at h1
    by_cases hge : j ≤ drun H id (π j)
    · by_cases hgt : j + 1 ≤ drun H id (π j)
      · simp only [hgt, ite_true] at h2
        split at h2 <;> omega
      · omega
    · simp [hge] at h1
  intro k hk
  have hpk_lt : stdPerm G k < n := stdPerm_lt hG hk
  let ⟨j, hj, hπj⟩ := hsub.1.2.2 (stdPerm G k) hpk_lt
  have hstdH := standardize_std H
  have hkeq : k = drun (standardize H) id k := (congrFun (drun_std_id hstdH) k).symm
  rw [standardize_drun, stdPerm_append_of_le (orientNet P₁) G (orientNet_le P₁),
    ← hπj, hid j hj] at hkeq
  rw [← hπj, hkeq]

/-- Core Bundala–Závodný / Ehlers–Müller permutation-subsumption soundness:
`P₁ ++ permSuffix π S` is a valid sorting network whenever `P₁` is subsumed by `P₂`
and `P₂ ++ S` sorts. -/
theorem permSuffix_sorts {n : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S)) :
    Sorts n (P₁ ++ permSuffix π S) := by
  have hperm := subsumption_stdPerm_eq hP₁ hS hsub hsort
  have hstd := standardize_std (mapNet π (orientNet S))
  rw [sorts_iff_sortsBool]
  intro b i j hij hj
  let ⟨b', hb'⟩ := subsumption_gen_run_eq hS hsub b
  simp only [run_append, permSuffix, ← drun_eq_run_of_std hstd, standardize_drun,
    hperm i (by omega), hperm j hj, hb' i (by omega), hb' j hj]
  have hs' := hsort (boolToNatVec b') i j hij hj
  simpa only [run_append] using hs'

/-- Exact per-wire step identity for `P₁ ++ permSuffix π S`. -/
theorem permSuffix_steps_eq {n k : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S)) (hk : k < n) :
    steps (P₁ ++ permSuffix π S) k = stepsFrom (fun x => steps P₁ (π x)) S k := by
  have hperm := subsumption_stdPerm_eq hP₁ hS hsub hsort k hk
  have ho := orientNet_isNetwork hS
  rw [steps_eq_stepsFrom, stepsFrom_append, ← steps_eq_stepsFrom, permSuffix,
    standardize_stepsFrom, hperm,
    stepsFrom_mapNet (P := fun x => x < n) hsub.1.2.1
      (fun d hd => ⟨(ho d hd).1, (ho d hd).2.1⟩) (steps P₁) k hk,
    orientNet_stepsFrom]

/-- Depth preservation when wire finish times satisfy `steps P₁ (π x) ≤ steps P₂ x`. -/
theorem permSuffix_depth_append_le {n : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S))
    (hsteps : ∀ x < n, steps P₁ (π x) ≤ steps P₂ x) :
    depth n (P₁ ++ permSuffix π S) ≤ depth n (P₂ ++ S) := by
  apply depth_le_of_steps_le
  intro k hk
  refine ⟨k, hk, ?_⟩
  rw [permSuffix_steps_eq hP₁ hS hsub hsort hk]
  change stepsFrom (fun x => steps P₁ (π x)) S k ≤ stepsFrom (fun _ => 0) (P₂ ++ S) k
  rw [stepsFrom_append]
  exact stepsFrom_mono_on hS hsteps k hk

/-- Helper constructing `SubsumedBy` from the `∀ x, ∃ x', run P₁ x ∘ π = run P₂ x'` form. -/
theorem subsumedBy_of_run_bool {n : Nat} {P₁ P₂ : List (Nat × Nat)} {π : Nat → Nat}
    (hπ : IsBijectionOn n π)
    (h : ∀ x : Nat → Bool, ∃ x' : Nat → Bool,
      ∀ k < n, run P₁ (boolToNatVec x) (π k) = run P₂ (boolToNatVec x') k) :
    SubsumedBy n P₁ P₂ π := by
  refine ⟨hπ, ?_⟩
  rintro y ⟨x, hx⟩
  let ⟨x', hx'⟩ := h x
  refine ⟨x', fun k hk => ?_⟩
  rw [← hx' k hk]
  exact hx (π k) (hπ.1 k hk)

/-- Helper constructing `SubsumedBy` from the `Nat`-valued output-set form. -/
theorem subsumedBy_of_run_nat {n : Nat} {P₁ P₂ : List (Nat × Nat)} {π : Nat → Nat}
    (hπ : IsBijectionOn n π)
    (h : ∀ x : Nat → Nat, ∃ x' : Nat → Nat,
      ∀ k < n, run P₁ x (π k) = run P₂ x' k) :
    SubsumedBy n P₁ P₂ π := by
  apply subsumedBy_of_run_bool hπ
  intro x
  let ⟨x', hx'⟩ := h (boolToNatVec x)
  let b' : Nat → Bool := fun k => decide (1 ≤ x' k)
  refine ⟨b', fun k hk => ?_⟩
  have htb : (fun j => if 1 ≤ x' j then 1 else 0) = boolToNatVec b' := by
    funext j
    simp only [boolToNatVec, b']
    by_cases hj : 1 ≤ x' j <;> simp [hj]
  have htr := congrFun (run_threshold 1 P₂ x') k
  rw [htb] at htr
  rw [htr, ← hx' k hk]
  have hle := run_le_bound P₁ (boolToNatVec_le_one x) (π k)
  split <;> omega

/-- Bundala–Závodný layered-prefix subsumption: if `P₁` has depth `≤ p` and `S` has
depth `≤ r` extending `P₂` to a sorting network, then `P₁` extends via a standard suffix
`S'` of the same length and depth `≤ r` to a sorting network of depth `≤ p + r`. -/
theorem subsumption_extend_layered {n p r : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S))
    (hp : depth n P₁ ≤ p) (hr : depth n S ≤ r) :
    ∃ S' : List (Nat × Nat),
      IsNetwork n S' ∧
      IsStandard S' ∧
      S'.length = S.length ∧
      depth n S' ≤ r ∧
      depth n (P₁ ++ S') ≤ p + r ∧
      Sorts n (P₁ ++ S') := by
  refine ⟨permSuffix π S, permSuffix_isNetwork hsub.1 hS, permSuffix_standard hsub.1 hS,
    permSuffix_length π S, ?_, ?_, permSuffix_sorts hP₁ hS hsub hsort⟩
  · exact Nat.le_trans (permSuffix_depth_le hsub.1 hS) hr
  · have ha := depth_append_le P₁ (permSuffix π S) (permSuffix_isNetwork hsub.1 hS)
    have hs' := Nat.le_trans (permSuffix_depth_le hsub.1 hS) hr
    omega

/-- Exact size- and depth-preserving extension theorem under permutation subsumption. -/
theorem subsumption_extend_depth_size {n d k : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S))
    (hsteps : ∀ x < n, steps P₁ (π x) ≤ steps P₂ x)
    (hd : depth n (P₂ ++ S) ≤ d)
    (hlenP : P₁.length ≤ P₂.length)
    (hk : (P₂ ++ S).length ≤ k) :
    ∃ S' : List (Nat × Nat),
      IsNetwork n S' ∧
      IsStandard S' ∧
      IsStandard (orientNet P₁ ++ S') ∧
      depth n (P₁ ++ S') ≤ d ∧
      (P₁ ++ S').length ≤ k ∧
      Sorts n (P₁ ++ S') ∧
      Sorts n (orientNet P₁ ++ S') := by
  let S' := permSuffix π S
  have hS'n : IsNetwork n S' := permSuffix_isNetwork hsub.1 hS
  have hS'std : IsStandard S' := permSuffix_standard hsub.1 hS
  have hS'sorts : Sorts n (P₁ ++ S') := permSuffix_sorts hP₁ hS hsub hsort
  refine ⟨S', hS'n, hS'std, ?_, ?_, ?_, hS'sorts, ?_⟩
  · intro c hc
    rcases List.mem_append.mp hc with hc1 | hc2
    · exact orientNet_standard hP₁ c hc1
    · exact hS'std c hc2
  · exact Nat.le_trans (permSuffix_depth_append_le hP₁ hS hsub hsort hsteps) hd
  · simp only [List.length_append] at hk ⊢
    rw [permSuffix_length]
    omega
  · intro v i j hij hj
    have hor : run (orientNet P₁) v = run P₁ v := by
      rw [← drun_eq_run_of_std (orientNet_le P₁), drun_orientNet]
    simp only [run_append, hor]
    have := hS'sorts v i j hij hj
    simpa only [run_append] using this

/-- Size-only subsumption extension: if `P₁.length ≤ P₂.length` and `P₂ ++ S` sorts in
size `≤ k`, then `P₁` extends via a standard suffix `S'` to a sorting network of size `≤ k`
(with `depth n S' ≤ depth n S`). -/
theorem subsumption_extend_size {n k : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hsub : SubsumedBy n P₁ P₂ π) (hsort : Sorts n (P₂ ++ S))
    (hlenP : P₁.length ≤ P₂.length) (hk : (P₂ ++ S).length ≤ k) :
    ∃ S' : List (Nat × Nat),
      IsNetwork n S' ∧
      IsStandard S' ∧
      S'.length = S.length ∧
      depth n S' ≤ depth n S ∧
      (P₁ ++ S').length ≤ k ∧
      Sorts n (P₁ ++ S') := by
  refine ⟨permSuffix π S, permSuffix_isNetwork hsub.1 hS, permSuffix_standard hsub.1 hS,
    permSuffix_length π S, permSuffix_depth_le hsub.1 hS, ?_,
    permSuffix_sorts hP₁ hS hsub hsort⟩
  simp only [List.length_append] at hk ⊢
  rw [permSuffix_length]
  omega

private def finMapToNat {n : Nat} (π : Fin n → Fin n) (k : Nat) : Nat :=
  if hk : k < n then (π ⟨k, hk⟩).val else k

private theorem isBijectionOn_finMapToNat {n : Nat} {π : Fin n → Fin n}
    (hinj : ∀ a b : Fin n, π a = π b → a = b)
    (hsurj : ∀ y : Fin n, ∃ x : Fin n, π x = y) :
    IsBijectionOn n (finMapToNat π) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; simp [finMapToNat, hk]
  · intro a b ha hb heq
    simp only [finMapToNat, ha, hb, dite_true] at heq
    have := hinj ⟨a, ha⟩ ⟨b, hb⟩ (Fin.ext heq)
    exact congrArg Fin.val this
  · intro y hy
    let ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    refine ⟨x.val, x.isLt, ?_⟩
    simp [finMapToNat, x.isLt, hx]

/-- `Fin n`-bijection wrapper for Bundala–Závodný permutation subsumption. -/
theorem subsumption_extend_fin {n d : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Fin n → Fin n}
    (hP₁ : IsNetwork n P₁) (hS : IsNetwork n S)
    (hinj : ∀ a b : Fin n, π a = π b → a = b)
    (hsurj : ∀ y : Fin n, ∃ x : Fin n, π x = y)
    (hinc : ∀ y : Nat → Bool, OutputSet n P₁ y →
      OutputSet n P₂ (fun k => if hk : k < n then y (π ⟨k, hk⟩).val else false))
    (hsort : Sorts n (P₂ ++ S))
    (hd : depth n P₁ + depth n S ≤ d) :
    ∃ S' : List (Nat × Nat),
      IsNetwork n S' ∧
      IsStandard S' ∧
      S'.length = S.length ∧
      depth n (P₁ ++ S') ≤ d ∧
      Sorts n (P₁ ++ S') := by
  have hsub : SubsumedBy n P₁ P₂ (finMapToNat π) := by
    refine ⟨isBijectionOn_finMapToNat hinj hsurj, ?_⟩
    intro y hy
    let ⟨x', hx'⟩ := hinc y hy
    refine ⟨x', fun k hk => ?_⟩
    rw [hx' k hk]
    simp [boolToNatVec, finMapToNat, hk]
  let ⟨S', h1, h2, h3, _, h5, h6⟩ :=
    subsumption_extend_layered hP₁ hS hsub hsort (Nat.le_refl _) (Nat.le_refl _)
  exact ⟨S', h1, h2, h3, Nat.le_trans h5 hd, h6⟩

/-! ### 5. Pure-kernel exact upper bounds (`n = 11, 12, 13`) -/

/-- Optimal `n = 11` sorting network (size 35, depth 8). -/
def witnessNet11 : List (Nat × Nat) :=
  [(0, 9), (1, 6), (2, 4), (3, 7), (5, 8),
   (0, 1), (3, 5), (4, 10), (6, 9), (7, 8),
   (1, 3), (2, 5), (4, 7), (8, 10),
   (0, 4), (1, 2), (3, 7), (5, 9), (6, 8),
   (0, 1), (2, 6), (4, 5), (7, 8), (9, 10),
   (2, 4), (3, 6), (5, 7), (8, 9),
   (1, 2), (3, 4), (5, 6), (7, 8),
   (2, 3), (4, 5), (6, 7)]

/-- Optimal-size `n = 12` sorting network (size 39, depth 9). -/
def witnessNet12Size : List (Nat × Nat) :=
  [(0, 8), (1, 7), (2, 6), (3, 11), (4, 10), (5, 9),
   (0, 1), (2, 5), (3, 4), (6, 9), (7, 8), (10, 11),
   (0, 2), (1, 6), (5, 10), (9, 11),
   (0, 3), (1, 2), (4, 6), (5, 7), (8, 11), (9, 10),
   (1, 4), (3, 5), (6, 8), (7, 10),
   (1, 3), (2, 5), (6, 9), (8, 10),
   (2, 3), (4, 5), (6, 7), (8, 9),
   (4, 6), (5, 7),
   (3, 4), (5, 6), (7, 8)]

/-- Optimal-depth `n = 12` sorting network (size 40, depth 8). -/
def witnessNet12Depth : List (Nat × Nat) :=
  [(0, 8), (1, 7), (2, 6), (3, 11), (4, 10), (5, 9),
   (0, 2), (1, 4), (3, 5), (6, 8), (7, 10), (9, 11),
   (0, 1), (2, 9), (4, 7), (5, 6), (10, 11),
   (1, 3), (2, 7), (4, 9), (8, 10),
   (0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
   (1, 2), (3, 5), (6, 8), (9, 10),
   (2, 4), (3, 6), (5, 8), (7, 9),
   (1, 2), (3, 4), (5, 6), (7, 8), (9, 10)]

private theorem witnessNet11_check : checkBitSliced 11 witnessNet11 = true := by decide

theorem size_upper_11 : SizeUpperBound 11 35 :=
  size_upper_of_check witnessNet11 (by decide) witnessNet11_check (by decide)

theorem depth_upper_11 : DepthUpperBound 11 8 :=
  depth_upper_of_check witnessNet11 (by decide) witnessNet11_check (by decide)

theorem size_upper_12 : SizeUpperBound 12 39 :=
  size_upper_of_check witnessNet12Size (by decide) (by decide) (by decide)

theorem depth_upper_12 : DepthUpperBound 12 8 :=
  depth_upper_of_check witnessNet12Depth (by decide) (by decide) (by decide)

/-- Optimal-size `n = 13` sorting network (size 45, depth 10). -/
def witnessNet13Size : List (Nat × Nat) :=
  [(0, 12), (1, 10), (2, 9), (3, 7), (5, 11), (6, 8),
   (1, 6), (2, 3), (4, 11), (7, 9), (8, 10),
   (0, 4), (1, 2), (3, 6), (7, 8), (9, 10), (11, 12),
   (4, 6), (5, 9), (8, 11), (10, 12),
   (0, 5), (3, 8), (4, 7), (6, 11), (9, 10),
   (0, 1), (2, 5), (6, 9), (7, 8), (10, 11),
   (1, 3), (2, 4), (5, 6), (9, 10),
   (1, 2), (3, 4), (5, 7), (6, 8),
   (2, 3), (4, 5), (6, 7), (8, 9),
   (3, 4), (5, 6)]

/-- Optimal-depth `n = 13` sorting network (size 46, depth 9). -/
def witnessNet13Depth : List (Nat × Nat) :=
  [(0, 11), (1, 7), (2, 4), (3, 5), (8, 9), (10, 12),
   (0, 2), (3, 6), (4, 12), (5, 7), (8, 10),
   (0, 8), (1, 3), (2, 5), (4, 9), (6, 11), (7, 12),
   (0, 1), (2, 10), (3, 8), (4, 6), (9, 11),
   (1, 3), (2, 4), (5, 10), (6, 8), (7, 9), (11, 12),
   (1, 2), (3, 4), (5, 8), (6, 9), (7, 10),
   (2, 3), (4, 7), (5, 6), (8, 11), (9, 10),
   (4, 5), (6, 7), (8, 9), (10, 11),
   (3, 4), (5, 6), (7, 8), (9, 10)]

theorem size_upper_13 : SizeUpperBound 13 45 :=
  size_upper_of_check witnessNet13Size (by decide) (by decide) (by decide)

theorem depth_upper_13 : DepthUpperBound 13 9 :=
  depth_upper_of_check witnessNet13Depth (by decide) (by decide) (by decide)

/-! ### 6. Conditional depth & trace-deletion lifting -/

theorem depth_upper_mono_pred {n d : Nat} (h : DepthUpperBound (n + 1) d) :
    DepthUpperBound n d := by
  let ⟨net, hn, hs, hd⟩ := h
  exact ⟨pruneMax net 0, pruneMax_isNetwork hn (by omega),
    pruneMax_sorts hn hs (by omega), Nat.le_trans (pruneMax_depth_le hn (by omega)) hd⟩

/-- Monotonicity of `DepthUpperBound`: `m ≤ n → D(n) ≤ d → D(m) ≤ d`. -/
theorem depth_upper_mono {m n d : Nat} (hmn : m ≤ n) (h : DepthUpperBound n d) :
    DepthUpperBound m d := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact h
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact ih hmk (depth_upper_mono_pred h)
    · have hm : m = k + 1 := by omega
      subst hm; exact h

theorem size_upper_of_pruneMax {n w : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hw : w < n) :
    SizeUpperBound (n - 1) (net.length - traceMaxLen net w) := by
  refine ⟨pruneMax net w, pruneMax_isNetwork hn hw, pruneMax_sorts hn hs hw, ?_⟩
  have hl := pruneMax_length net w
  omega

theorem size_upper_of_pruneMin {n w : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hw : w < n) :
    SizeUpperBound (n - 1) (net.length - traceMinLen net w) := by
  refine ⟨pruneMin n net w, pruneMin_isNetwork hn hw, pruneMin_sorts hn hs hw, ?_⟩
  have hl := pruneMin_length hn hw
  omega

theorem size_upper_of_pruneMinMax {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net)
    (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    SizeUpperBound (n - 2) (net.length - pruneMinMaxRemoved net w₁ w₂) := by
  refine ⟨pruneMinMax n net w₁ w₂, pruneMinMax_isNetwork hn hw₁ hw₂ hne,
    pruneMinMax_sorts hn hs hw₁ hw₂ hne, ?_⟩
  have hl := pruneMinMax_length hn hw₁ hw₂ hne
  omega

theorem size_upper_of_prune {n L k : Nat} (hn1 : 1 ≤ n) (hk : 2 ^ k < n)
    (h : SizeUpperBound n L) : SizeUpperBound (n - 1) (L - (k + 1)) := by
  let ⟨net, hn, hs, hle⟩ := h
  let ⟨w, hw, hpow⟩ := exists_traceMaxLen_pow_ge hn hs hn1
  have htk : k + 1 ≤ traceMaxLen net w := by
    by_cases hc : traceMaxLen net w ≤ k
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hc; omega
    · omega
  let ⟨net', hn', hs', hle'⟩ := size_upper_of_pruneMax hn hs hw
  exact ⟨net', hn', hs', by omega⟩

theorem size_upper_mono_pred {n L : Nat} (h : SizeUpperBound (n + 1) L) :
    SizeUpperBound n L := by
  let ⟨net, hn, hs, hle⟩ := h
  let ⟨net', hn', hs', hle'⟩ := size_upper_of_pruneMax hn hs (w := 0) (by omega)
  exact ⟨net', hn', hs', by omega⟩

theorem size_upper_mono {m n L : Nat} (hmn : m ≤ n) (h : SizeUpperBound n L) :
    SizeUpperBound m L := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact h
  | succ k ih =>
    by_cases hmk : m ≤ k
    · exact ih hmk (size_upper_mono_pred h)
    · have hm : m = k + 1 := by omega
      subst hm; exact h

theorem size_upper_of_prune_const {m n L k : Nat} (hmn : m ≤ n) (hk : 2 ^ k < m + 1)
    (h : SizeUpperBound n L) : SizeUpperBound m (L - (k + 1) * (n - m)) := by
  induction n generalizing L with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simpa using h
  | succ r ih =>
    by_cases hmr : m ≤ r
    · have hstep := size_upper_of_prune (n := r + 1) (k := k) (by omega) (by omega) h
      have hrec := ih hmr (by simpa using hstep)
      let ⟨net, hn, hs, hle⟩ := hrec
      have harith : (k + 1) * (r + 1 - m) = (k + 1) + (k + 1) * (r - m) := by
        rw [show r + 1 - m = (r - m) + 1 by omega, Nat.mul_succ, Nat.add_comm]
      exact ⟨net, hn, hs, by omega⟩
    · have hm : m = r + 1 := by omega
      subst hm; simpa using h

theorem not_depth_upper_of_lower {m n d : Nat} (hmn : m ≤ n) (hl : DepthLowerBound m (d + 1)) :
    ¬ DepthUpperBound n d := by
  intro hu
  have := hl.le_of_upperBound (depth_upper_mono hmn hu)
  omega

theorem not_size_upper_of_lower {m n L : Nat} (hmn : m ≤ n) (hl : SizeLowerBound m (L + 1)) :
    ¬ SizeUpperBound n L := by
  intro hu
  have := hl.le_of_upperBound (size_upper_mono hmn hu)
  omega

/-- Conditional depth-lower-bound lifting for `n ≥ 18`. -/
theorem depth_lower_of_18_ge_10 (h : DepthLowerBound 18 10) : ∀ n ≥ 18, DepthLowerBound n 10 :=
  fun _ hn => depth_lower_mono hn h

theorem depth_lower_of_18_ge_11 (h : DepthLowerBound 18 11) : ∀ n ≥ 18, DepthLowerBound n 11 :=
  fun _ hn => depth_lower_mono hn h

theorem depth_lower_of_19_ge_11 (h : DepthLowerBound 19 11) : ∀ n ≥ 19, DepthLowerBound n 11 :=
  fun _ hn => depth_lower_mono hn h

theorem depth_lower_of_20_ge_11 (h : DepthLowerBound 20 11) : ∀ n ≥ 20, DepthLowerBound n 11 :=
  fun _ hn => depth_lower_mono hn h

theorem depth_lower_of_21_ge_12 (h : DepthLowerBound 21 12) : ∀ n ≥ 21, DepthLowerBound n 12 :=
  fun _ hn => depth_lower_mono hn h

theorem depth_lower_of_25_ge_13 (h : DepthLowerBound 25 13) : ∀ n ≥ 25, DepthLowerBound n 13 :=
  fun _ hn => depth_lower_mono hn h

/-- Conditional depth-from-size lower bounds for `n = 18..21`. -/
theorem depth_lower_18_of_size_91 (h : SizeLowerBound 18 91) : DepthLowerBound 18 11 :=
  depth_lower_of_size_lower h (d := 10) (by omega)

theorem depth_lower_19_of_size_91 (h : SizeLowerBound 19 91) : DepthLowerBound 19 11 :=
  depth_lower_of_size_lower h (d := 10) (by omega)

theorem depth_lower_20_of_size_101 (h : SizeLowerBound 20 101) : DepthLowerBound 20 11 :=
  depth_lower_of_size_lower h (d := 10) (by omega)

theorem depth_lower_21_of_size_111 (h : SizeLowerBound 21 111) : DepthLowerBound 21 12 :=
  depth_lower_of_size_lower h (d := 11) (by omega)

/-- Conditional size-lower-bound lifting for `n ≥ 18, 19, 20`. -/
theorem size_lower_of_18_ge_77 (h18 : SizeLowerBound 18 77) {m : Nat} (hm : 18 ≤ m) :
    SizeLowerBound m (77 + 5 * (m - 18)) :=
  size_lower_lift_const h18 (k := 4) (by decide) hm

theorem size_lower_of_19_ge_85 (h19 : SizeLowerBound 19 85) {m : Nat} (hm : 19 ≤ m) :
    SizeLowerBound m (85 + 5 * (m - 19)) :=
  size_lower_lift_const h19 (k := 4) (by decide) hm

theorem size_lower_of_20_ge_91 (h20 : SizeLowerBound 20 91) {m : Nat} (hm : 20 ≤ m) :
    SizeLowerBound m (91 + 5 * (m - 20)) :=
  size_lower_lift_const h20 (k := 4) (by decide) hm

/-- Conditional depth-upper-bound propagation downward. -/
theorem depth_upper_of_17_le_10 (h : DepthUpperBound 17 10) {m : Nat} (hm : m ≤ 17) :
    DepthUpperBound m 10 :=
  depth_upper_mono hm h

theorem depth_upper_of_20_le_11 (h : DepthUpperBound 20 11) {m : Nat} (hm : m ≤ 20) :
    DepthUpperBound m 11 :=
  depth_upper_mono hm h

theorem depth_upper_of_24_le_12 (h : DepthUpperBound 24 12) {m : Nat} (hm : m ≤ 24) :
    DepthUpperBound m 12 :=
  depth_upper_mono hm h

end LeapsInBounds.SortingNetwork
