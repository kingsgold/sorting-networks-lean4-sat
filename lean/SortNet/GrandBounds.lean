import SortNet.CertifiedBounds

/-!
# Disjoint-component factorization, `n = 18..20` certified bounds, and grand bundles

Pure Lean 4 Core formalization (zero external libraries, zero extra assumptions)
for Round 5 (FINAL) of the sorting-networks verification pipeline:

1. **Disjoint-component factorization (Cartesian-product `OutputSet`) & sorted-output
   stripping**: defines `splice`, `SupportedOn`, `DisjointFrom`, `RespectsMask`,
   `filterMask`, `filterNotMask`, `SpliceSet`, and `UnsortedOutputSet`. Proves wire
   invariance and congruence for disjoint components, exact splicing and commutativity
   of `run` (both concatenated `P₁ ++ P₂` and arbitrarily interleaved mask-respecting
   prefixes `P`), exact `steps` and `depth` formulas (`max`), the exact Cartesian-product
   `OutputSet` theorem (`OutputSet n P = SpliceSet mask (OutputSet n P₁) (OutputSet n P₂)`),
   exact suffix-sorting equivalence (`sorts_disjoint_append_iff`,
   `sorts_respectsMask_iff`), and sorted-output stripping
   (`Sorts n (P ++ S) ↔ SortsOn n (UnsortedOutputSet n P) S`), together with the
   2-component embedding helper `shiftNet` / `embedDisjoint` and merge soundness.
   This formally certifies the disjoint-component prefix factorization and unsorted-state
   filtering used in `net_analyze`, `compute_exact_prefix_unsorted`, and `sn_sat_tool`.
2. **Exact `3^p * 2^(n - 2p)` pure-kernel certification of `n = 18, 19, 20` upper bounds**:
   embeds the 6 best-known witnesses verbatim from `r01/baselines/networks/` and reuses
   `sorts_of_checkBitSlicedLeading` / `pareto_upper_of_checkLeading` from
   `SortNet.CertifiedBounds` (checked strictly inside the Lean kernel via `decide +kernel`,
   emitting `of_decide_eq_true (Eq.refl true)` with zero compiler-trust escapes and zero
   `maxRecDepth` overrides): `S(18) ≤ 77`, `D(18) ≤ 11`, `S(19) ≤ 85`, `D(19) ≤ 11`,
   `S(20) ≤ 91`, and `D(20) ≤ 11` (together with their concrete `(s, d)` Pareto pairs).
3. **Monotonicity, `S(20) ≤ 91` / `D(20) ≤ 11` corollaries, and unconditional `S(n)`
   bounds through `n = 32` (`S(32) ≥ 130`, `D(33) ≥ 9`)**: packages wire-count and
   bound-value monotonicity, lower/upper consistency, `D(20) ≤ 11 → D(18..20) ≤ 11`,
   pruning corollaries from `S(20) ≤ 91`, conditional exactness for `n = 18..20`, and
   every unconditional size lower bound `S(17)..S(32)` plus `S(33) ≥ 136`, `D(33) ≥ 9`.
4. **Grand campaign summary bundles**: `grand_pareto_14_to_20`,
   `grand_upper_bounds_1_to_20`, `grand_bounds_1_to_20`, and `grand_campaign_summary`
   unifying exact `S(1..6)` / `D(1..6)`, kernel-checked `S(1..20)` / `D(1..20)` upper
   bounds, `D(n) ≥ ⌈log₂ n⌉`, the Van Voorhis step, mandatory adjacent comparators,
   `missingAdj` pruning, mirror closure, window replacement, permutation subsumption,
   disjoint-component product exactness, sorted-output stripping, and unconditional
   bounds through `n = 32, 33`.
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 1. Disjoint-component factorization & sorted-output stripping -/

/-- Pointwise splice of two wire assignments guided by a Boolean wire mask. -/
def splice {α : Type} (mask : Nat → Bool) (u v : Nat → α) : Nat → α :=
  fun k => if mask k then u k else v k

/-- Every comparator of `net` has both endpoints in `{k | mask k = true}`. -/
def SupportedOn (mask : Nat → Bool) (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, mask c.1 = true ∧ mask c.2 = true

/-- Every comparator of `net` has both endpoints in `{k | mask k = false}`. -/
def DisjointFrom (mask : Nat → Bool) (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, mask c.1 = false ∧ mask c.2 = false

/-- Every comparator of `net` stays within a single side of the bipartition `mask`. -/
def RespectsMask (mask : Nat → Bool) (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, mask c.1 = mask c.2

/-- Subnetwork of comparators whose first endpoint satisfies `mask`. -/
def filterMask (mask : Nat → Bool) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter (fun c => mask c.1)

/-- Subnetwork of comparators whose first endpoint satisfies `!mask`. -/
def filterNotMask (mask : Nat → Bool) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.filter (fun c => !mask c.1)

/-- Cartesian-product splice of two Boolean vector sets across `mask`. -/
def SpliceSet (mask : Nat → Bool) (A B : (Nat → Bool) → Prop) (y : Nat → Bool) : Prop :=
  ∃ y₁ y₂ : Nat → Bool, A y₁ ∧ B y₂ ∧ y = splice mask y₁ y₂

/-- Subset of `OutputSet n P` consisting of unsorted `{0, 1}` vectors on `0, …, n - 1`. -/
def UnsortedOutputSet (n : Nat) (P : List (Nat × Nat)) (y : Nat → Bool) : Prop :=
  OutputSet n P y ∧ ¬ IsSortedOn n (boolToNatVec y)

/-- Shift every comparator of `net` upward by `off` wires. -/
def shiftNet (off : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map (fun c => (c.1 + off, c.2 + off))

/-- Embed two networks on disjoint contiguous blocks `[0, n₁)` and `[n₁, n₁ + n₂)`. -/
def embedDisjoint (n₁ : Nat) (P₁ P₂ : List (Nat × Nat)) : List (Nat × Nat) :=
  P₁ ++ shiftNet n₁ P₂

private theorem runBool_spec_gb (net : List (Nat × Nat)) (b : Nat → Bool) (k : Nat) :
    boolToNatVec (runBool net b) k = run net (boolToNatVec b) k := by
  have hb : ∀ j, boolToNatVec b j ≤ 1 := fun j => by
    simp only [boolToNatVec]; split <;> omega
  have hr := run_le_bound net hb k
  simp only [boolToNatVec, runBool, decide_eq_true_eq]
  split <;> omega

@[simp] theorem splice_true {α : Type} (mask : Nat → Bool) (u v : Nat → α) {k : Nat}
    (hk : mask k = true) : splice mask u v k = u k := by
  simp [splice, hk]

@[simp] theorem splice_false {α : Type} (mask : Nat → Bool) (u v : Nat → α) {k : Nat}
    (hk : mask k = false) : splice mask u v k = v k := by
  simp [splice, hk]

theorem splice_self {α : Type} (mask : Nat → Bool) (u : Nat → α) :
    splice mask u u = u := by
  funext k; simp only [splice]; cases mask k <;> rfl

theorem splice_not {α : Type} (mask : Nat → Bool) (u v : Nat → α) :
    splice (fun k => !mask k) u v = splice mask v u := by
  funext k; by_cases h : mask k = true <;> simp [splice, h]

theorem splice_boolToNatVec (mask : Nat → Bool) (b₁ b₂ : Nat → Bool) :
    boolToNatVec (splice mask b₁ b₂) = splice mask (boolToNatVec b₁) (boolToNatVec b₂) := by
  funext k; by_cases h : mask k = true <;> simp [boolToNatVec, splice, h]

theorem disjointFrom_iff_supportedOn_not (mask : Nat → Bool) (net : List (Nat × Nat)) :
    DisjointFrom mask net ↔ SupportedOn (fun k => !mask k) net := by
  simp [DisjointFrom, SupportedOn]

theorem supportedOn_nil (mask : Nat → Bool) : SupportedOn mask [] := by
  intro c hc; simp at hc

theorem supportedOn_cons (mask : Nat → Bool) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    SupportedOn mask (c :: cs) ↔ (mask c.1 = true ∧ mask c.2 = true) ∧ SupportedOn mask cs := by
  constructor
  · intro h; exact ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩
  · rintro ⟨hc, hcs⟩ d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hcs d hd

theorem supportedOn_append (mask : Nat → Bool) (net₁ net₂ : List (Nat × Nat)) :
    SupportedOn mask (net₁ ++ net₂) ↔ SupportedOn mask net₁ ∧ SupportedOn mask net₂ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
           fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem disjointFrom_nil (mask : Nat → Bool) : DisjointFrom mask [] := by
  intro c hc; simp at hc

theorem disjointFrom_cons (mask : Nat → Bool) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    DisjointFrom mask (c :: cs) ↔ (mask c.1 = false ∧ mask c.2 = false) ∧ DisjointFrom mask cs := by
  rw [disjointFrom_iff_supportedOn_not, supportedOn_cons, ← disjointFrom_iff_supportedOn_not]
  simp

theorem disjointFrom_append (mask : Nat → Bool) (net₁ net₂ : List (Nat × Nat)) :
    DisjointFrom mask (net₁ ++ net₂) ↔ DisjointFrom mask net₁ ∧ DisjointFrom mask net₂ := by
  rw [disjointFrom_iff_supportedOn_not, supportedOn_append,
    ← disjointFrom_iff_supportedOn_not, ← disjointFrom_iff_supportedOn_not]

theorem respectsMask_append (mask : Nat → Bool) (net₁ net₂ : List (Nat × Nat)) :
    RespectsMask mask (net₁ ++ net₂) ↔ RespectsMask mask net₁ ∧ RespectsMask mask net₂ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
           fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem respectsMask_of_supportedOn_disjointFrom {mask : Nat → Bool}
    {P₁ P₂ : List (Nat × Nat)} (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) :
    RespectsMask mask (P₁ ++ P₂) := by
  rw [respectsMask_append]
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have ⟨a, b⟩ := h₁ c hc; rw [a, b]
  · have ⟨a, b⟩ := h₂ c hc; rw [a, b]

theorem filterMask_supportedOn {mask : Nat → Bool} {P : List (Nat × Nat)}
    (h : RespectsMask mask P) : SupportedOn mask (filterMask mask P) := by
  intro c hc
  simp only [filterMask, List.mem_filter] at hc
  exact ⟨hc.2, (h c hc.1).symm.trans hc.2⟩

theorem filterNotMask_disjointFrom {mask : Nat → Bool} {P : List (Nat × Nat)}
    (h : RespectsMask mask P) : DisjointFrom mask (filterNotMask mask P) := by
  intro c hc
  simp only [filterNotMask, List.mem_filter, Bool.not_eq_true'] at hc
  exact ⟨hc.2, (h c hc.1).symm.trans hc.2⟩

theorem filterMask_isNetwork {n : Nat} (mask : Nat → Bool) {P : List (Nat × Nat)}
    (hn : IsNetwork n P) : IsNetwork n (filterMask mask P) := by
  intro c hc
  exact hn c (List.mem_filter.mp hc).1

theorem filterNotMask_isNetwork {n : Nat} (mask : Nat → Bool) {P : List (Nat × Nat)}
    (hn : IsNetwork n P) : IsNetwork n (filterNotMask mask P) := by
  intro c hc
  exact hn c (List.mem_filter.mp hc).1

theorem length_filterMask_add_filterNotMask (mask : Nat → Bool) (P : List (Nat × Nat)) :
    (filterMask mask P).length + (filterNotMask mask P).length = P.length := by
  induction P with
  | nil => rfl
  | cons c cs ih =>
    simp only [filterMask, filterNotMask, List.filter_cons, List.length_cons] at ih ⊢
    cases mask c.1 <;> simp only [Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true, List.length_cons] <;> omega

/-! #### Wire invariance, congruence, commutativity, and `steps` / `depth` -/

theorem applyComparator_supportedOn_other {mask : Nat → Bool} {c : Nat × Nat}
    (hc : mask c.1 = true ∧ mask c.2 = true) (v : Nat → Nat) {k : Nat}
    (hk : mask k = false) : applyComparator v c k = v k := by
  apply applyComparator_other
  · intro heq; subst heq; exact Bool.noConfusion (hc.1.symm.trans hk)
  · intro heq; subst heq; exact Bool.noConfusion (hc.2.symm.trans hk)

theorem run_supportedOn_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : SupportedOn mask P) (v : Nat → Nat) {k : Nat} (hk : mask k = false) :
    run P v k = v k := by
  induction P generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := (supportedOn_cons mask c cs).mp hP
    rw [run_cons, ih hcs, applyComparator_supportedOn_other hc v hk]

theorem applyComparator_supportedOn_congr {mask : Nat → Bool} {c : Nat × Nat}
    (hc : mask c.1 = true ∧ mask c.2 = true) {u v : Nat → Nat}
    (huv : ∀ k, mask k = true → u k = v k) {k : Nat} (hk : mask k = true) :
    applyComparator u c k = applyComparator v c k := by
  have hmin : mask (min c.1 c.2) = true := by
    rcases Nat.le_total c.1 c.2 with h | h
    · simpa [Nat.min_eq_left h] using hc.1
    · simpa [Nat.min_eq_right h] using hc.2
  have hmax : mask (max c.1 c.2) = true := by
    rcases Nat.le_total c.1 c.2 with h | h
    · simpa [Nat.max_eq_right h] using hc.2
    · simpa [Nat.max_eq_left h] using hc.1
  simp only [applyComparator, huv _ hmin, huv _ hmax, huv _ hk]

theorem run_supportedOn_congr {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : SupportedOn mask P) {u v : Nat → Nat}
    (huv : ∀ k, mask k = true → u k = v k) {k : Nat} (hk : mask k = true) :
    run P u k = run P v k := by
  induction P generalizing u v with
  | nil => exact huv k hk
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := (supportedOn_cons mask c cs).mp hP
    exact ih hcs (fun j hj => applyComparator_supportedOn_congr hc huv hj)

theorem applyComparator_disjointFrom_other {mask : Nat → Bool} {c : Nat × Nat}
    (hc : mask c.1 = false ∧ mask c.2 = false) (v : Nat → Nat) {k : Nat}
    (hk : mask k = true) : applyComparator v c k = v k :=
  applyComparator_supportedOn_other (mask := fun j => !mask j) (by simp [hc.1, hc.2]) v
    (by simp [hk])

theorem run_disjointFrom_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : DisjointFrom mask P) (v : Nat → Nat) {k : Nat} (hk : mask k = true) :
    run P v k = v k :=
  run_supportedOn_other (mask := fun j => !mask j)
    ((disjointFrom_iff_supportedOn_not mask P).mp hP) v (by simp [hk])

theorem applyComparator_disjointFrom_congr {mask : Nat → Bool} {c : Nat × Nat}
    (hc : mask c.1 = false ∧ mask c.2 = false) {u v : Nat → Nat}
    (huv : ∀ k, mask k = false → u k = v k) {k : Nat} (hk : mask k = false) :
    applyComparator u c k = applyComparator v c k :=
  applyComparator_supportedOn_congr (mask := fun j => !mask j) (by simp [hc.1, hc.2])
    (fun j hj => huv j (by simpa using hj)) (by simp [hk])

theorem run_disjointFrom_congr {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : DisjointFrom mask P) {u v : Nat → Nat}
    (huv : ∀ k, mask k = false → u k = v k) {k : Nat} (hk : mask k = false) :
    run P u k = run P v k :=
  run_supportedOn_congr (mask := fun j => !mask j)
    ((disjointFrom_iff_supportedOn_not mask P).mp hP)
    (fun j hj => huv j (by simpa using hj)) (by simp [hk])

/-- Running `P₁ ++ P₂` on disjoint wire sets agrees with `run P₁` on `mask` and
`run P₂` on `!mask`. -/
theorem run_disjoint_append {mask : Nat → Bool} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) (v : Nat → Nat) :
    run (P₁ ++ P₂) v = splice mask (run P₁ v) (run P₂ v) := by
  funext k
  rw [run_append]
  cases hk : mask k
  · rw [splice_false mask _ _ hk]
    exact run_disjointFrom_congr h₂ (fun j hj => run_supportedOn_other h₁ v hj) hk
  · rw [splice_true mask _ _ hk]
    exact run_disjointFrom_other h₂ (run P₁ v) hk

/-- Running `P₁ ++ P₂` on a spliced input acts independently on each component. -/
theorem run_disjoint_append_splice {mask : Nat → Bool} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) (u₁ u₂ : Nat → Nat) :
    run (P₁ ++ P₂) (splice mask u₁ u₂) = splice mask (run P₁ u₁) (run P₂ u₂) := by
  rw [run_disjoint_append h₁ h₂]
  funext k
  cases hk : mask k
  · rw [splice_false mask _ _ hk, splice_false mask _ _ hk]
    exact run_disjointFrom_congr h₂ (fun j hj => splice_false mask u₁ u₂ hj) hk
  · rw [splice_true mask _ _ hk, splice_true mask _ _ hk]
    exact run_supportedOn_congr h₁ (fun j hj => splice_true mask u₁ u₂ hj) hk

/-- Disjoint subnetworks commute on every wire assignment. -/
theorem run_disjoint_comm {mask : Nat → Bool} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) (v : Nat → Nat) :
    run (P₁ ++ P₂) v = run (P₂ ++ P₁) v := by
  rw [run_disjoint_append h₁ h₂]
  have h₁' : DisjointFrom (fun k => !mask k) P₁ := by
    rw [disjointFrom_iff_supportedOn_not]; simpa using h₁
  have h₂' : SupportedOn (fun k => !mask k) P₂ :=
    (disjointFrom_iff_supportedOn_not mask P₂).mp h₂
  rw [run_disjoint_append h₂' h₁', splice_not]

/-- Any interleaved network respecting `mask` splits into the splice of its
two filtered components. -/
theorem run_respectsMask_splice {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) (v : Nat → Nat) :
    run P v = splice mask (run (filterMask mask P) v) (run (filterNotMask mask P) v) := by
  induction P generalizing v with
  | nil => simp [filterMask, filterNotMask, splice_self]
  | cons c cs ih =>
    have hceq : mask c.1 = mask c.2 := hP c (by simp)
    have hcs : RespectsMask mask cs := fun d hd => hP d (by simp [hd])
    rw [run_cons, ih hcs]
    cases hc1 : mask c.1
    · have hc2 : mask c.2 = false := hceq.symm.trans hc1
      have hfm : filterMask mask (c :: cs) = filterMask mask cs := by
        simp [filterMask, hc1]
      have hfnm : filterNotMask mask (c :: cs) = c :: filterNotMask mask cs := by
        simp [filterNotMask, hc1]
      rw [hfm, hfnm, run_cons]
      funext k
      cases hk : mask k
      · simp [splice, hk]
      · simp only [splice, hk, ite_true]
        exact run_supportedOn_congr (filterMask_supportedOn hcs)
          (fun j hj => applyComparator_disjointFrom_other ⟨hc1, hc2⟩ v hj) hk
    · have hc2 : mask c.2 = true := hceq.symm.trans hc1
      have hfm : filterMask mask (c :: cs) = c :: filterMask mask cs := by
        simp [filterMask, hc1]
      have hfnm : filterNotMask mask (c :: cs) = filterNotMask mask cs := by
        simp [filterNotMask, hc1]
      rw [hfm, hfnm, run_cons]
      funext k
      cases hk : mask k
      · simp only [splice, hk, Bool.false_eq_true, ite_false]
        exact run_disjointFrom_congr (filterNotMask_disjointFrom hcs)
          (fun j hj => applyComparator_supportedOn_other ⟨hc1, hc2⟩ v hj) hk
      · simp [splice, hk]

theorem run_respectsMask_eq_append {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) (v : Nat → Nat) :
    run P v = run (filterMask mask P ++ filterNotMask mask P) v := by
  rw [run_respectsMask_splice hP,
    run_disjoint_append (filterMask_supportedOn hP) (filterNotMask_disjointFrom hP)]

theorem run_respectsMask_splice_input {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) (u₁ u₂ : Nat → Nat) :
    run P (splice mask u₁ u₂) =
      splice mask (run (filterMask mask P) u₁) (run (filterNotMask mask P) u₂) := by
  rw [run_respectsMask_eq_append hP,
    run_disjoint_append_splice (filterMask_supportedOn hP) (filterNotMask_disjointFrom hP)]

theorem runBool_supportedOn_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : SupportedOn mask P) (b : Nat → Bool) {k : Nat} (hk : mask k = false) :
    runBool P b k = b k := by
  simp only [runBool, run_supportedOn_other hP _ hk, boolToNatVec]
  cases b k <;> rfl

theorem runBool_disjointFrom_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : DisjointFrom mask P) (b : Nat → Bool) {k : Nat} (hk : mask k = true) :
    runBool P b k = b k := by
  simp only [runBool, run_disjointFrom_other hP _ hk, boolToNatVec]
  cases b k <;> rfl

theorem runBool_disjoint_append {mask : Nat → Bool} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) (b : Nat → Bool) :
    runBool (P₁ ++ P₂) b = splice mask (runBool P₁ b) (runBool P₂ b) := by
  funext k
  simp only [runBool, run_disjoint_append h₁ h₂, splice]
  cases mask k <;> rfl

theorem runBool_respectsMask_splice {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) (b : Nat → Bool) :
    runBool P b = splice mask (runBool (filterMask mask P) b) (runBool (filterNotMask mask P) b) := by
  funext k
  simp only [runBool, run_respectsMask_splice hP, splice]
  cases mask k <;> rfl

private theorem stepOne_supportedOn_other {mask : Nat → Bool} {c : Nat × Nat}
    (hc : mask c.1 = true ∧ mask c.2 = true) (t : Nat → Nat) {k : Nat}
    (hk : mask k = false) : stepOne t c k = t k := by
  have h1 : k ≠ c.1 := fun heq => by subst heq; exact Bool.noConfusion (hc.1.symm.trans hk)
  have h2 : k ≠ c.2 := fun heq => by subst heq; exact Bool.noConfusion (hc.2.symm.trans hk)
  simp [stepOne, h1, h2]

private theorem stepsFrom_supportedOn_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : SupportedOn mask P) (t : Nat → Nat) {k : Nat} (hk : mask k = false) :
    stepsFrom t P k = t k := by
  induction P generalizing t with
  | nil => rfl
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := (supportedOn_cons mask c cs).mp hP
    rw [stepsFrom_cons, ih hcs, stepOne_supportedOn_other hc t hk]

private theorem stepOne_supportedOn_congr {mask : Nat → Bool} {c : Nat × Nat}
    (hc : mask c.1 = true ∧ mask c.2 = true) {t₁ t₂ : Nat → Nat}
    (ht : ∀ k, mask k = true → t₁ k = t₂ k) {k : Nat} (hk : mask k = true) :
    stepOne t₁ c k = stepOne t₂ c k := by
  simp only [stepOne, ht c.1 hc.1, ht c.2 hc.2, ht k hk]

private theorem stepsFrom_supportedOn_congr {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : SupportedOn mask P) {t₁ t₂ : Nat → Nat}
    (ht : ∀ k, mask k = true → t₁ k = t₂ k) {k : Nat} (hk : mask k = true) :
    stepsFrom t₁ P k = stepsFrom t₂ P k := by
  induction P generalizing t₁ t₂ with
  | nil => exact ht k hk
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := (supportedOn_cons mask c cs).mp hP
    exact ih hcs (fun j hj => stepOne_supportedOn_congr hc ht hj)

theorem steps_supportedOn_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : SupportedOn mask P) {k : Nat} (hk : mask k = false) : steps P k = 0 :=
  stepsFrom_supportedOn_other hP (fun _ => 0) hk

theorem steps_disjointFrom_other {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : DisjointFrom mask P) {k : Nat} (hk : mask k = true) : steps P k = 0 :=
  steps_supportedOn_other (mask := fun j => !mask j)
    ((disjointFrom_iff_supportedOn_not mask P).mp hP) (by simp [hk])

theorem steps_disjoint_append {mask : Nat → Bool} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) :
    steps (P₁ ++ P₂) = splice mask (steps P₁) (steps P₂) := by
  have h₂' := (disjointFrom_iff_supportedOn_not mask P₂).mp h₂
  funext k
  rw [steps_eq_stepsFrom, stepsFrom_append]
  cases hk : mask k
  · rw [splice_false mask _ _ hk]
    exact stepsFrom_supportedOn_congr h₂'
      (fun j hj => stepsFrom_supportedOn_other h₁ _ (by simpa using hj)) (by simp [hk])
  · rw [splice_true mask _ _ hk]
    exact stepsFrom_supportedOn_other h₂' _ (by simp [hk])

theorem depth_disjoint_append (n : Nat) {mask : Nat → Bool} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) :
    depth n (P₁ ++ P₂) = max (depth n P₁) (depth n P₂) := by
  apply Nat.le_antisymm
  · rw [depth_le_iff]
    intro k hk
    rw [steps_disjoint_append h₁ h₂]
    cases hmk : mask k
    · rw [splice_false mask _ _ hmk]
      exact Nat.le_trans (steps_le_depth P₂ hk) (Nat.le_max_right _ _)
    · rw [splice_true mask _ _ hmk]
      exact Nat.le_trans (steps_le_depth P₁ hk) (Nat.le_max_left _ _)
  · exact Nat.max_le.mpr ⟨depth_append_left_le P₁ P₂, depth_append_right_le P₁ P₂⟩

private theorem stepsFrom_respectsMask_splice {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) (t : Nat → Nat) :
    stepsFrom t P = splice mask (stepsFrom t (filterMask mask P))
      (stepsFrom t (filterNotMask mask P)) := by
  induction P generalizing t with
  | nil => simp [filterMask, filterNotMask, splice_self]
  | cons c cs ih =>
    have hceq : mask c.1 = mask c.2 := hP c (by simp)
    have hcs : RespectsMask mask cs := fun d hd => hP d (by simp [hd])
    rw [stepsFrom_cons, ih hcs]
    cases hc1 : mask c.1
    · have hc2 : mask c.2 = false := hceq.symm.trans hc1
      have hfm : filterMask mask (c :: cs) = filterMask mask cs := by
        simp [filterMask, hc1]
      have hfnm : filterNotMask mask (c :: cs) = c :: filterNotMask mask cs := by
        simp [filterNotMask, hc1]
      rw [hfm, hfnm, stepsFrom_cons]
      funext k
      cases hk : mask k
      · simp [splice, hk]
      · simp only [splice, hk, ite_true]
        exact stepsFrom_supportedOn_congr (filterMask_supportedOn hcs)
          (fun j hj => stepOne_supportedOn_other (mask := fun r => !mask r)
            (by simp [hc1, hc2]) t (by simp [hj])) hk
    · have hc2 : mask c.2 = true := hceq.symm.trans hc1
      have hfm : filterMask mask (c :: cs) = c :: filterMask mask cs := by
        simp [filterMask, hc1]
      have hfnm : filterNotMask mask (c :: cs) = filterNotMask mask cs := by
        simp [filterNotMask, hc1]
      rw [hfm, hfnm, stepsFrom_cons]
      funext k
      cases hk : mask k
      · simp only [splice, hk, Bool.false_eq_true, ite_false]
        exact stepsFrom_supportedOn_congr
          ((disjointFrom_iff_supportedOn_not mask _).mp (filterNotMask_disjointFrom hcs))
          (fun j hj => stepOne_supportedOn_other ⟨hc1, hc2⟩ t (by simpa using hj)) (by simp [hk])
      · simp [splice, hk]

theorem steps_respectsMask_splice {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) :
    steps P = splice mask (steps (filterMask mask P)) (steps (filterNotMask mask P)) :=
  stepsFrom_respectsMask_splice hP (fun _ => 0)

theorem depth_respectsMask (n : Nat) {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) :
    depth n P = max (depth n (filterMask mask P)) (depth n (filterNotMask mask P)) := by
  have hsteps : steps P = steps (filterMask mask P ++ filterNotMask mask P) := by
    rw [steps_respectsMask_splice hP,
      steps_disjoint_append (filterMask_supportedOn hP) (filterNotMask_disjointFrom hP)]
  rw [← depth_disjoint_append n (filterMask_supportedOn hP) (filterNotMask_disjointFrom hP)]
  simp only [depth, hsteps]

/-! #### Cartesian-product `OutputSet` factorization & sorted-output stripping -/

/-- Exact Cartesian-product factorization of `OutputSet` for two disjoint components. -/
theorem outputSet_disjoint_append_iff (n : Nat) {mask : Nat → Bool}
    {P₁ P₂ : List (Nat × Nat)} (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂)
    (y : Nat → Bool) :
    OutputSet n (P₁ ++ P₂) y ↔ SpliceSet mask (OutputSet n P₁) (OutputSet n P₂) y := by
  constructor
  · rintro ⟨x, hx⟩
    let y₁ : Nat → Bool := splice mask y (runBool P₁ x)
    let y₂ : Nat → Bool := splice mask (runBool P₂ x) y
    refine ⟨y₁, y₂, ⟨x, fun k hk => ?_⟩, ⟨x, fun k hk => ?_⟩, ?_⟩
    · cases hmk : mask k
      · simp only [y₁, splice_boolToNatVec, splice_false mask _ _ hmk, runBool_spec_gb]
      · simp only [y₁, splice_boolToNatVec, splice_true mask _ _ hmk]
        have hxk := hx k hk
        rw [run_disjoint_append h₁ h₂, splice_true mask _ _ hmk] at hxk
        exact hxk
    · cases hmk : mask k
      · simp only [y₂, splice_boolToNatVec, splice_false mask _ _ hmk]
        have hxk := hx k hk
        rw [run_disjoint_append h₁ h₂, splice_false mask _ _ hmk] at hxk
        exact hxk
      · simp only [y₂, splice_boolToNatVec, splice_true mask _ _ hmk, runBool_spec_gb]
    · funext k; simp only [y₁, y₂, splice]; cases mask k <;> rfl
  · rintro ⟨y₁, y₂, ⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, rfl⟩
    refine ⟨splice mask x₁ x₂, fun k hk => ?_⟩
    rw [splice_boolToNatVec, run_disjoint_append_splice h₁ h₂, splice_boolToNatVec]
    cases hmk : mask k
    · rw [splice_false mask _ _ hmk, splice_false mask _ _ hmk]; exact hx₂ k hk
    · rw [splice_true mask _ _ hmk, splice_true mask _ _ hmk]; exact hx₁ k hk

theorem outputSet_disjoint_append (n : Nat) {mask : Nat → Bool}
    {P₁ P₂ : List (Nat × Nat)} (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂) :
    OutputSet n (P₁ ++ P₂) = SpliceSet mask (OutputSet n P₁) (OutputSet n P₂) := by
  funext y; exact propext (outputSet_disjoint_append_iff n h₁ h₂ y)

/-- Exact Cartesian-product factorization of `OutputSet` for interleaved
mask-respecting prefixes. -/
theorem outputSet_respectsMask_iff (n : Nat) {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) (y : Nat → Bool) :
    OutputSet n P y ↔
      SpliceSet mask (OutputSet n (filterMask mask P)) (OutputSet n (filterNotMask mask P)) y := by
  have heq : OutputSet n P y ↔ OutputSet n (filterMask mask P ++ filterNotMask mask P) y := by
    simp only [OutputSet, run_respectsMask_eq_append hP]
  exact heq.trans
    (outputSet_disjoint_append_iff n (filterMask_supportedOn hP) (filterNotMask_disjointFrom hP) y)

theorem outputSet_respectsMask (n : Nat) {mask : Nat → Bool} {P : List (Nat × Nat)}
    (hP : RespectsMask mask P) :
    OutputSet n P =
      SpliceSet mask (OutputSet n (filterMask mask P)) (OutputSet n (filterNotMask mask P)) := by
  funext y; exact propext (outputSet_respectsMask_iff n hP y)

/-- Suffix `S` completes a disjoint prefix `P₁ ++ P₂` to a sorting network iff it sorts
every spliced pair `(y₁, y₂) ∈ OutputSet n P₁ × OutputSet n P₂`. -/
theorem sorts_disjoint_append_iff {n : Nat} {mask : Nat → Bool}
    {P₁ P₂ S : List (Nat × Nat)} (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂)
    (hS : IsNetwork n S) :
    Sorts n ((P₁ ++ P₂) ++ S) ↔
      ∀ y₁ y₂ : Nat → Bool, OutputSet n P₁ y₁ → OutputSet n P₂ y₂ →
        IsSortedOn n (run S (boolToNatVec (splice mask y₁ y₂))) := by
  rw [sorts_iff_sortsOn_outputSet hS]
  constructor
  · intro h y₁ y₂ hy₁ hy₂
    exact h (splice mask y₁ y₂)
      ((outputSet_disjoint_append_iff n h₁ h₂ _).mpr ⟨y₁, y₂, hy₁, hy₂, rfl⟩)
  · intro h y hy
    let ⟨y₁, y₂, hy₁, hy₂, heq⟩ := (outputSet_disjoint_append_iff n h₁ h₂ y).mp hy
    subst heq
    exact h y₁ y₂ hy₁ hy₂

/-- Interleaved form of `sorts_disjoint_append_iff`. -/
theorem sorts_respectsMask_iff {n : Nat} {mask : Nat → Bool} {P S : List (Nat × Nat)}
    (hP : RespectsMask mask P) (hS : IsNetwork n S) :
    Sorts n (P ++ S) ↔
      ∀ y₁ y₂ : Nat → Bool,
        OutputSet n (filterMask mask P) y₁ → OutputSet n (filterNotMask mask P) y₂ →
          IsSortedOn n (run S (boolToNatVec (splice mask y₁ y₂))) := by
  rw [sorts_iff_sortsOn_outputSet hS]
  constructor
  · intro h y₁ y₂ hy₁ hy₂
    exact h (splice mask y₁ y₂)
      ((outputSet_respectsMask_iff n hP _).mpr ⟨y₁, y₂, hy₁, hy₂, rfl⟩)
  · intro h y hy
    let ⟨y₁, y₂, hy₁, hy₂, heq⟩ := (outputSet_respectsMask_iff n hP y).mp hy
    subst heq
    exact h y₁ y₂ hy₁ hy₂

/-- Any valid comparator leaves an already-sorted wire vector unchanged. -/
theorem applyComparator_id_of_isSortedOn {n : Nat} {v : Nat → Nat} {c : Nat × Nat}
    (hc1 : c.1 < n) (hc2 : c.2 < n) (hs : IsSortedOn n v) :
    applyComparator v c = v :=
  applyComparator_id_of_le v c (hs (min c.1 c.2) (max c.1 c.2) (by omega) (by omega))

/-- Any valid comparator network leaves an already-sorted wire vector unchanged. -/
theorem run_id_of_isSortedOn {n : Nat} {net : List (Nat × Nat)} {v : Nat → Nat}
    (hn : IsNetwork n net) (hs : IsSortedOn n v) : run net v = v := by
  induction net with
  | nil => rfl
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    rw [run_cons, applyComparator_id_of_isSortedOn h1 h2 hs, ih hcs]

/-- Valid comparator networks preserve sortedness. -/
theorem isSortedOn_run_of_isSortedOn {n : Nat} {S : List (Nat × Nat)} {v : Nat → Nat}
    (hS : IsNetwork n S) (hs : IsSortedOn n v) : IsSortedOn n (run S v) := by
  rwa [run_id_of_isSortedOn hS hs]

/-- Already-sorted vectors can be stripped when testing any valid suffix `S`. -/
theorem sortsOn_iff_unsorted {n : Nat} {O : (Nat → Bool) → Prop} {S : List (Nat × Nat)}
    (hS : IsNetwork n S) :
    SortsOn n O S ↔ SortsOn n (fun b => O b ∧ ¬ IsSortedOn n (boolToNatVec b)) S := by
  constructor
  · intro h b hb; exact h b hb.1
  · intro h b hb
    by_cases hs : IsSortedOn n (boolToNatVec b)
    · exact isSortedOn_run_of_isSortedOn hS hs
    · exact h b ⟨hb, hs⟩

/-- Exact unsorted-output-set characterization: `Sorts n (P ++ S)` holds iff `S` sorts
every vector in `UnsortedOutputSet n P`. -/
theorem sorts_iff_sortsOn_unsortedOutputSet {n : Nat} {P S : List (Nat × Nat)}
    (hS : IsNetwork n S) :
    Sorts n (P ++ S) ↔ SortsOn n (UnsortedOutputSet n P) S := by
  rw [sorts_iff_sortsOn_outputSet hS, sortsOn_iff_unsorted hS]
  rfl

/-- `P` is already a sorting network iff `UnsortedOutputSet n P` is empty. -/
theorem unsortedOutputSet_empty_iff_sorts (n : Nat) (P : List (Nat × Nat)) :
    (∀ y : Nat → Bool, ¬ UnsortedOutputSet n P y) ↔ Sorts n P := by
  have hnil := sorts_iff_sortsOn_unsortedOutputSet (n := n) (P := P) (S := []) (isNetwork_nil n)
  rw [List.append_nil] at hnil
  rw [hnil]
  constructor
  · intro h y hy; exact False.elim (h y hy)
  · intro h y hy; exact hy.2 (h y hy)

theorem unsortedOutputSet_disjoint_append_iff (n : Nat) {mask : Nat → Bool}
    {P₁ P₂ : List (Nat × Nat)} (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂)
    (y : Nat → Bool) :
    UnsortedOutputSet n (P₁ ++ P₂) y ↔
      SpliceSet mask (OutputSet n P₁) (OutputSet n P₂) y ∧
        ¬ IsSortedOn n (boolToNatVec y) := by
  simp only [UnsortedOutputSet, outputSet_disjoint_append_iff n h₁ h₂]

theorem unsortedOutputSet_respectsMask_iff (n : Nat) {mask : Nat → Bool}
    {P : List (Nat × Nat)} (hP : RespectsMask mask P) (y : Nat → Bool) :
    UnsortedOutputSet n P y ↔
      SpliceSet mask (OutputSet n (filterMask mask P)) (OutputSet n (filterNotMask mask P)) y ∧
        ¬ IsSortedOn n (boolToNatVec y) := by
  simp only [UnsortedOutputSet, outputSet_respectsMask_iff n hP]

/-- Combined disjoint-product + sorted-output-stripping characterization (concatenated). -/
theorem sorts_disjoint_append_unsorted_iff {n : Nat} {mask : Nat → Bool}
    {P₁ P₂ S : List (Nat × Nat)} (h₁ : SupportedOn mask P₁) (h₂ : DisjointFrom mask P₂)
    (hS : IsNetwork n S) :
    Sorts n ((P₁ ++ P₂) ++ S) ↔
      ∀ y₁ y₂ : Nat → Bool, OutputSet n P₁ y₁ → OutputSet n P₂ y₂ →
        ¬ IsSortedOn n (boolToNatVec (splice mask y₁ y₂)) →
        IsSortedOn n (run S (boolToNatVec (splice mask y₁ y₂))) := by
  rw [sorts_disjoint_append_iff h₁ h₂ hS]
  constructor
  · intro h y₁ y₂ hy₁ hy₂ _; exact h y₁ y₂ hy₁ hy₂
  · intro h y₁ y₂ hy₁ hy₂
    by_cases hs : IsSortedOn n (boolToNatVec (splice mask y₁ y₂))
    · exact isSortedOn_run_of_isSortedOn hS hs
    · exact h y₁ y₂ hy₁ hy₂ hs

/-- Combined disjoint-product + sorted-output-stripping characterization (interleaved). -/
theorem sorts_respectsMask_unsorted_iff {n : Nat} {mask : Nat → Bool}
    {P S : List (Nat × Nat)} (hP : RespectsMask mask P) (hS : IsNetwork n S) :
    Sorts n (P ++ S) ↔
      ∀ y₁ y₂ : Nat → Bool,
        OutputSet n (filterMask mask P) y₁ → OutputSet n (filterNotMask mask P) y₂ →
        ¬ IsSortedOn n (boolToNatVec (splice mask y₁ y₂)) →
        IsSortedOn n (run S (boolToNatVec (splice mask y₁ y₂))) := by
  rw [sorts_respectsMask_iff hP hS]
  constructor
  · intro h y₁ y₂ hy₁ hy₂ _; exact h y₁ y₂ hy₁ hy₂
  · intro h y₁ y₂ hy₁ hy₂
    by_cases hs : IsSortedOn n (boolToNatVec (splice mask y₁ y₂))
    · exact isSortedOn_run_of_isSortedOn hS hs
    · exact h y₁ y₂ hy₁ hy₂ hs

/-! #### 2-component contiguous embedding helper (`shiftNet` / `embedDisjoint`) -/

theorem shiftNet_length (off : Nat) (net : List (Nat × Nat)) :
    (shiftNet off net).length = net.length := by
  simp [shiftNet]

theorem shiftNet_isNetwork {n off : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsNetwork (off + n) (shiftNet off net) := by
  intro c hc
  simp only [shiftNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hn d hd
  dsimp only; omega

theorem shiftNet_disjointFrom (off : Nat) (net : List (Nat × Nat)) :
    DisjointFrom (fun k => decide (k < off)) (shiftNet off net) := by
  intro c hc
  simp only [shiftNet, List.mem_map] at hc
  let ⟨d, _, hcd⟩ := hc
  subst hcd
  simp [decide_eq_false_iff_not]

private theorem applyComparator_shift_add (off : Nat) (v : Nat → Nat) (c : Nat × Nat) (k : Nat) :
    applyComparator v (c.1 + off, c.2 + off) (k + off) =
      applyComparator (fun i => v (i + off)) c k := by
  have hmin : min (c.1 + off) (c.2 + off) = min c.1 c.2 + off := by omega
  have hmax : max (c.1 + off) (c.2 + off) = max c.1 c.2 + off := by omega
  simp only [applyComparator, hmin, hmax]
  by_cases h1 : k = min c.1 c.2
  · simp [h1]
  · by_cases h2 : k = max c.1 c.2
    · simp [h2]
    · simp [h1, h2]

theorem shiftNet_run_add (off : Nat) (net : List (Nat × Nat)) (v : Nat → Nat) (k : Nat) :
    run (shiftNet off net) v (k + off) = run net (fun i => v (i + off)) k := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [shiftNet, List.map_cons, run_cons] at ih ⊢
    rw [ih]
    have hfun : (fun i => applyComparator v (c.1 + off, c.2 + off) (i + off)) =
        applyComparator (fun i => v (i + off)) c := by
      funext i; exact applyComparator_shift_add off v c i
    rw [hfun]

theorem shiftNet_run_lt (off : Nat) (net : List (Nat × Nat)) (v : Nat → Nat) {k : Nat}
    (hk : k < off) : run (shiftNet off net) v k = v k :=
  run_disjointFrom_other (shiftNet_disjointFrom off net) v (decide_eq_true hk)

private theorem stepOne_shift_add (off : Nat) (t : Nat → Nat) (c : Nat × Nat) (k : Nat) :
    stepOne t (c.1 + off, c.2 + off) (k + off) = stepOne (fun i => t (i + off)) c k := by
  simp only [stepOne]
  by_cases h : k = c.1 ∨ k = c.2
  · simp [h]
  · simp [h]

private theorem stepsFrom_shift_add (off : Nat) (net : List (Nat × Nat)) (t : Nat → Nat)
    (k : Nat) : stepsFrom t (shiftNet off net) (k + off) = stepsFrom (fun i => t (i + off)) net k := by
  induction net generalizing t with
  | nil => rfl
  | cons c cs ih =>
    simp only [shiftNet, List.map_cons, stepsFrom_cons] at ih ⊢
    rw [ih]
    have hfun : (fun i => stepOne t (c.1 + off, c.2 + off) (i + off)) =
        stepOne (fun i => t (i + off)) c := by
      funext i; exact stepOne_shift_add off t c i
    rw [hfun]

theorem shiftNet_steps_add (off : Nat) (net : List (Nat × Nat)) (k : Nat) :
    steps (shiftNet off net) (k + off) = steps net k :=
  stepsFrom_shift_add off net (fun _ => 0) k

theorem shiftNet_steps_lt (off : Nat) (net : List (Nat × Nat)) {k : Nat} (hk : k < off) :
    steps (shiftNet off net) k = 0 :=
  steps_disjointFrom_other (shiftNet_disjointFrom off net) (decide_eq_true hk)

theorem shiftNet_depth (n₁ n₂ : Nat) (net : List (Nat × Nat)) :
    depth (n₁ + n₂) (shiftNet n₁ net) = depth n₂ net := by
  apply Nat.le_antisymm
  · rw [depth_le_iff]
    intro k hk
    by_cases h : k < n₁
    · rw [shiftNet_steps_lt n₁ net h]; exact Nat.zero_le _
    · have hk' : k = (k - n₁) + n₁ := by omega
      rw [hk', shiftNet_steps_add]
      exact steps_le_depth net (by omega)
  · rw [depth_le_iff]
    intro k hk
    rw [← shiftNet_steps_add n₁ net k]
    exact steps_le_depth (shiftNet n₁ net) (by omega)

theorem shiftNet_outputSet_iff (n₁ n₂ : Nat) (net : List (Nat × Nat)) (y : Nat → Bool) :
    OutputSet (n₁ + n₂) (shiftNet n₁ net) y ↔ OutputSet n₂ net (fun i => y (i + n₁)) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun i => x (i + n₁), fun i hi => ?_⟩
    have hxi := hx (i + n₁) (by omega)
    rwa [shiftNet_run_add] at hxi
  · rintro ⟨x, hx⟩
    refine ⟨fun k => if k < n₁ then y k else x (k - n₁), fun k hk => ?_⟩
    by_cases h : k < n₁
    · rw [shiftNet_run_lt n₁ net _ h]; simp [boolToNatVec, h]
    · have hfun : (fun i => boolToNatVec (fun r => if r < n₁ then y r else x (r - n₁)) (i + n₁)) =
          boolToNatVec x := by
        funext i
        simp only [boolToNatVec, show ¬(i + n₁ < n₁) by omega, ite_false,
          show i + n₁ - n₁ = i by omega]
      have hshift := shiftNet_run_add n₁ net
        (boolToNatVec (fun r => if r < n₁ then y r else x (r - n₁))) (k - n₁)
      rw [hfun] at hshift
      have hres := hx (k - n₁) (by omega)
      have hres' : run net (boolToNatVec x) (k - n₁) = boolToNatVec y (k - n₁ + n₁) := hres
      have hcomb := hshift.trans hres'
      rwa [show k - n₁ + n₁ = k by omega] at hcomb

theorem embedDisjoint_length (n₁ : Nat) (P₁ P₂ : List (Nat × Nat)) :
    (embedDisjoint n₁ P₁ P₂).length = P₁.length + P₂.length := by
  simp [embedDisjoint, shiftNet_length]

theorem embedDisjoint_supportedOn_left {n₁ : Nat} {P₁ : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) : SupportedOn (fun k => decide (k < n₁)) P₁ := by
  intro c hc
  have ⟨a, b, _⟩ := h₁ c hc
  exact ⟨decide_eq_true a, decide_eq_true b⟩

theorem embedDisjoint_disjointFrom_right (n₁ : Nat) (P₂ : List (Nat × Nat)) :
    DisjointFrom (fun k => decide (k < n₁)) (shiftNet n₁ P₂) :=
  shiftNet_disjointFrom n₁ P₂

theorem embedDisjoint_isNetwork {n₁ n₂ : Nat} {P₁ P₂ : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (h₂ : IsNetwork n₂ P₂) :
    IsNetwork (n₁ + n₂) (embedDisjoint n₁ P₁ P₂) := by
  rw [embedDisjoint, isNetwork_append]
  refine ⟨fun c hc => ?_, shiftNet_isNetwork h₂⟩
  have ⟨a, b, hne⟩ := h₁ c hc
  exact ⟨by omega, by omega, hne⟩

theorem embedDisjoint_run_lt {n₁ : Nat} {P₁ : List (Nat × Nat)} (h₁ : IsNetwork n₁ P₁)
    (P₂ : List (Nat × Nat)) (v : Nat → Nat) {k : Nat} (hk : k < n₁) :
    run (embedDisjoint n₁ P₁ P₂) v k = run P₁ v k := by
  rw [embedDisjoint, run_disjoint_append (embedDisjoint_supportedOn_left h₁)
    (embedDisjoint_disjointFrom_right n₁ P₂)]
  simp [splice, hk]

theorem embedDisjoint_run_add {n₁ : Nat} {P₁ : List (Nat × Nat)} (h₁ : IsNetwork n₁ P₁)
    (P₂ : List (Nat × Nat)) (v : Nat → Nat) (k : Nat) :
    run (embedDisjoint n₁ P₁ P₂) v (k + n₁) = run P₂ (fun i => v (i + n₁)) k := by
  rw [embedDisjoint, run_disjoint_append (embedDisjoint_supportedOn_left h₁)
    (embedDisjoint_disjointFrom_right n₁ P₂),
    splice_false _ _ _ (decide_eq_false (by omega)), shiftNet_run_add]

theorem embedDisjoint_run {n₁ : Nat} {P₁ : List (Nat × Nat)} (h₁ : IsNetwork n₁ P₁)
    (P₂ : List (Nat × Nat)) (v : Nat → Nat) (k : Nat) :
    run (embedDisjoint n₁ P₁ P₂) v k =
      if k < n₁ then run P₁ v k else run P₂ (fun i => v (i + n₁)) (k - n₁) := by
  by_cases h : k < n₁
  · simp [h, embedDisjoint_run_lt h₁ P₂ v h]
  · simp only [h, ite_false]
    have hadd := embedDisjoint_run_add h₁ P₂ v (k - n₁)
    rwa [show k - n₁ + n₁ = k by omega] at hadd

theorem embedDisjoint_depth {n₁ : Nat} (n₂ : Nat) {P₁ : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (P₂ : List (Nat × Nat)) :
    depth (n₁ + n₂) (embedDisjoint n₁ P₁ P₂) = max (depth n₁ P₁) (depth n₂ P₂) := by
  rw [embedDisjoint, depth_disjoint_append (n₁ + n₂) (embedDisjoint_supportedOn_left h₁)
    (embedDisjoint_disjointFrom_right n₁ P₂), shiftNet_depth]
  congr 1
  apply Nat.le_antisymm
  · rw [depth_le_iff]
    intro k hk
    by_cases h : k < n₁
    · exact steps_le_depth P₁ h
    · rw [steps_supportedOn_other (embedDisjoint_supportedOn_left h₁) (decide_eq_false h)]
      exact Nat.zero_le _
  · rw [depth_le_iff]
    intro k hk
    exact steps_le_depth P₁ (by omega)

/-- Exact `OutputSet` product for `embedDisjoint n₁ P₁ P₂`. -/
theorem embedDisjoint_outputSet_iff {n₁ : Nat} (n₂ : Nat) {P₁ : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (P₂ : List (Nat × Nat)) (y : Nat → Bool) :
    OutputSet (n₁ + n₂) (embedDisjoint n₁ P₁ P₂) y ↔
      OutputSet n₁ P₁ y ∧ OutputSet n₂ P₂ (fun i => y (i + n₁)) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, fun k hk => ?_⟩, ⟨fun i => x (i + n₁), fun i hi => ?_⟩⟩
    · have hxk := hx k (by omega)
      rwa [embedDisjoint_run_lt h₁ P₂ _ hk] at hxk
    · have hxi := hx (i + n₁) (by omega)
      rwa [embedDisjoint_run_add h₁ P₂] at hxi
  · rintro ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
    refine ⟨fun k => if k < n₁ then x₁ k else x₂ (k - n₁), fun k hk => ?_⟩
    rw [embedDisjoint_run h₁ P₂]
    by_cases h : k < n₁
    · simp only [h, ite_true]
      have hcg := run_congr_lt h₁ (u := boolToNatVec (fun r => if r < n₁ then x₁ r else x₂ (r - n₁)))
        (v := boolToNatVec x₁) (fun r hr => by simp [boolToNatVec, hr]) k h
      exact hcg.trans (hx₁ k h)
    · simp only [h, ite_false]
      have hfun : (fun i => boolToNatVec (fun r => if r < n₁ then x₁ r else x₂ (r - n₁)) (i + n₁)) =
          boolToNatVec x₂ := by
        funext i
        simp only [boolToNatVec, show ¬(i + n₁ < n₁) by omega, ite_false,
          show i + n₁ - n₁ = i by omega]
      rw [hfun]
      have hres : run P₂ (boolToNatVec x₂) (k - n₁) = boolToNatVec y (k - n₁ + n₁) :=
        hx₂ (k - n₁) (by omega)
      rwa [show k - n₁ + n₁ = k by omega] at hres

theorem embedDisjoint_sorts_iff {n₁ n₂ : Nat} {P₁ P₂ S : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (hS : IsNetwork (n₁ + n₂) S) :
    Sorts (n₁ + n₂) (embedDisjoint n₁ P₁ P₂ ++ S) ↔
      ∀ y₁ y₂ : Nat → Bool, OutputSet n₁ P₁ y₁ → OutputSet n₂ P₂ y₂ →
        IsSortedOn (n₁ + n₂)
          (run S (boolToNatVec (splice (fun k => decide (k < n₁)) y₁ (fun k => y₂ (k - n₁))))) := by
  rw [sorts_iff_sortsOn_outputSet hS]
  constructor
  · intro h y₁ y₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    apply h
    rw [embedDisjoint_outputSet_iff n₂ h₁ P₂]
    refine ⟨⟨x₁, fun k hk => ?_⟩, ⟨x₂, fun i hi => ?_⟩⟩
    · rw [splice_boolToNatVec]
      simp only [splice, decide_eq_true hk, ite_true]
      exact hx₁ k hk
    · rw [hx₂ i hi]
      have hlt : ¬(i + n₁ < n₁) := by omega
      have hsub : i + n₁ - n₁ = i := by omega
      simp [boolToNatVec, splice, hlt, hsub]
  · intro h y hy
    have ⟨hy₁, hy₂⟩ := (embedDisjoint_outputSet_iff n₂ h₁ P₂ y).mp hy
    have hsp := h y (fun i => y (i + n₁)) hy₁ hy₂
    have heq : splice (fun k => decide (k < n₁)) y (fun k => y (k - n₁ + n₁)) = y := by
      funext k
      by_cases hk : k < n₁
      · simp [splice, hk]
      · simp [splice, hk, show k - n₁ + n₁ = k by omega]
    rwa [heq] at hsp

/-- Merging two sorted blocks placed by `embedDisjoint` yields a sorting network. -/
theorem embedDisjoint_sorts_of_merge {n₁ n₂ : Nat} {P₁ P₂ M : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (hs₁ : Sorts n₁ P₁) (hs₂ : Sorts n₂ P₂)
    (hM : IsNetwork (n₁ + n₂) M)
    (hmerge : ∀ y₁ y₂ : Nat → Bool,
      IsSortedOn n₁ (boolToNatVec y₁) → IsSortedOn n₂ (boolToNatVec y₂) →
      IsSortedOn (n₁ + n₂)
        (run M (boolToNatVec (splice (fun k => decide (k < n₁)) y₁ (fun k => y₂ (k - n₁)))))) :
    Sorts (n₁ + n₂) (embedDisjoint n₁ P₁ P₂ ++ M) := by
  rw [embedDisjoint_sorts_iff h₁ hM]
  rintro y₁ y₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
  apply hmerge
  · intro i j hij hj
    rw [← hx₁ i (by omega), ← hx₁ j hj]
    exact hs₁ (boolToNatVec x₁) i j hij hj
  · intro i j hij hj
    rw [← hx₂ i (by omega), ← hx₂ j hj]
    exact hs₂ (boolToNatVec x₂) i j hij hj

theorem pareto_upper_of_embedDisjoint_merge {n₁ n₂ : Nat} {P₁ P₂ M : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (h₂ : IsNetwork n₂ P₂) (hM : IsNetwork (n₁ + n₂) M)
    (hs₁ : Sorts n₁ P₁) (hs₂ : Sorts n₂ P₂)
    (hmerge : ∀ y₁ y₂ : Nat → Bool,
      IsSortedOn n₁ (boolToNatVec y₁) → IsSortedOn n₂ (boolToNatVec y₂) →
      IsSortedOn (n₁ + n₂)
        (run M (boolToNatVec (splice (fun k => decide (k < n₁)) y₁ (fun k => y₂ (k - n₁)))))) :
    ParetoUpperBound (n₁ + n₂) (P₁.length + P₂.length + M.length)
      (max (depth n₁ P₁) (depth n₂ P₂) + depth (n₁ + n₂) M) := by
  refine ⟨embedDisjoint n₁ P₁ P₂ ++ M,
    isNetwork_append.mpr ⟨embedDisjoint_isNetwork h₁ h₂, hM⟩,
    embedDisjoint_sorts_of_merge h₁ hs₁ hs₂ hM hmerge, ?_, ?_⟩
  · simp [embedDisjoint_length]
  · calc depth (n₁ + n₂) (embedDisjoint n₁ P₁ P₂ ++ M)
        ≤ depth (n₁ + n₂) (embedDisjoint n₁ P₁ P₂) + depth (n₁ + n₂) M :=
          depth_append_le _ _ hM
      _ = max (depth n₁ P₁) (depth n₂ P₂) + depth (n₁ + n₂) M := by
          rw [embedDisjoint_depth n₂ h₁ P₂]

theorem size_upper_of_embedDisjoint_merge {n₁ n₂ : Nat} {P₁ P₂ M : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (h₂ : IsNetwork n₂ P₂) (hM : IsNetwork (n₁ + n₂) M)
    (hs₁ : Sorts n₁ P₁) (hs₂ : Sorts n₂ P₂)
    (hmerge : ∀ y₁ y₂ : Nat → Bool,
      IsSortedOn n₁ (boolToNatVec y₁) → IsSortedOn n₂ (boolToNatVec y₂) →
      IsSortedOn (n₁ + n₂)
        (run M (boolToNatVec (splice (fun k => decide (k < n₁)) y₁ (fun k => y₂ (k - n₁)))))) :
    SizeUpperBound (n₁ + n₂) (P₁.length + P₂.length + M.length) :=
  pareto_size_upper (pareto_upper_of_embedDisjoint_merge h₁ h₂ hM hs₁ hs₂ hmerge)

theorem depth_upper_of_embedDisjoint_merge {n₁ n₂ : Nat} {P₁ P₂ M : List (Nat × Nat)}
    (h₁ : IsNetwork n₁ P₁) (h₂ : IsNetwork n₂ P₂) (hM : IsNetwork (n₁ + n₂) M)
    (hs₁ : Sorts n₁ P₁) (hs₂ : Sorts n₂ P₂)
    (hmerge : ∀ y₁ y₂ : Nat → Bool,
      IsSortedOn n₁ (boolToNatVec y₁) → IsSortedOn n₂ (boolToNatVec y₂) →
      IsSortedOn (n₁ + n₂)
        (run M (boolToNatVec (splice (fun k => decide (k < n₁)) y₁ (fun k => y₂ (k - n₁)))))) :
    DepthUpperBound (n₁ + n₂) (max (depth n₁ P₁) (depth n₂ P₂) + depth (n₁ + n₂) M) :=
  pareto_depth_upper (pareto_upper_of_embedDisjoint_merge h₁ h₂ hM hs₁ hs₂ hmerge)

/-! ### 2. Exact `3^p * 2^(n - 2p)` pure-kernel `n = 18..20` upper bounds -/

/-- Best-known size `n = 18` sorting network (`r01/baselines/networks/n18_s077_d12_024.json`;
size 77, depth 12; `p = 9`, `3^9 = 19,683` states). -/
def witnessNet18Size : List (Nat × Nat) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13), (14, 15), (16, 17), (0, 2),
   (1, 3), (4, 12), (5, 13), (6, 8), (9, 11), (14, 16), (15, 17), (0, 14), (1, 16), (2, 15),
   (3, 17), (0, 6), (1, 10), (2, 9), (7, 16), (8, 15), (11, 17), (1, 4), (3, 9), (5, 7),
   (8, 14), (10, 12), (13, 16), (0, 1), (2, 5), (3, 13), (4, 14), (7, 9), (8, 10), (12, 15),
   (16, 17), (1, 2), (3, 5), (4, 6), (11, 13), (12, 14), (15, 16), (4, 8), (5, 12), (6, 10),
   (7, 11), (9, 13), (1, 4), (2, 8), (3, 6), (5, 7), (9, 15), (10, 12), (11, 14), (13, 16),
   (2, 4), (5, 8), (6, 10), (7, 11), (9, 12), (13, 15), (3, 5), (6, 8), (7, 10), (9, 11),
   (12, 14), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14)]

/-- Best-known depth `n = 18` sorting network (`r01/baselines/networks/n18_s078_d11_025.json`;
size 78, depth 11; `p = 9`, `3^9 = 19,683` states). -/
def witnessNet18Depth : List (Nat × Nat) :=
  [(0, 6), (1, 10), (2, 15), (3, 5), (4, 9), (7, 16), (8, 13), (11, 17), (12, 14), (0, 12),
   (1, 4), (3, 11), (5, 17), (6, 14), (7, 8), (9, 10), (13, 16), (1, 13), (2, 7), (4, 16),
   (6, 9), (8, 11), (10, 15), (0, 1), (2, 3), (4, 12), (5, 13), (7, 9), (8, 10), (14, 15),
   (16, 17), (0, 2), (1, 11), (3, 4), (5, 7), (6, 16), (10, 12), (13, 14), (15, 17), (1, 8),
   (4, 10), (5, 6), (7, 13), (9, 16), (11, 12), (1, 3), (2, 5), (4, 7), (6, 8), (9, 11),
   (10, 13), (12, 15), (14, 16), (1, 2), (3, 5), (4, 6), (7, 9), (8, 10), (11, 13), (12, 14),
   (15, 16), (2, 3), (5, 8), (6, 7), (9, 12), (10, 11), (14, 15), (3, 4), (5, 6), (7, 8),
   (9, 10), (11, 12), (13, 14), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13)]

/-- Best-known size `n = 19` sorting network (`r01/baselines/networks/n19_s085_d12_026.json`;
size 85, depth 12; `p = 9`, `3^9 * 2 = 39,366` states). -/
def witnessNet19Size : List (Nat × Nat) :=
  [(0, 12), (1, 4), (2, 8), (3, 5), (6, 17), (7, 11), (9, 14), (10, 13), (15, 16), (0, 2),
   (1, 7), (3, 6), (4, 11), (5, 17), (8, 12), (10, 15), (13, 16), (14, 18), (3, 10), (4, 14),
   (5, 15), (6, 13), (7, 9), (11, 17), (16, 18), (0, 7), (1, 10), (4, 6), (9, 15), (11, 16),
   (12, 17), (13, 14), (0, 3), (2, 6), (5, 7), (8, 11), (12, 16), (1, 8), (2, 9), (3, 4),
   (6, 15), (7, 13), (10, 11), (12, 18), (1, 3), (2, 5), (6, 9), (7, 12), (8, 10), (11, 14),
   (17, 18), (0, 1), (2, 3), (4, 8), (6, 10), (9, 12), (14, 15), (16, 17), (1, 2), (5, 8),
   (6, 7), (9, 11), (10, 13), (14, 16), (15, 17), (3, 6), (4, 5), (7, 9), (8, 10), (11, 12),
   (13, 14), (15, 16), (3, 4), (5, 6), (7, 8), (9, 10), (11, 13), (12, 14), (2, 3), (4, 5),
   (6, 7), (8, 9), (10, 11), (12, 13), (14, 15)]

/-- Best-known depth `n = 19` sorting network (`r01/baselines/networks/n19_s087_d11_027.json`;
size 87, depth 11; `p = 9`, `3^9 * 2 = 39,366` states). -/
def witnessNet19Depth : List (Nat × Nat) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 10), (11, 12), (13, 14), (15, 16), (17, 18), (0, 2),
   (1, 3), (4, 6), (5, 7), (8, 9), (11, 13), (12, 14), (15, 17), (16, 18), (0, 4), (1, 5),
   (2, 6), (3, 7), (9, 10), (11, 15), (12, 16), (13, 17), (14, 18), (0, 11), (1, 8), (2, 13),
   (3, 17), (4, 10), (5, 6), (9, 16), (12, 15), (1, 2), (3, 13), (4, 12), (5, 14), (6, 16),
   (7, 10), (8, 15), (0, 1), (2, 11), (3, 9), (5, 12), (6, 15), (7, 13), (10, 18), (14, 17),
   (1, 4), (3, 8), (5, 11), (6, 9), (7, 12), (10, 13), (14, 15), (16, 17), (2, 4), (3, 5),
   (6, 7), (8, 11), (9, 12), (10, 14), (13, 15), (2, 3), (4, 5), (6, 8), (7, 9), (10, 11),
   (12, 14), (13, 16), (15, 17), (1, 2), (4, 6), (5, 8), (7, 10), (9, 11), (12, 13), (14, 16),
   (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16)]

/-- Best-known size `n = 20` sorting network (`r01/baselines/networks/n20_s091_d12_028.json`;
size 91, depth 12; `p = 10`, `3^10 = 59,049` states). -/
def witnessNet20Size : List (Nat × Nat) :=
  [(0, 3), (1, 7), (2, 5), (4, 8), (6, 9), (10, 13), (11, 15), (12, 18), (14, 17), (16, 19),
   (0, 14), (1, 11), (2, 16), (3, 17), (4, 12), (5, 19), (6, 10), (7, 15), (8, 18), (9, 13),
   (0, 4), (1, 2), (3, 8), (5, 7), (11, 16), (12, 14), (15, 19), (17, 18), (1, 6), (2, 12),
   (3, 5), (4, 11), (7, 17), (8, 15), (13, 18), (14, 16), (0, 1), (2, 6), (7, 10), (9, 12),
   (13, 17), (18, 19), (1, 6), (5, 9), (7, 11), (8, 12), (10, 14), (13, 18), (3, 5), (4, 7),
   (8, 10), (9, 11), (12, 15), (14, 16), (1, 3), (2, 4), (5, 7), (6, 10), (9, 13), (12, 14),
   (15, 17), (16, 18), (1, 2), (3, 4), (6, 7), (8, 9), (10, 11), (12, 13), (15, 16), (17, 18),
   (2, 3), (4, 6), (5, 8), (7, 9), (10, 12), (11, 14), (13, 15), (16, 17), (4, 5), (6, 8),
   (7, 10), (9, 12), (11, 13), (14, 15), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14),
   (15, 16)]

/-- Best-known depth `n = 20` sorting network (`r01/baselines/networks/n20_s093_d11_029.json`;
size 93, depth 11; `p = 10`, `3^10 = 59,049` states). -/
def witnessNet20Depth : List (Nat × Nat) :=
  [(0, 12), (1, 13), (2, 14), (3, 15), (4, 16), (5, 17), (6, 18), (7, 19), (8, 10), (9, 11),
   (0, 2), (1, 3), (4, 6), (5, 7), (8, 9), (10, 11), (12, 14), (13, 15), (16, 18), (17, 19),
   (0, 1), (2, 3), (4, 5), (6, 7), (12, 13), (14, 15), (16, 17), (18, 19), (0, 4), (1, 12),
   (2, 16), (3, 17), (5, 8), (6, 9), (7, 18), (10, 13), (11, 14), (15, 19), (1, 6), (3, 10),
   (4, 5), (7, 11), (8, 12), (9, 16), (13, 18), (14, 15), (0, 4), (2, 8), (3, 9), (6, 7),
   (10, 16), (11, 17), (12, 13), (15, 19), (1, 4), (3, 6), (5, 8), (7, 10), (9, 12), (11, 14),
   (13, 16), (15, 18), (2, 3), (4, 5), (6, 8), (7, 9), (10, 12), (11, 13), (14, 15), (16, 17),
   (2, 4), (3, 6), (5, 7), (8, 10), (9, 11), (12, 14), (13, 16), (15, 17), (1, 2), (3, 5),
   (6, 7), (8, 9), (10, 11), (12, 13), (14, 16), (17, 18), (3, 4), (5, 6), (7, 8), (9, 10),
   (11, 12), (13, 14), (15, 16)]

private theorem witnessNet18Size_check :
    checkBitSlicedLeading 18 witnessNet18Size = true := by decide +kernel
private theorem witnessNet18Depth_check :
    checkBitSlicedLeading 18 witnessNet18Depth = true := by decide +kernel
private theorem witnessNet19Size_check :
    checkBitSlicedLeading 19 witnessNet19Size = true := by decide +kernel
private theorem witnessNet19Depth_check :
    checkBitSlicedLeading 19 witnessNet19Depth = true := by decide +kernel
private theorem witnessNet20Size_check :
    checkBitSlicedLeading 20 witnessNet20Size = true := by decide +kernel
private theorem witnessNet20Depth_check :
    checkBitSlicedLeading 20 witnessNet20Depth = true := by decide +kernel

theorem pareto_upper_18_size : ParetoUpperBound 18 77 12 :=
  pareto_upper_of_checkLeading witnessNet18Size (by decide) witnessNet18Size_check
    (by decide) (by decide +kernel)

theorem pareto_upper_18_depth : ParetoUpperBound 18 78 11 :=
  pareto_upper_of_checkLeading witnessNet18Depth (by decide) witnessNet18Depth_check
    (by decide) (by decide +kernel)

theorem pareto_upper_19_size : ParetoUpperBound 19 85 12 :=
  pareto_upper_of_checkLeading witnessNet19Size (by decide) witnessNet19Size_check
    (by decide) (by decide +kernel)

theorem pareto_upper_19_depth : ParetoUpperBound 19 87 11 :=
  pareto_upper_of_checkLeading witnessNet19Depth (by decide) witnessNet19Depth_check
    (by decide) (by decide +kernel)

theorem pareto_upper_20_size : ParetoUpperBound 20 91 12 :=
  pareto_upper_of_checkLeading witnessNet20Size (by decide) witnessNet20Size_check
    (by decide) (by decide +kernel)

theorem pareto_upper_20_depth : ParetoUpperBound 20 93 11 :=
  pareto_upper_of_checkLeading witnessNet20Depth (by decide) witnessNet20Depth_check
    (by decide) (by decide +kernel)

theorem size_upper_18 : SizeUpperBound 18 77 := pareto_size_upper pareto_upper_18_size
theorem depth_upper_18 : DepthUpperBound 18 11 := pareto_depth_upper pareto_upper_18_depth
theorem size_upper_19 : SizeUpperBound 19 85 := pareto_size_upper pareto_upper_19_size
theorem depth_upper_19 : DepthUpperBound 19 11 := pareto_depth_upper pareto_upper_19_depth
theorem size_upper_20 : SizeUpperBound 20 91 := pareto_size_upper pareto_upper_20_size
theorem depth_upper_20 : DepthUpperBound 20 11 := pareto_depth_upper pareto_upper_20_depth

theorem witnessNet18Size_leading_states :
    (initWiresLeading 18 (splitLeading witnessNet18Size).1).2 = 19683 := by
  rw [initWiresLeading_width (isNetwork_of_check (by decide +kernel)) (splitLeading_pairwise _)]
  decide +kernel

theorem witnessNet18Depth_leading_states :
    (initWiresLeading 18 (splitLeading witnessNet18Depth).1).2 = 19683 := by
  rw [initWiresLeading_width (isNetwork_of_check (by decide +kernel)) (splitLeading_pairwise _)]
  decide +kernel

theorem witnessNet19Size_leading_states :
    (initWiresLeading 19 (splitLeading witnessNet19Size).1).2 = 39366 := by
  rw [initWiresLeading_width (isNetwork_of_check (by decide +kernel)) (splitLeading_pairwise _)]
  decide +kernel

theorem witnessNet19Depth_leading_states :
    (initWiresLeading 19 (splitLeading witnessNet19Depth).1).2 = 39366 := by
  rw [initWiresLeading_width (isNetwork_of_check (by decide +kernel)) (splitLeading_pairwise _)]
  decide +kernel

theorem witnessNet20Size_leading_states :
    (initWiresLeading 20 (splitLeading witnessNet20Size).1).2 = 59049 := by
  rw [initWiresLeading_width (isNetwork_of_check (by decide +kernel)) (splitLeading_pairwise _)]
  decide +kernel

theorem witnessNet20Depth_leading_states :
    (initWiresLeading 20 (splitLeading witnessNet20Depth).1).2 = 59049 := by
  rw [initWiresLeading_width (isNetwork_of_check (by decide +kernel)) (splitLeading_pairwise _)]
  decide +kernel

/-! ### 3. Monotonicity, `S(20) ≤ 91` / `D(20) ≤ 11` corollaries, and `n = 1..32` bounds -/

theorem size_lower_mono_bound {n L₁ L₂ : Nat} (hle : L₁ ≤ L₂) (h : SizeLowerBound n L₂) :
    SizeLowerBound n L₁ :=
  fun net hn hs => Nat.le_trans hle (h net hn hs)

theorem depth_lower_mono_bound {n D₁ D₂ : Nat} (hle : D₁ ≤ D₂) (h : DepthLowerBound n D₂) :
    DepthLowerBound n D₁ :=
  fun net hn hs => Nat.le_trans hle (h net hn hs)

theorem size_upper_mono_bound {n L₁ L₂ : Nat} (hle : L₁ ≤ L₂) (h : SizeUpperBound n L₁) :
    SizeUpperBound n L₂ :=
  let ⟨net, hn, hs, hl⟩ := h; ⟨net, hn, hs, Nat.le_trans hl hle⟩

theorem depth_upper_mono_bound {n D₁ D₂ : Nat} (hle : D₁ ≤ D₂) (h : DepthUpperBound n D₁) :
    DepthUpperBound n D₂ :=
  let ⟨net, hn, hs, hd⟩ := h; ⟨net, hn, hs, Nat.le_trans hd hle⟩

/-- Combined monotonicity properties of `SizeLowerBound`, `DepthLowerBound`,
`SizeUpperBound`, and `DepthUpperBound` in both wire count and bound value. -/
theorem bounds_monotonicity_bundle :
    (∀ {n m L}, n ≤ m → SizeLowerBound n L → SizeLowerBound m L) ∧
    (∀ {n m L}, n ≤ m → DepthLowerBound n L → DepthLowerBound m L) ∧
    (∀ {m n L}, m ≤ n → SizeUpperBound n L → SizeUpperBound m L) ∧
    (∀ {m n d}, m ≤ n → DepthUpperBound n d → DepthUpperBound m d) ∧
    (∀ {n L₁ L₂}, L₁ ≤ L₂ → SizeLowerBound n L₂ → SizeLowerBound n L₁) ∧
    (∀ {n D₁ D₂}, D₁ ≤ D₂ → DepthLowerBound n D₂ → DepthLowerBound n D₁) ∧
    (∀ {n L₁ L₂}, L₁ ≤ L₂ → SizeUpperBound n L₁ → SizeUpperBound n L₂) ∧
    (∀ {n D₁ D₂}, D₁ ≤ D₂ → DepthUpperBound n D₁ → DepthUpperBound n D₂) :=
  ⟨fun hnm h => size_lower_mono hnm h,
   fun hnm h => depth_lower_mono hnm h,
   fun hmn h => size_upper_mono hmn h,
   fun hmn h => depth_upper_mono hmn h,
   fun hle h => size_lower_mono_bound hle h,
   fun hle h => depth_lower_mono_bound hle h,
   fun hle h => size_upper_mono_bound hle h,
   fun hle h => depth_upper_mono_bound hle h⟩

/-- Lower-vs-upper consistency sanity bundle across all `n`. -/
theorem bounds_consistency_bundle :
    (∀ {n m L}, SizeLowerBound n m → SizeUpperBound n L → m ≤ L) ∧
    (∀ {n m L}, DepthLowerBound n m → DepthUpperBound n L → m ≤ L) :=
  ⟨fun hl hu => SizeLowerBound.le_of_upperBound hl hu,
   fun hl hu => DepthLowerBound.le_of_upperBound hl hu⟩

theorem depth_upper_18_to_20_of_20_le_11 (h20 : DepthUpperBound 20 11) :
    DepthUpperBound 18 11 ∧ DepthUpperBound 19 11 ∧ DepthUpperBound 20 11 :=
  ⟨depth_upper_of_20_le_11 h20 (by omega),
   depth_upper_of_20_le_11 h20 (by omega),
   h20⟩

theorem depth_upper_18_from_20 : DepthUpperBound 18 11 :=
  depth_upper_of_20_le_11 depth_upper_20 (by omega)

theorem depth_upper_19_from_20 : DepthUpperBound 19 11 :=
  depth_upper_of_20_le_11 depth_upper_20 (by omega)

theorem depth_upper_18_to_20 :
    DepthUpperBound 18 11 ∧ DepthUpperBound 19 11 ∧ DepthUpperBound 20 11 :=
  depth_upper_18_to_20_of_20_le_11 depth_upper_20

theorem depth_upper_le_20_uncond {m : Nat} (hm : m ≤ 20) : DepthUpperBound m 11 :=
  depth_upper_of_20_le_11 depth_upper_20 hm

theorem size_upper_19_from_20 (h20 : SizeUpperBound 20 91) : SizeUpperBound 19 86 :=
  size_upper_of_prune (n := 20) (L := 91) (k := 4) (by omega) (by decide) h20

theorem size_upper_18_from_20 (h20 : SizeUpperBound 20 91) : SizeUpperBound 18 81 :=
  size_upper_of_prune (n := 19) (L := 86) (k := 4) (by omega) (by decide)
    (size_upper_19_from_20 h20)

theorem pareto_upper_19_depth_from_20 : ParetoUpperBound 19 88 11 :=
  pareto_of_prune (n := 20) (s := 93) (d := 11) (k := 4) (by omega) (by decide)
    pareto_upper_20_depth

theorem pareto_upper_18_depth_from_20 : ParetoUpperBound 18 83 11 :=
  pareto_of_prune (n := 19) (s := 88) (d := 11) (k := 4) (by omega) (by decide)
    pareto_upper_19_depth_from_20

theorem conditional_exact_S18_of_lb77 (h : SizeLowerBound 18 77) :
    SizeLowerBound 18 77 ∧ SizeUpperBound 18 77 :=
  ⟨h, size_upper_18⟩

theorem conditional_exact_S19_of_lb85 (h : SizeLowerBound 19 85) :
    SizeLowerBound 19 85 ∧ SizeUpperBound 19 85 :=
  ⟨h, size_upper_19⟩

theorem conditional_exact_S20_of_lb91 (h : SizeLowerBound 20 91) :
    SizeLowerBound 20 91 ∧ SizeUpperBound 20 91 :=
  ⟨h, size_upper_20⟩

theorem conditional_exact_D18_to_D20_of_lb11 (h18 : DepthLowerBound 18 11) :
    (DepthLowerBound 18 11 ∧ DepthUpperBound 18 11) ∧
    (DepthLowerBound 19 11 ∧ DepthUpperBound 19 11) ∧
    (DepthLowerBound 20 11 ∧ DepthUpperBound 20 11) :=
  ⟨⟨h18, depth_upper_18⟩,
   ⟨depth_lower_mono (by omega) h18, depth_upper_19⟩,
   ⟨depth_lower_mono (by omega) h18, depth_upper_20⟩⟩

/-! #### Unconditional `S(n)` lower bounds through `n = 32` and `D(n)` through `n = 33` -/

theorem size_lower_18_60 : SizeLowerBound 18 60 := size_lower_ge_16_uncond (m := 18) (by omega)
theorem size_lower_19_65 : SizeLowerBound 19 65 := size_lower_ge_16_uncond (m := 19) (by omega)
theorem size_lower_20_70 : SizeLowerBound 20 70 := size_lower_ge_16_uncond (m := 20) (by omega)
theorem size_lower_21_75 : SizeLowerBound 21 75 := size_lower_ge_16_uncond (m := 21) (by omega)
theorem size_lower_22_80 : SizeLowerBound 22 80 := size_lower_ge_16_uncond (m := 22) (by omega)
theorem size_lower_23_85 : SizeLowerBound 23 85 := size_lower_ge_16_uncond (m := 23) (by omega)
theorem size_lower_24_90 : SizeLowerBound 24 90 := size_lower_ge_16_uncond (m := 24) (by omega)
theorem size_lower_25_95 : SizeLowerBound 25 95 := size_lower_ge_16_uncond (m := 25) (by omega)
theorem size_lower_26_100 : SizeLowerBound 26 100 := size_lower_ge_16_uncond (m := 26) (by omega)
theorem size_lower_27_105 : SizeLowerBound 27 105 := size_lower_ge_16_uncond (m := 27) (by omega)
theorem size_lower_28_110 : SizeLowerBound 28 110 := size_lower_ge_16_uncond (m := 28) (by omega)
theorem size_lower_29_115 : SizeLowerBound 29 115 := size_lower_ge_16_uncond (m := 29) (by omega)
theorem size_lower_30_120 : SizeLowerBound 30 120 := size_lower_ge_16_uncond (m := 30) (by omega)
theorem size_lower_31_125 : SizeLowerBound 31 125 := size_lower_ge_16_uncond (m := 31) (by omega)

theorem size_lower_ge_32_uncond {m : Nat} (hm : 32 ≤ m) :
    SizeLowerBound m (130 + 6 * (m - 32)) :=
  size_lower_lift_const size_lower_32_130 (k := 5) (by decide) hm

theorem depth_lower_18_uncond_7 : DepthLowerBound 18 7 :=
  depth_lower_mono (by omega) depth_lower_17_uncond_7
theorem depth_lower_19_uncond_7 : DepthLowerBound 19 7 :=
  depth_lower_mono (by omega) depth_lower_17_uncond_7
theorem depth_lower_20_uncond_7 : DepthLowerBound 20 7 :=
  depth_lower_mono (by omega) depth_lower_17_uncond_7
theorem depth_lower_32_uncond_8 : DepthLowerBound 32 8 :=
  depth_lower_mono (by omega) depth_lower_21_uncond_8

theorem not_size_upper_32_129 : ¬ SizeUpperBound 32 129 :=
  not_size_upper_of_lower (Nat.le_refl 32) size_lower_32_130

theorem not_depth_upper_33_8 : ¬ DepthUpperBound 33 8 :=
  not_depth_upper_of_lower (Nat.le_refl 33) depth_lower_33_uncond_9

/-- Unconditional Van Voorhis size lower bounds for every `n = 17..32`. -/
theorem size_lower_17_to_32_uncond :
    SizeLowerBound 17 55 ∧
    SizeLowerBound 18 60 ∧
    SizeLowerBound 19 65 ∧
    SizeLowerBound 20 70 ∧
    SizeLowerBound 21 75 ∧
    SizeLowerBound 22 80 ∧
    SizeLowerBound 23 85 ∧
    SizeLowerBound 24 90 ∧
    SizeLowerBound 25 95 ∧
    SizeLowerBound 26 100 ∧
    SizeLowerBound 27 105 ∧
    SizeLowerBound 28 110 ∧
    SizeLowerBound 29 115 ∧
    SizeLowerBound 30 120 ∧
    SizeLowerBound 31 125 ∧
    SizeLowerBound 32 130 :=
  ⟨size_lower_17_55, size_lower_18_60, size_lower_19_65, size_lower_20_70,
   size_lower_21_75, size_lower_22_80, size_lower_23_85, size_lower_24_90,
   size_lower_25_95, size_lower_26_100, size_lower_27_105, size_lower_28_110,
   size_lower_29_115, size_lower_30_120, size_lower_31_125, size_lower_32_130⟩

/-- Unconditional size and depth lower-bound milestones through `n = 32, 33`. -/
theorem uncond_bounds_through_32_33 :
    (∀ {m}, 16 ≤ m → SizeLowerBound m (50 + 5 * (m - 16))) ∧
    (∀ {m}, 32 ≤ m → SizeLowerBound m (130 + 6 * (m - 32))) ∧
    SizeLowerBound 32 130 ∧
    SizeLowerBound 33 136 ∧
    DepthLowerBound 17 7 ∧
    DepthLowerBound 21 8 ∧
    DepthLowerBound 32 8 ∧
    DepthLowerBound 33 9 :=
  ⟨fun hm => size_lower_ge_16_uncond hm,
   fun hm => size_lower_ge_32_uncond hm,
   size_lower_32_130, size_lower_33_136,
   depth_lower_17_uncond_7, depth_lower_21_uncond_8,
   depth_lower_32_uncond_8, depth_lower_33_uncond_9⟩

/-! ### 4. Grand `n = 1..20` and full-campaign summary bundles -/

/-- All 15 kernel-checked concrete Pareto `(size, depth)` witnesses for `n = 14..20`. -/
theorem grand_pareto_14_to_20 :
    ParetoUpperBound 14 51 10 ∧ ParetoUpperBound 14 52 9 ∧
    ParetoUpperBound 15 56 10 ∧ ParetoUpperBound 15 57 9 ∧
    ParetoUpperBound 16 60 10 ∧ ParetoUpperBound 16 61 9 ∧
    ParetoUpperBound 17 71 12 ∧ ParetoUpperBound 17 72 11 ∧ ParetoUpperBound 17 74 10 ∧
    ParetoUpperBound 18 77 12 ∧ ParetoUpperBound 18 78 11 ∧
    ParetoUpperBound 19 85 12 ∧ ParetoUpperBound 19 87 11 ∧
    ParetoUpperBound 20 91 12 ∧ ParetoUpperBound 20 93 11 :=
  ⟨pareto_upper_14_size, pareto_upper_14_depth,
   pareto_upper_15_size, pareto_upper_15_depth,
   pareto_upper_16_size, pareto_upper_16_depth,
   pareto_upper_17_size, pareto_upper_17_mid, pareto_upper_17_depth,
   pareto_upper_18_size, pareto_upper_18_depth,
   pareto_upper_19_size, pareto_upper_19_depth,
   pareto_upper_20_size, pareto_upper_20_depth⟩

/-- Complete kernel-checked size and depth upper-bound bundle for `n = 1..20`. -/
theorem grand_upper_bounds_1_to_20 :
    (SizeUpperBound 1 0 ∧ DepthUpperBound 1 0) ∧
    (SizeUpperBound 2 1 ∧ DepthUpperBound 2 1) ∧
    (SizeUpperBound 3 3 ∧ DepthUpperBound 3 3) ∧
    (SizeUpperBound 4 5 ∧ DepthUpperBound 4 3) ∧
    (SizeUpperBound 5 9 ∧ DepthUpperBound 5 5) ∧
    (SizeUpperBound 6 12 ∧ DepthUpperBound 6 5) ∧
    (SizeUpperBound 7 16 ∧ DepthUpperBound 7 6) ∧
    (SizeUpperBound 8 19 ∧ DepthUpperBound 8 6) ∧
    (SizeUpperBound 9 25 ∧ DepthUpperBound 9 7) ∧
    (SizeUpperBound 10 29 ∧ DepthUpperBound 10 7) ∧
    (SizeUpperBound 11 35 ∧ DepthUpperBound 11 8) ∧
    (SizeUpperBound 12 39 ∧ DepthUpperBound 12 8) ∧
    (SizeUpperBound 13 45 ∧ DepthUpperBound 13 9) ∧
    (SizeUpperBound 14 51 ∧ DepthUpperBound 14 9) ∧
    (SizeUpperBound 15 56 ∧ DepthUpperBound 15 9) ∧
    (SizeUpperBound 16 60 ∧ DepthUpperBound 16 9) ∧
    (SizeUpperBound 17 71 ∧ DepthUpperBound 17 10) ∧
    (SizeUpperBound 18 77 ∧ DepthUpperBound 18 11) ∧
    (SizeUpperBound 19 85 ∧ DepthUpperBound 19 11) ∧
    (SizeUpperBound 20 91 ∧ DepthUpperBound 20 11) :=
  ⟨⟨size_upper_1, depth_upper_1⟩, ⟨size_upper_2, depth_upper_2⟩,
   ⟨size_upper_3, depth_upper_3⟩, ⟨size_upper_4, depth_upper_4⟩,
   ⟨size_upper_5, depth_upper_5⟩, ⟨size_upper_6, depth_upper_6⟩,
   ⟨size_upper_7, depth_upper_7⟩, ⟨size_upper_8, depth_upper_8⟩,
   ⟨size_upper_9, depth_upper_9⟩, ⟨size_upper_10, depth_upper_10⟩,
   ⟨size_upper_11, depth_upper_11⟩, ⟨size_upper_12, depth_upper_12⟩,
   ⟨size_upper_13, depth_upper_13⟩, ⟨size_upper_14, depth_upper_14⟩,
   ⟨size_upper_15, depth_upper_15⟩, ⟨size_upper_16, depth_upper_16⟩,
   ⟨size_upper_17, depth_upper_17⟩, ⟨size_upper_18, depth_upper_18⟩,
   ⟨size_upper_19, depth_upper_19⟩, ⟨size_upper_20, depth_upper_20⟩⟩

/-- Complete unconditional two-sided summary bundle for `n = 1..20`. -/
theorem grand_bounds_1_to_20 :
    (SizeLowerBound 1 0 ∧ SizeUpperBound 1 0) ∧
    (SizeLowerBound 2 1 ∧ SizeUpperBound 2 1) ∧
    (SizeLowerBound 3 3 ∧ SizeUpperBound 3 3) ∧
    (SizeLowerBound 4 5 ∧ SizeUpperBound 4 5) ∧
    (SizeLowerBound 5 9 ∧ SizeUpperBound 5 9) ∧
    (SizeLowerBound 6 12 ∧ SizeUpperBound 6 12) ∧
    (SizeLowerBound 7 15 ∧ SizeUpperBound 7 16) ∧
    (SizeLowerBound 8 18 ∧ SizeUpperBound 8 19) ∧
    (SizeLowerBound 9 22 ∧ SizeUpperBound 9 25) ∧
    (SizeLowerBound 10 26 ∧ SizeUpperBound 10 29) ∧
    (SizeLowerBound 11 30 ∧ SizeUpperBound 11 35) ∧
    (SizeLowerBound 12 34 ∧ SizeUpperBound 12 39) ∧
    (SizeLowerBound 13 38 ∧ SizeUpperBound 13 45) ∧
    (SizeLowerBound 14 42 ∧ SizeUpperBound 14 51) ∧
    (SizeLowerBound 15 46 ∧ SizeUpperBound 15 56) ∧
    (SizeLowerBound 16 50 ∧ SizeUpperBound 16 60) ∧
    (SizeLowerBound 17 55 ∧ SizeUpperBound 17 71) ∧
    (SizeLowerBound 18 60 ∧ SizeUpperBound 18 77) ∧
    (SizeLowerBound 19 65 ∧ SizeUpperBound 19 85) ∧
    (SizeLowerBound 20 70 ∧ SizeUpperBound 20 91) ∧
    (DepthLowerBound 1 0 ∧ DepthUpperBound 1 0) ∧
    (DepthLowerBound 2 1 ∧ DepthUpperBound 2 1) ∧
    (DepthLowerBound 3 3 ∧ DepthUpperBound 3 3) ∧
    (DepthLowerBound 4 3 ∧ DepthUpperBound 4 3) ∧
    (DepthLowerBound 5 5 ∧ DepthUpperBound 5 5) ∧
    (DepthLowerBound 6 5 ∧ DepthUpperBound 6 5) ∧
    (DepthLowerBound 7 5 ∧ DepthUpperBound 7 6) ∧
    (DepthLowerBound 8 5 ∧ DepthUpperBound 8 6) ∧
    (DepthLowerBound 9 6 ∧ DepthUpperBound 9 7) ∧
    (DepthLowerBound 10 6 ∧ DepthUpperBound 10 7) ∧
    (DepthLowerBound 11 6 ∧ DepthUpperBound 11 8) ∧
    (DepthLowerBound 12 6 ∧ DepthUpperBound 12 8) ∧
    (DepthLowerBound 13 7 ∧ DepthUpperBound 13 9) ∧
    (DepthLowerBound 14 7 ∧ DepthUpperBound 14 9) ∧
    (DepthLowerBound 15 7 ∧ DepthUpperBound 15 9) ∧
    (DepthLowerBound 16 7 ∧ DepthUpperBound 16 9) ∧
    (DepthLowerBound 17 7 ∧ DepthUpperBound 17 10) ∧
    (DepthLowerBound 18 7 ∧ DepthUpperBound 18 11) ∧
    (DepthLowerBound 19 7 ∧ DepthUpperBound 19 11) ∧
    (DepthLowerBound 20 7 ∧ DepthUpperBound 20 11) :=
  ⟨⟨size_lower_1, size_upper_1⟩, ⟨size_lower_2, size_upper_2⟩,
   ⟨size_lower_3, size_upper_3⟩, ⟨size_lower_4, size_upper_4⟩,
   ⟨size_lower_5_exact, size_upper_5⟩, ⟨size_lower_6_exact_12, size_upper_6⟩,
   ⟨size_lower_7_15, size_upper_7⟩, ⟨size_lower_8_18, size_upper_8⟩,
   ⟨size_lower_9_22, size_upper_9⟩, ⟨size_lower_10_26, size_upper_10⟩,
   ⟨size_lower_11_30, size_upper_11⟩, ⟨size_lower_12_34, size_upper_12⟩,
   ⟨size_lower_13_38, size_upper_13⟩, ⟨size_lower_14_42, size_upper_14⟩,
   ⟨size_lower_15_46, size_upper_15⟩, ⟨size_lower_16_50, size_upper_16⟩,
   ⟨size_lower_17_55, size_upper_17⟩, ⟨size_lower_18_60, size_upper_18⟩,
   ⟨size_lower_19_65, size_upper_19⟩, ⟨size_lower_20_70, size_upper_20⟩,
   ⟨depth_lower_1, depth_upper_1⟩, ⟨depth_lower_2, depth_upper_2⟩,
   ⟨depth_lower_3, depth_upper_3⟩, ⟨depth_lower_4, depth_upper_4⟩,
   ⟨depth_lower_5_exact, depth_upper_5⟩, ⟨depth_lower_6_exact, depth_upper_6⟩,
   ⟨depth_lower_7_5, depth_upper_7⟩, ⟨depth_lower_8_5, depth_upper_8⟩,
   ⟨depth_lower_9_6, depth_upper_9⟩, ⟨depth_lower_10_6, depth_upper_10⟩,
   ⟨depth_lower_11_6, depth_upper_11⟩, ⟨depth_lower_12_6, depth_upper_12⟩,
   ⟨depth_lower_13_7, depth_upper_13⟩, ⟨depth_lower_14_7, depth_upper_14⟩,
   ⟨depth_lower_15_7, depth_upper_15⟩, ⟨depth_lower_16_7, depth_upper_16⟩,
   ⟨depth_lower_17_uncond_7, depth_upper_17⟩, ⟨depth_lower_18_uncond_7, depth_upper_18⟩,
   ⟨depth_lower_19_uncond_7, depth_upper_19⟩, ⟨depth_lower_20_uncond_7, depth_upper_20⟩⟩

/-- Grand campaign summary theorem combining exact `S(1..6)` / `D(1..6)`, kernel-checked
`S(1..20)` / `D(1..20)` upper bounds, `D(n) ≥ ceilLog2 n`, the Van Voorhis step, mandatory
adjacent comparators, `missingAdj` pruning, mirror closure, window replacement, permutation
subsumption, disjoint-component Cartesian-product exactness, sorted-output stripping, and
unconditional lower bounds `S(32) ≥ 130` and `D(33) ≥ 9`. -/
theorem grand_campaign_summary :
    ((SizeLowerBound 1 0 ∧ SizeUpperBound 1 0) ∧
     (SizeLowerBound 2 1 ∧ SizeUpperBound 2 1) ∧
     (SizeLowerBound 3 3 ∧ SizeUpperBound 3 3) ∧
     (SizeLowerBound 4 5 ∧ SizeUpperBound 4 5) ∧
     (SizeLowerBound 5 9 ∧ SizeUpperBound 5 9) ∧
     (SizeLowerBound 6 12 ∧ SizeUpperBound 6 12) ∧
     (DepthLowerBound 1 0 ∧ DepthUpperBound 1 0) ∧
     (DepthLowerBound 2 1 ∧ DepthUpperBound 2 1) ∧
     (DepthLowerBound 3 3 ∧ DepthUpperBound 3 3) ∧
     (DepthLowerBound 4 3 ∧ DepthUpperBound 4 3) ∧
     (DepthLowerBound 5 5 ∧ DepthUpperBound 5 5) ∧
     (DepthLowerBound 6 5 ∧ DepthUpperBound 6 5)) ∧
    ((SizeUpperBound 1 0 ∧ DepthUpperBound 1 0) ∧
     (SizeUpperBound 2 1 ∧ DepthUpperBound 2 1) ∧
     (SizeUpperBound 3 3 ∧ DepthUpperBound 3 3) ∧
     (SizeUpperBound 4 5 ∧ DepthUpperBound 4 3) ∧
     (SizeUpperBound 5 9 ∧ DepthUpperBound 5 5) ∧
     (SizeUpperBound 6 12 ∧ DepthUpperBound 6 5) ∧
     (SizeUpperBound 7 16 ∧ DepthUpperBound 7 6) ∧
     (SizeUpperBound 8 19 ∧ DepthUpperBound 8 6) ∧
     (SizeUpperBound 9 25 ∧ DepthUpperBound 9 7) ∧
     (SizeUpperBound 10 29 ∧ DepthUpperBound 10 7) ∧
     (SizeUpperBound 11 35 ∧ DepthUpperBound 11 8) ∧
     (SizeUpperBound 12 39 ∧ DepthUpperBound 12 8) ∧
     (SizeUpperBound 13 45 ∧ DepthUpperBound 13 9) ∧
     (SizeUpperBound 14 51 ∧ DepthUpperBound 14 9) ∧
     (SizeUpperBound 15 56 ∧ DepthUpperBound 15 9) ∧
     (SizeUpperBound 16 60 ∧ DepthUpperBound 16 9) ∧
     (SizeUpperBound 17 71 ∧ DepthUpperBound 17 10) ∧
     (SizeUpperBound 18 77 ∧ DepthUpperBound 18 11) ∧
     (SizeUpperBound 19 85 ∧ DepthUpperBound 19 11) ∧
     (SizeUpperBound 20 91 ∧ DepthUpperBound 20 11)) ∧
    (∀ n ≥ 1, DepthLowerBound n (ceilLog2 n)) ∧
    (∀ {n L k : Nat}, SizeLowerBound n L → 2 ^ k < n + 1 →
      SizeLowerBound (n + 1) (L + k + 1)) ∧
    (∀ {n k : Nat} {net : List (Nat × Nat)}, IsNetwork n net → Sorts n net → k + 1 < n →
      (k, k + 1) ∈ net ∨ (k + 1, k) ∈ net) ∧
    (∀ {n : Nat} {pref suf : List (Nat × Nat)},
      IsNetwork n (pref ++ suf) → Sorts n (pref ++ suf) →
        (missingAdj n pref).length ≤ suf.length) ∧
    (∀ {n : Nat} {S : (Nat → Bool) → Prop} {net : List (Nat × Nat)},
      IsNetwork n net → IsMirrorSym n net →
        (SortsOn n (mirrorClosure n S) net ↔ SortsOn n S net)) ∧
    (∀ {n : Nat} {A M' D : List (Nat × Nat)},
      IsNetwork n M' → IsNetwork n D →
        (Sorts n (A ++ M' ++ D) ↔
          ∀ y : Nat → Bool, OutputSet n A y → IsSortedOn n (run D (run M' (boolToNatVec y))))) ∧
    (∀ {n : Nat} {P₁ P₂ S : List (Nat × Nat)} {π : Nat → Nat},
      IsNetwork n P₁ → IsNetwork n S → SubsumedBy n P₁ P₂ π → Sorts n (P₂ ++ S) →
        Sorts n (P₁ ++ permSuffix π S)) ∧
    (∀ {n : Nat} {mask : Nat → Bool} {P₁ P₂ S : List (Nat × Nat)},
      SupportedOn mask P₁ → DisjointFrom mask P₂ → IsNetwork n S →
        (Sorts n ((P₁ ++ P₂) ++ S) ↔
          ∀ y₁ y₂ : Nat → Bool, OutputSet n P₁ y₁ → OutputSet n P₂ y₂ →
            IsSortedOn n (run S (boolToNatVec (splice mask y₁ y₂))))) ∧
    (∀ {n : Nat} {mask : Nat → Bool} {P S : List (Nat × Nat)},
      RespectsMask mask P → IsNetwork n S →
        (Sorts n (P ++ S) ↔
          ∀ y₁ y₂ : Nat → Bool,
            OutputSet n (filterMask mask P) y₁ → OutputSet n (filterNotMask mask P) y₂ →
              IsSortedOn n (run S (boolToNatVec (splice mask y₁ y₂))))) ∧
    (∀ {n : Nat} {P S : List (Nat × Nat)},
      IsNetwork n S → (Sorts n (P ++ S) ↔ SortsOn n (UnsortedOutputSet n P) S)) ∧
    (SizeLowerBound 32 130 ∧ SizeLowerBound 33 136 ∧ DepthLowerBound 33 9) :=
  ⟨exact_S1_to_S6_and_D1_to_D6,
   grand_upper_bounds_1_to_20,
   depth_lower_ceilLog2,
   fun h hk => size_lower_step h hk,
   fun hn hs hk => exists_adj_of_sorts hn hs hk,
   fun hn hs => suffix_length_ge_missingAdj hn hs,
   fun hn hsym => sortsOn_mirrorClosure_iff hn hsym,
   fun hM' hD => window_replace_sorts_iff hM' hD,
   fun hP₁ hS hsub hsort => permSuffix_sorts hP₁ hS hsub hsort,
   fun h₁ h₂ hS => sorts_disjoint_append_iff h₁ h₂ hS,
   fun hP hS => sorts_respectsMask_iff hP hS,
   fun hS => sorts_iff_sortsOn_unsortedOutputSet hS,
   ⟨size_lower_32_130, size_lower_33_136, depth_lower_33_uncond_9⟩⟩

end LeapsInBounds.SortingNetwork
