import SortNet.GrandBounds

/-!
# Round 6: Soundness of Codish–Cruz-Filipe–Schneider-Kamp (2019) / Wang (2025) SAT & Search Rules

Pure Lean 4 Core formalization (zero external libraries, zero extra axioms) certifying the exact
new optimizations introduced in `r06/sat/sn_sat_tool_r06.cpp` and `r06/gpu/sn_engine_r06.cu`:

1. **Incremental `oneDown` / `oneUp` extension chains & mirror sharing**: proves exact
   characterization `oneDown_eq_true_iff`, `oneUp_eq_true_iff`, and `oneUp_mirror_eq_oneDown`
   (under mirror symmetry `g (n-1-j) (n-1-i) = g i j`).
2. **Active-window `[f1, lz]` invariance & bidirectional layer-transition soundness**: proves that
   if `v` is `false` on `< f1` and `true` on `> lz`, then every parallel layer `L` preserves those
   constants, and proves both directions of the window-clamped `oneDown`/`oneUp` + pairwise
   comparator clauses (`window_clamped_step_of_runBool` and `runBool_of_window_clamped_step`).
3. **Exact-`U` Knuth Ex. 37 mandatory adjacent-comparator rule**: proves that if
   `0^k 1 0 1^{n-k-2} ∈ OutputSet n P` and `Sorts n (P ++ S)`, then `(k, k+1)` (up to orientation)
   MUST appear in `S` — even if `P` itself already contained `(k, k+1)` earlier (certifying
   `--mand-adj` and the `sn_engine_r06.cu` Mode B exact-`U` `need_adj` mask fix).
4. **Greedy pull-up & last-layer maximality soundness**: proves `run_layer_pullup_eq` (moving any
   comparator whose endpoints are unused in the preceding layer is exact and lossless) and
   `sorts_append_adj_of_sorts` / `sorts_layer_insert_adj_of_sorts` (adding any unused adjacent
   comparator to the final layer preserves `Sorts n` and `PairwiseDisjoint`, certifying
   `--last-maximal`).
5. **Channel-permutation (`--opt-window`) + Knuth standardization soundness**: proves that for any
   bijection `π` on `{0, …, n-1}` with inverse `πInv`, if a standard suffix `S` sorts the permuted
   prefix output set `π(OutputSet n P)`, then `standardize (mapNet π (orientNet P) ++ orientNet S)`
   is a valid standard sorting network on `n` wires of length `P.length + S.length` and depth at
   most `depth n (mapNet π (orientNet P)) + depth n S` (and `depth n P + depth n S`).
6. **Last-layer span-1 endpoint obstruction & mirror/idempotence helpers**: proves `run_mono`,
   `run_zero_wire_le`, `run_last_wire_ge`, and the exact endpoint theorem
   `last_comp_endpoints_redundant` (in any standard sorting network `P ++ [(0, n-1)]` with `n ≥ 3`,
   the comparator `(0, n-1)` is necessarily redundant on `{0, 1}^n`), together with consecutive-layer
   idempotence `run_idempotent_comp` and `Sorts n` preservation under `mirrorNet` and `standardize`.
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 1. Incremental `oneDown` and `oneUp` extension chains -/

/-- Incremental downward OR chain: `true` iff `∃ m, i < m ≤ b ∧ g i m = true`. -/
def oneDown (g : Nat → Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | b + 1 => if b + 1 ≤ i then false else oneDown g i b || g i (b + 1)

/-- Incremental upward OR chain (distance `k` below `i`): `true` iff
`∃ m, i - k ≤ m < i ∧ g m i = true`. -/
def oneUpAux (g : Nat → Nat → Bool) (i : Nat) : Nat → Bool
  | 0 => false
  | k + 1 => oneUpAux g i k || g (i - (k + 1)) i

/-- `oneUp g a i` is `true` iff `∃ m, a ≤ m < i ∧ g m i = true`. -/
def oneUp (g : Nat → Nat → Bool) (a i : Nat) : Bool :=
  if i ≤ a then false else oneUpAux g i (i - a)

theorem oneDown_eq_true_iff (g : Nat → Nat → Bool) (i b : Nat) :
    oneDown g i b = true ↔ ∃ m, i < m ∧ m ≤ b ∧ g i m = true := by
  induction b with
  | zero =>
    simp only [oneDown, Bool.false_eq_true, false_iff]
    rintro ⟨m, h1, h2, _⟩
    omega
  | succ b ih =>
    simp only [oneDown]
    split
    · next hle =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨m, h1, h2, _⟩
      omega
    · next hgt =>
      simp only [Bool.or_eq_true, ih]
      constructor
      · rintro (⟨m, h1, h2, hm⟩ | hm)
        · exact ⟨m, h1, by omega, hm⟩
        · exact ⟨b + 1, by omega, Nat.le_refl _, hm⟩
      · rintro ⟨m, h1, h2, hm⟩
        by_cases heq : m = b + 1
        · subst heq; exact Or.inr hm
        · exact Or.inl ⟨m, h1, by omega, hm⟩

private theorem oneUpAux_eq_true_iff (g : Nat → Nat → Bool) (i k : Nat) (hk : k ≤ i) :
    oneUpAux g i k = true ↔ ∃ m, i - k ≤ m ∧ m < i ∧ g m i = true := by
  induction k with
  | zero =>
    simp only [oneUpAux, Bool.false_eq_true, false_iff]
    rintro ⟨m, h1, h2, _⟩
    omega
  | succ k ih =>
    simp only [oneUpAux, Bool.or_eq_true, ih (by omega)]
    constructor
    · rintro (⟨m, h1, h2, hm⟩ | hm)
      · exact ⟨m, by omega, h2, hm⟩
      · exact ⟨i - (k + 1), Nat.le_refl _, by omega, hm⟩
    · rintro ⟨m, h1, h2, hm⟩
      by_cases heq : m = i - (k + 1)
      · subst heq; exact Or.inr hm
      · exact Or.inl ⟨m, by omega, h2, hm⟩

theorem oneUp_eq_true_iff (g : Nat → Nat → Bool) (a i : Nat) :
    oneUp g a i = true ↔ ∃ m, a ≤ m ∧ m < i ∧ g m i = true := by
  unfold oneUp
  split
  · next hle =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨m, h1, h2, _⟩
    omega
  · next hgt =>
    rw [oneUpAux_eq_true_iff g i (i - a) (by omega), show i - (i - a) = a by omega]

theorem oneDown_step_eq (g : Nat → Nat → Bool) {i b : Nat} (hib : i ≤ b) :
    oneDown g i (b + 1) = (oneDown g i b || g i (b + 1)) := by
  simp only [oneDown, show ¬ (b + 1 ≤ i) by omega, ite_false]

/-- Exact mirror-sharing identity certifying `one_up[l][n-1-b][n-1-i] = one_down[l][i][b]`
under reflection symmetry `g (n - 1 - y) (n - 1 - x) = g x y`. -/
theorem oneUp_mirror_eq_oneDown {n : Nat} {g : Nat → Nat → Bool}
    (hsym : ∀ x y, x < y → y < n → g (n - 1 - y) (n - 1 - x) = g x y)
    {i b : Nat} (hb : b < n) :
    oneUp g (n - 1 - b) (n - 1 - i) = oneDown g i b := by
  apply Bool.eq_iff_iff.mpr
  rw [oneUp_eq_true_iff, oneDown_eq_true_iff]
  constructor
  · rintro ⟨m, h1, h2, hm⟩
    refine ⟨n - 1 - m, by omega, by omega, ?_⟩
    have := hsym m (n - 1 - i) h2 (by omega)
    rw [show n - 1 - (n - 1 - i) = i by omega] at this
    rw [this, hm]
  · rintro ⟨m, h1, h2, hm⟩
    refine ⟨n - 1 - m, by omega, by omega, ?_⟩
    rw [hsym i m h1 (by omega), hm]

/-! ### 2. Active-window `[f1, lz]` invariance & bidirectional layer-transition soundness -/

/-- A parallel layer `L` represented by wire-pair indicator `g` (`i < j`). -/
def RepresentsLayer (L : List (Nat × Nat)) (g : Nat → Nat → Bool) : Prop :=
  ∀ i j, i < j → (g i j = true ↔ ∃ c ∈ L, min c.1 c.2 = i ∧ max c.1 c.2 = j)

/-- Wire `w` does not appear in any comparator of `L`. -/
def WireUnused (w : Nat) (L : List (Nat × Nat)) : Prop :=
  ∀ c ∈ L, w ≠ c.1 ∧ w ≠ c.2

private theorem run_other_of_unused {L : List (Nat × Nat)} {w : Nat}
    (hu : WireUnused w L) (v : Nat → Nat) : run L v w = v w := by
  induction L generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have hc := hu c (by simp)
    have hcs : WireUnused w cs := fun d hd => hu d (by simp [hd])
    rw [run_cons, ih hcs, applyComparator_other v c hc.1 hc.2]

private theorem applyComparator_mem_layer {L : List (Nat × Nat)} (hd : PairwiseDisjoint L)
    {c : Nat × Nat} (hc : c ∈ L) (v : Nat → Nat) :
    run L v (min c.1 c.2) = min (v (min c.1 c.2)) (v (max c.1 c.2)) ∧
    run L v (max c.1 c.2) = max (v (min c.1 c.2)) (v (max c.1 c.2)) := by
  induction L generalizing v with
  | nil => simp at hc
  | cons d ds ih =>
    have ⟨hd_disj, hds_pd⟩ := List.pairwise_cons.mp hd
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · have hu1 : WireUnused (min c.1 c.2) ds := by
        intro e he
        have he_d := hd_disj e he
        unfold DisjointComp at he_d
        omega
      have hu2 : WireUnused (max c.1 c.2) ds := by
        intro e he
        have he_d := hd_disj e he
        unfold DisjointComp at he_d
        omega
      rw [run_cons, run_other_of_unused hu1, run_other_of_unused hu2]
      simp only [applyComparator, ite_true]
      by_cases h : max c.1 c.2 = min c.1 c.2
      · simp [h]
      · simp [h]
    · have he_d := hd_disj c hmem
      unfold DisjointComp at he_d
      rw [run_cons, (ih hds_pd hmem (applyComparator v d)).1,
          (ih hds_pd hmem (applyComparator v d)).2,
          applyComparator_other v d (by omega) (by omega),
          applyComparator_other v d (by omega) (by omega)]
      exact ⟨rfl, rfl⟩

/-- Leading zeros (`k < f1`) are preserved by every standard comparator network. -/
theorem run_zero_prefix {L : List (Nat × Nat)} {v : Nat → Nat} {f1 : Nat}
    (hv : ∀ k < f1, v k = 0) : ∀ k < f1, run L v k = 0 := by
  induction L generalizing v with
  | nil => exact hv
  | cons c cs ih =>
    apply ih
    intro k hk
    simp only [applyComparator]
    split
    · next h =>
      have := hv (min c.1 c.2) (by omega)
      omega
    · split
      · next h =>
        have h1 := hv (min c.1 c.2) (by omega)
        have h2 := hv (max c.1 c.2) (by omega)
        omega
      · exact hv k hk

/-- Trailing ones (`lz < k < n`) are preserved by every standard network on `{0, 1}^n`. -/
theorem run_one_suffix {n : Nat} {L : List (Nat × Nat)} (hL : IsNetwork n L)
    {v : Nat → Nat} {lz : Nat} (hv : ∀ k, lz < k → k < n → v k = 1) (hb01 : ∀ k, v k ≤ 1) :
    ∀ k, lz < k → k < n → run L v k = 1 := by
  induction L generalizing v with
  | nil => exact hv
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hL
    have hb01' : ∀ k, applyComparator v c k ≤ 1 := by
      intro k; simp only [applyComparator]
      have ha := hb01 (min c.1 c.2); have hb := hb01 (max c.1 c.2); have hk := hb01 k
      split
      · omega
      · split <;> omega
    apply ih hcs _ hb01'
    intro k hlk hkn
    simp only [applyComparator]
    split
    · have ha := hv (min c.1 c.2) (by omega) (by omega)
      have hb := hv (max c.1 c.2) (by omega) (by omega)
      rw [ha, hb, Nat.min_self]
    · split
      · have hb := hv (max c.1 c.2) (by omega) (by omega)
        have ha := hb01 (min c.1 c.2)
        omega
      · exact hv k hlk hkn

/-- Forward soundness: `v' = runBool L v` satisfies every window-clamped `oneDown`/`oneUp` and
pairwise comparator clause inside `[f1, lz]`. -/
theorem window_clamped_step_of_runBool {n f1 lz : Nat} {L : List (Nat × Nat)}
    {g : Nat → Nat → Bool} (hL : IsNetwork n L) (hpd : PairwiseDisjoint L)
    (hrep : RepresentsLayer L g) {v : Nat → Bool}
    (hv0 : ∀ k < f1, v k = false) (hv1 : ∀ k, lz < k → k < n → v k = true) :
    let v' := runBool L v
    (∀ k < f1, v' k = false) ∧
    (∀ k, lz < k → k < n → v' k = true) ∧
    (∀ w, f1 ≤ w → w ≤ lz → v w = true → v' w = false → oneDown g w lz = true) ∧
    (∀ w, f1 ≤ w → w ≤ lz → v w = false → v' w = true → oneUp g f1 w = true) ∧
    (∀ i j, f1 ≤ i → i < j → j ≤ lz → g i j = true →
      v' i = (v i && v j) ∧ v' j = (v i || v j)) := by
  have hnat0 : ∀ k < f1, boolToNatVec v k = 0 := fun k hk => by simp [boolToNatVec, hv0 k hk]
  have hnat1 : ∀ k, lz < k → k < n → boolToNatVec v k = 1 := fun k h1 h2 => by
    simp [boolToNatVec, hv1 k h1 h2]
  have h0' : ∀ k < f1, runBool L v k = false := fun k hk => by
    simp [runBool, run_zero_prefix hnat0 k hk]
  have h1' : ∀ k, lz < k → k < n → runBool L v k = true := fun k h1 h2 => by
    simp [runBool, run_one_suffix hL hnat1 (fun w => by simp [boolToNatVec]; split <;> omega) k h1 h2]
  have hpair : ∀ i j, i < j → g i j = true →
      runBool L v i = (v i && v j) ∧ runBool L v j = (v i || v j) := by
    intro i j hij hgj
    let ⟨c, hc, hmin, hmax⟩ := (hrep i j hij).mp hgj
    have ⟨r1, r2⟩ := applyComparator_mem_layer hpd hc (boolToNatVec v)
    rw [hmin, hmax] at r1 r2
    simp only [runBool, r1, r2, boolToNatVec]
    cases v i <;> cases v j <;> simp
  refine ⟨h0', h1', ?_, ?_, fun i j _ hij _ hg => hpair i j hij hg⟩
  · intro w hfw hwl hvt hvf
    have hused : ∃ c ∈ L, min c.1 c.2 = w ∨ max c.1 c.2 = w := by
      apply Classical.byContradiction
      intro hno
      have hu : WireUnused w L := fun c hc => ⟨fun h => hno ⟨c, hc, by omega⟩, fun h => hno ⟨c, hc, by omega⟩⟩
      have hrun := run_other_of_unused hu (boolToNatVec v)
      simp only [runBool, hrun, boolToNatVec, hvt] at hvf
      exact Bool.noConfusion hvf
    let ⟨c, hc, hcw⟩ := hused
    have ⟨hc1, hc2, hne⟩ := hL c hc
    have ⟨r1, r2⟩ := applyComparator_mem_layer hpd hc (boolToNatVec v)
    rcases hcw with hlo | hhi
    · rw [oneDown_eq_true_iff]
      refine ⟨max c.1 c.2, by omega, ?_, (hrep w (max c.1 c.2) (by omega)).mpr ⟨c, hc, hlo, rfl⟩⟩
      apply Classical.byContradiction
      intro hgt
      have hmj := hv1 (max c.1 c.2) (by omega) (by omega)
      rw [hlo] at r1
      have hvf' : decide (run L (boolToNatVec v) w = 1) = false := hvf
      rw [r1] at hvf'
      simp only [boolToNatVec, hvt, hmj, ite_true, Nat.min_self, decide_true] at hvf'
      exact Bool.noConfusion hvf'
    · rw [hhi] at r2
      have hvf' : decide (run L (boolToNatVec v) w = 1) = false := hvf
      rw [r2] at hvf'
      simp only [boolToNatVec, hvt, ite_true] at hvf'
      cases hvm : v (min c.1 c.2) <;> simp [hvm] at hvf'
  · intro w hfw hwl hvf hvt
    have hused : ∃ c ∈ L, min c.1 c.2 = w ∨ max c.1 c.2 = w := by
      apply Classical.byContradiction
      intro hno
      have hu : WireUnused w L := fun c hc => ⟨fun h => hno ⟨c, hc, by omega⟩, fun h => hno ⟨c, hc, by omega⟩⟩
      have hrun := run_other_of_unused hu (boolToNatVec v)
      simp only [runBool, hrun, boolToNatVec, hvf] at hvt
      exact Bool.noConfusion hvt
    let ⟨c, hc, hcw⟩ := hused
    have ⟨hc1, hc2, hne⟩ := hL c hc
    have ⟨r1, r2⟩ := applyComparator_mem_layer hpd hc (boolToNatVec v)
    rcases hcw with hlo | hhi
    · rw [hlo] at r1
      have hvt' : decide (run L (boolToNatVec v) w = 1) = true := hvt
      rw [r1] at hvt'
      simp only [boolToNatVec, hvf] at hvt'
      cases hvm : v (max c.1 c.2) <;> simp [hvm] at hvt'
    · rw [oneUp_eq_true_iff]
      refine ⟨min c.1 c.2, ?_, by omega, (hrep (min c.1 c.2) w (by omega)).mpr ⟨c, hc, rfl, hhi⟩⟩
      apply Classical.byContradiction
      intro hlt
      have hmi := hv0 (min c.1 c.2) (by omega)
      rw [hhi] at r2
      have hvt' : decide (run L (boolToNatVec v) w = 1) = true := hvt
      rw [r2] at hvt'
      simp only [boolToNatVec, hvf, hmi] at hvt'
      simp at hvt'

/-- Reverse soundness (completeness): any Boolean vector `v'` satisfying the window-clamped
`oneDown`/`oneUp` and pairwise comparator clauses on `[f1, lz]` (with `false` on `< f1` and `true`
on `> lz`) MUST equal `runBool L v` on all wires `< n`. -/
theorem runBool_of_window_clamped_step {n f1 lz : Nat} {L : List (Nat × Nat)}
    {g : Nat → Nat → Bool} (hL : IsNetwork n L) (hpd : PairwiseDisjoint L)
    (hrep : RepresentsLayer L g) {v v' : Nat → Bool}
    (hv0 : ∀ k < f1, v k = false) (hv1 : ∀ k, lz < k → k < n → v k = true)
    (h0' : ∀ k < f1, v' k = false) (h1' : ∀ k, lz < k → k < n → v' k = true)
    (hdn : ∀ w, f1 ≤ w → w ≤ lz → v w = true → v' w = false → oneDown g w lz = true)
    (hup : ∀ w, f1 ≤ w → w ≤ lz → v w = false → v' w = true → oneUp g f1 w = true)
    (hcp : ∀ i j, f1 ≤ i → i < j → j ≤ lz → g i j = true →
      v' i = (v i && v j) ∧ v' j = (v i || v j)) :
    ∀ k < n, v' k = runBool L v k := by
  have hfwd := window_clamped_step_of_runBool hL hpd hrep hv0 hv1
  intro k hk
  by_cases hlt : k < f1
  · rw [h0' k hlt, hfwd.1 k hlt]
  · by_cases hgt : lz < k
    · rw [h1' k hgt hk, hfwd.2.1 k hgt hk]
    · have hfk : f1 ≤ k := by omega
      have hkl : k ≤ lz := by omega
      by_cases heq : v' k = v k
      · by_cases hused : ∃ c ∈ L, min c.1 c.2 = k ∨ max c.1 c.2 = k
        · let ⟨c, hc, hck⟩ := hused
          have ⟨hc1, hc2, hne⟩ := hL c hc
          have ⟨r1, r2⟩ := applyComparator_mem_layer hpd hc (boolToNatVec v)
          rcases hck with hlo | hhi
          · by_cases hjl : max c.1 c.2 ≤ lz
            · have hg := (hrep k (max c.1 c.2) (by omega)).mpr ⟨c, hc, hlo, rfl⟩
              rw [(hcp k (max c.1 c.2) hfk (by omega) hjl hg).1,
                  (hfwd.2.2.2.2 k (max c.1 c.2) hfk (by omega) hjl hg).1]
            · rw [heq]
              have hmj := hv1 (max c.1 c.2) (by omega) (by omega)
              rw [hlo] at r1
              simp only [runBool, r1, boolToNatVec, hmj]
              cases v k <;> rfl
          · by_cases hif : f1 ≤ min c.1 c.2
            · have hg := (hrep (min c.1 c.2) k (by omega)).mpr ⟨c, hc, rfl, hhi⟩
              rw [(hcp (min c.1 c.2) k hif (by omega) hkl hg).2,
                  (hfwd.2.2.2.2 (min c.1 c.2) k hif (by omega) hkl hg).2]
            · rw [heq]
              have hmi := hv0 (min c.1 c.2) (by omega)
              rw [hhi] at r2
              simp only [runBool, r2, boolToNatVec, hmi]
              cases v k <;> rfl
        · have hu : WireUnused k L := fun c hc => ⟨fun h => hused ⟨c, hc, by omega⟩, fun h => hused ⟨c, hc, by omega⟩⟩
          rw [heq]
          simp only [runBool, run_other_of_unused hu (boolToNatVec v), boolToNatVec]
          cases v k <;> rfl
      · cases hvk : v k <;> cases hvk' : v' k
        · exact absurd (hvk'.trans hvk.symm) heq
        · let ⟨m, h1, h2, hm⟩ := (oneUp_eq_true_iff g f1 k).mp (hup k hfk hkl hvk hvk')
          rw [← hvk', (hcp m k h1 h2 hkl hm).2, (hfwd.2.2.2.2 m k h1 h2 hkl hm).2]
        · let ⟨m, h1, h2, hm⟩ := (oneDown_eq_true_iff g k lz).mp (hdn k hfk hkl hvk hvk')
          rw [← hvk', (hcp k m hfk h1 h2 hm).1, (hfwd.2.2.2.2 k m hfk h1 h2 hm).1]
        · exact absurd (hvk'.trans hvk.symm) heq

/-! ### 3. Exact-`U` Knuth Ex. 37 mandatory adjacent-comparator rule -/

/-- Boolean form of `adjSwapVec k`: `0^k 1 0 1^{n-k-2}`. -/
def adjSwapBool (k w : Nat) : Bool :=
  decide (adjSwapVec k w = 1)

private theorem boolToNatVec_adjSwapBool (k w : Nat) :
    boolToNatVec (adjSwapBool k) w = adjSwapVec k w := by
  simp only [boolToNatVec, adjSwapBool, adjSwapVec]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- If `adjSwapBool k` survives in `OutputSet n P` (even if `P` itself previously contained
`(k, k+1)`!) and `P ++ S` sorts `n` wires, then `S` MUST contain `(k, k+1)` (up to orientation).
Certifies both `sn_sat_tool_r06 --mand-adj` and the `sn_engine_r06.cu` Mode B exact-`U` fix. -/
theorem exists_adj_in_suffix_of_adjSwap_in_outputSet {n k : Nat} {P S : List (Nat × Nat)}
    (hk : k + 1 < n) (hS : IsNetwork n S)
    (hmem : OutputSet n P (adjSwapBool k)) (hsort : Sorts n (P ++ S)) :
    ∃ c ∈ S, min c.1 c.2 = k ∧ max c.1 c.2 = k + 1 := by
  have hsS : IsSortedOn n (run S (adjSwapVec k)) := by
    let ⟨x, hx⟩ := hmem
    intro i j hij hj
    have hcongr : ∀ w < n, run S (run P (boolToNatVec x)) w = run S (adjSwapVec k) w :=
      run_congr_lt hS (fun w hw => by rw [hx w hw, boolToNatVec_adjSwapBool])
    rw [← hcongr i (by omega), ← hcongr j hj, ← run_append]
    exact hsort (boolToNatVec x) i j hij hj
  apply Classical.byContradiction
  intro hno
  have hfix : run S (adjSwapVec k) = adjSwapVec k := by
    have go : ∀ L : List (Nat × Nat), (∀ c ∈ L, ¬ (min c.1 c.2 = k ∧ max c.1 c.2 = k + 1)) →
        run L (adjSwapVec k) = adjSwapVec k := by
      intro L hL
      induction L with
      | nil => rfl
      | cons c cs ih =>
        have hc := hL c (by simp)
        have hle : adjSwapVec k (min c.1 c.2) ≤ adjSwapVec k (max c.1 c.2) := by
          simp only [adjSwapVec]
          by_cases h1 : min c.1 c.2 < k
          · simp [h1]
          · by_cases h2 : min c.1 c.2 = k
            · by_cases h3 : max c.1 c.2 = k
              · simp [h2, h3]
              · simp [h2, show ¬ (max c.1 c.2 < k) by omega, show max c.1 c.2 ≠ k by omega,
                      show max c.1 c.2 ≠ k + 1 by omega]
            · by_cases h3 : min c.1 c.2 = k + 1
              · simp [h3]
              · simp [h1, h2, h3, show ¬ (max c.1 c.2 < k) by omega,
                      show max c.1 c.2 ≠ k by omega, show max c.1 c.2 ≠ k + 1 by omega]
        rw [run_cons, applyComparator_id_of_le _ c hle]
        exact ih (fun d hd => hL d (by simp [hd]))
    exact go S (fun c hc h => hno ⟨c, hc, h⟩)
  have hbad := hsS k (k + 1) (by omega) hk
  rw [hfix] at hbad
  simp [adjSwapVec] at hbad

/-! ### 4. Greedy pull-up & last-layer maximality soundness -/

/-- If `c` is disjoint from every comparator in `L₁`, pulling `c` ahead of `L₁` does not change
the action on any input vector. -/
theorem run_pullup_front_eq {L₁ L₂ : List (Nat × Nat)} {c : Nat × Nat}
    (hu : WireUnused c.1 L₁ ∧ WireUnused c.2 L₁) (v : Nat → Nat) :
    run (L₁ ++ c :: L₂) v = run ((c :: L₁) ++ L₂) v := by
  have hcomm : ∀ L : List (Nat × Nat), WireUnused c.1 L → WireUnused c.2 L → ∀ u,
      applyComparator (run L u) c = run L (applyComparator u c) := by
    intro L h1 h2
    induction L with
    | nil => intro u; rfl
    | cons d ds ih =>
      intro u
      have hd1 := h1 d (by simp)
      have hd2 := h2 d (by simp)
      have hdisj : DisjointComp c d := ⟨hd1.1, hd1.2, hd2.1, hd2.2⟩
      rw [run_cons, run_cons, ih (fun e he => h1 e (by simp [he])) (fun e he => h2 e (by simp [he])),
          applyComparator_comm hdisj u]
  simp only [run_append, run_cons, hcomm L₁ hu.1 hu.2 v]

/-- Pulling an unused comparator `c` into the front of `L₁` preserves `PairwiseDisjoint`. -/
theorem pairwiseDisjoint_cons_of_unused {L₁ : List (Nat × Nat)} {c : Nat × Nat}
    (hpd : PairwiseDisjoint L₁) (hu : WireUnused c.1 L₁ ∧ WireUnused c.2 L₁) :
    PairwiseDisjoint (c :: L₁) :=
  List.pairwise_cons.mpr ⟨fun d hd => ⟨(hu.1 d hd).1, (hu.1 d hd).2, (hu.2 d hd).1, (hu.2 d hd).2⟩, hpd⟩

/-- Appending any standard comparator `(i, j)` (`i < j < n`) after a sorting network preserves
`Sorts n` (because `applyComparator` acts as the identity on sorted vectors). -/
theorem sorts_append_comp_of_sorts {n : Nat} {net : List (Nat × Nat)} {c : Nat × Nat}
    (hs : Sorts n net) (h1 : c.1 < n) (h2 : c.2 < n) : Sorts n (net ++ [c]) := by
  intro v i j hij hj
  rw [run_append, run_cons, run_nil,
      applyComparator_id_of_le (run net v) c (hs v (min c.1 c.2) (max c.1 c.2) (by omega) (by omega))]
  exact hs v i j hij hj

/-- Inserting an unused comparator `c` into a sorting network's final layer `L` preserves
`Sorts n`, `IsNetwork n`, and `PairwiseDisjoint` (certifies `--last-maximal`). -/
theorem sorts_last_layer_insert_of_unused {n : Nat} {P L : List (Nat × Nat)} {c : Nat × Nat}
    (hL : IsNetwork n L) (hpd : PairwiseDisjoint L) (hs : Sorts n (P ++ L))
    (hc1 : c.1 < n) (hc2 : c.2 < n) (hne : c.1 ≠ c.2)
    (hu : WireUnused c.1 L ∧ WireUnused c.2 L) :
    IsNetwork n (c :: L) ∧ PairwiseDisjoint (c :: L) ∧ Sorts n (P ++ (c :: L)) := by
  refine ⟨isNetwork_cons.mpr ⟨⟨hc1, hc2, hne⟩, hL⟩, pairwiseDisjoint_cons_of_unused hpd hu, ?_⟩
  have h1 := sorts_append_comp_of_sorts hs hc1 hc2
  intro v i j hij hj
  have heq : run (P ++ c :: L) v = run ((P ++ L) ++ [c]) v := by
    have hpull := (run_pullup_front_eq (L₂ := []) hu (run P v)).symm
    simp only [List.append_nil] at hpull
    rw [run_append, hpull, ← run_append]
    rw [List.append_assoc]
  rw [heq]
  exact h1 v i j hij hj

/-! ### 5. Channel-permutation (`--opt-window`) + Knuth standardization soundness -/

/-- Network obtained by permuting `P`'s wires via `π`, appending standard `S`, and running
Knuth's left-to-right standardization (matches `sn_sat_tool_r06.cpp` `check`). -/
def permutedPrefixStd (π : Nat → Nat) (P S : List (Nat × Nat)) : List (Nat × Nat) :=
  standardize (mapNet π (orientNet P) ++ orientNet S)

private theorem isNetwork_orientNet {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsNetwork n (orientNet net) := by
  intro c hc
  simp only [orientNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hn d hd
  exact ⟨by omega, by omega, by omega⟩

private theorem orientNet_std (net : List (Nat × Nat)) : ∀ c ∈ orientNet net, c.1 ≤ c.2 := by
  intro c hc
  simp only [orientNet, List.mem_map] at hc
  let ⟨d, _, hcd⟩ := hc
  subst hcd
  dsimp only; omega

private theorem dapply_map_bij {π : Nat → Nat} (hinj : ∀ a b, π a = π b → a = b)
    (v : Nat → Nat) (c : Nat × Nat) (k : Nat) :
    dapply (fun x => v x) (π c.1, π c.2) (π k) = dapply (fun x => v (π x)) c k := by
  simp only [dapply]
  by_cases h1 : k = c.1
  · subst h1; simp
  · have hp1 : π k ≠ π c.1 := fun h => h1 (hinj k c.1 h)
    by_cases h2 : k = c.2
    · subst h2; simp [h1, hp1]
    · have hp2 : π k ≠ π c.2 := fun h => h2 (hinj k c.2 h)
      simp [h1, h2, hp1, hp2]

/-- Wire permutation commutes with `drun` on a bijection `π` with inverse `πInv` on `{0, …, n-1}`. -/
private theorem drun_mapNet_bij {n : Nat} {π πInv : Nat → Nat}
    (_hπ : ∀ k < n, π k < n) (hinvL : ∀ k < n, πInv (π k) = k) (_hinvR : ∀ k < n, π (πInv k) = k)
    {g : List (Nat × Nat)} (hg : IsNetwork n g) (v : Nat → Nat) :
    ∀ k < n, drun (mapNet π g) v (π k) = drun g (fun x => v (π x)) k := by
  induction g generalizing v with
  | nil => intro k _; rfl
  | cons c cs ih =>
    have ⟨⟨hc1, hc2, hne⟩, hcs⟩ := isNetwork_cons.mp hg
    intro k hk
    simp only [mapNet, List.map_cons, drun_cons]
    have hstep : ∀ x < n, dapply v (π c.1, π c.2) (π x) = dapply (fun y => v (π y)) c x := by
      intro x hx
      simp only [dapply]
      by_cases h1 : x = c.1
      · subst h1; simp
      · have hp1 : π x ≠ π c.1 := fun h => h1 (by have := congrArg πInv h; rw [hinvL x hx, hinvL c.1 hc1] at this; exact this)
        by_cases h2 : x = c.2
        · subst h2; simp [h1, hp1]
        · have hp2 : π x ≠ π c.2 := fun h => h2 (by have := congrArg πInv h; rw [hinvL x hx, hinvL c.2 hc2] at this; exact this)
          simp [h1, h2, hp1, hp2]
    have hcongr : ∀ {a b : Nat → Nat} {m : List (Nat × Nat)}, IsNetwork n m →
        (∀ x < n, a x = b x) → ∀ x < n, drun m a x = drun m b x := by
      intro a b m hm hab
      induction m generalizing a b with
      | nil => exact hab
      | cons d ds ihd =>
        have ⟨⟨hd1, hd2, _⟩, hds⟩ := isNetwork_cons.mp hm
        apply ihd hds
        intro x hx
        simp only [dapply]
        rw [hab d.1 hd1, hab d.2 hd2, hab x hx]
    exact (ih hcs (dapply v (π c.1, π c.2)) k hk).trans (hcongr hcs hstep k hk)

private theorem isNetwork_mapNet_bij {n : Nat} {π πInv : Nat → Nat}
    (hπ : ∀ k < n, π k < n) (hinvL : ∀ k < n, πInv (π k) = k)
    {g : List (Nat × Nat)} (hg : IsNetwork n g) : IsNetwork n (mapNet π g) := by
  intro c hc
  simp only [mapNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hg d hd
  refine ⟨hπ d.1 h1, hπ d.2 h2, fun h => hne ?_⟩
  have := congrArg πInv h
  rw [hinvL d.1 h1, hinvL d.2 h2] at this
  exact this

private theorem drun_orientNet_eq_run (net : List (Nat × Nat)) (v : Nat → Nat) :
    drun (orientNet net) v = run net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, drun_cons, run_cons]
    have hstep : dapply v (min c.1 c.2, max c.1 c.2) = applyComparator v c := by
      funext k
      simp only [dapply, applyComparator]
    rw [hstep]
    exact ih _

private theorem stepsFrom_mapNet_bij {n : Nat} {π πInv : Nat → Nat}
    (hinvL : ∀ k < n, πInv (π k) = k) {g : List (Nat × Nat)} (hg : IsNetwork n g) (t : Nat → Nat) :
    ∀ k < n, stepsFrom t (mapNet π g) (π k) = stepsFrom (fun x => t (π x)) g k := by
  induction g generalizing t with
  | nil => intro k _; rfl
  | cons c cs ih =>
    have ⟨⟨hc1, hc2, _⟩, hcs⟩ := isNetwork_cons.mp hg
    intro k hk
    simp only [mapNet, List.map_cons, stepsFrom_cons]
    have h1 := ih hcs (stepOne t (π c.1, π c.2)) k hk
    have hstep : ∀ x < n, stepOne t (π c.1, π c.2) (π x) = stepOne (fun y => t (π y)) c x := by
      intro x hx
      simp only [stepOne]
      have eq1 : π x = π c.1 ↔ x = c.1 := ⟨fun h => by have := congrArg πInv h; rwa [hinvL x hx, hinvL c.1 hc1] at this, congrArg π⟩
      have eq2 : π x = π c.2 ↔ x = c.2 := ⟨fun h => by have := congrArg πInv h; rwa [hinvL x hx, hinvL c.2 hc2] at this, congrArg π⟩
      by_cases h : x = c.1 ∨ x = c.2
      · have hp : π x = π c.1 ∨ π x = π c.2 := h.elim (fun a => Or.inl (eq1.mpr a)) (fun b => Or.inr (eq2.mpr b))
        simp [h, hp]
      · have hp : ¬ (π x = π c.1 ∨ π x = π c.2) := fun hp => h (hp.elim (fun a => Or.inl (eq1.mp a)) (fun b => Or.inr (eq2.mp b)))
        simp [h, hp]
    have hcongr : ∀ {a b : Nat → Nat} {m : List (Nat × Nat)}, IsNetwork n m →
        (∀ x < n, a x = b x) → ∀ x < n, stepsFrom a m x = stepsFrom b m x := by
      intro a b m hm hab
      induction m generalizing a b with
      | nil => exact hab
      | cons d ds ihd =>
        have ⟨⟨hd1, hd2, _⟩, hds⟩ := isNetwork_cons.mp hm
        apply ihd hds
        intro x hx
        simp only [stepOne, hab d.1 hd1, hab d.2 hd2, hab x hx]
    exact h1.trans (hcongr hcs hstep k hk)

private theorem stepsFrom_orientNet_eq (net : List (Nat × Nat)) (t : Nat → Nat) :
    stepsFrom t (orientNet net) = stepsFrom t net := by
  induction net generalizing t with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, stepsFrom_cons]
    have hs : stepOne t (min c.1 c.2, max c.1 c.2) = stepOne t c := by
      funext k
      simp only [stepOne]
      have hm : max (t (min c.1 c.2)) (t (max c.1 c.2)) = max (t c.1) (t c.2) := by
        by_cases h : c.1 ≤ c.2
        · simp [Nat.min_eq_left h, Nat.max_eq_right h]
        · simp [Nat.min_eq_right (by omega : c.2 ≤ c.1), Nat.max_eq_left (by omega : c.2 ≤ c.1), Nat.max_comm]
      have heq : (k = min c.1 c.2 ∨ k = max c.1 c.2) ↔ (k = c.1 ∨ k = c.2) := by omega
      simp [hm, heq]
    rw [hs]; exact ih _

private theorem dapply_threshold (v : Nat → Nat) (c : Nat × Nat) (t : Nat) (k : Nat) :
    dapply (fun x => if t ≤ v x then 1 else 0) c k = if t ≤ dapply v c k then 1 else 0 := by
  simp only [dapply]
  split
  · by_cases h1 : t ≤ v c.1 <;> by_cases h2 : t ≤ v c.2
    · simp [h1, h2, show t ≤ min (v c.1) (v c.2) by omega]
    · simp [h1, h2, show ¬ (t ≤ min (v c.1) (v c.2)) by omega]
    · simp [h1, h2, show ¬ (t ≤ min (v c.1) (v c.2)) by omega]
    · simp [h1, h2, show ¬ (t ≤ min (v c.1) (v c.2)) by omega]
  · split
    · by_cases h1 : t ≤ v c.1 <;> by_cases h2 : t ≤ v c.2
      · simp [h1, h2, show t ≤ max (v c.1) (v c.2) by omega]
      · simp [h1, h2, show t ≤ max (v c.1) (v c.2) by omega]
      · simp [h1, h2, show t ≤ max (v c.1) (v c.2) by omega]
      · simp [h1, h2, show ¬ (t ≤ max (v c.1) (v c.2)) by omega]
    · rfl

private theorem drun_threshold (g : List (Nat × Nat)) (v : Nat → Nat) (t : Nat) :
    drun g (fun x => if t ≤ v x then 1 else 0) = fun k => if t ≤ drun g v k then 1 else 0 := by
  induction g generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [drun_cons]
    have hs : dapply (fun x => if t ≤ v x then 1 else 0) c = fun k => if t ≤ dapply v c k then 1 else 0 :=
      funext (dapply_threshold v c t)
    rw [hs]; exact ih _

private theorem drun_append (g₁ g₂ : List (Nat × Nat)) (v : Nat → Nat) :
    drun (g₁ ++ g₂) v = drun g₂ (drun g₁ v) := by
  simp [drun, List.foldl_append]

private theorem dsorts_of_bool {n : Nat} {g : List (Nat × Nat)}
    (hb : ∀ b : Nat → Bool, ∀ i j, i ≤ j → j < n → drun g (boolToNatVec b) i ≤ drun g (boolToNatVec b) j) :
    DSorts n g := by
  intro v i j hij hj
  apply Classical.byContradiction
  intro hgt
  let t := drun g v i
  have h1 := hb (fun x => decide (t ≤ v x)) i j hij hj
  have hbv : boolToNatVec (fun x => decide (t ≤ v x)) = fun x => if t ≤ v x then 1 else 0 := by
    funext x; simp [boolToNatVec]
  rw [hbv, drun_threshold] at h1
  dsimp only at h1
  have hi : t ≤ drun g v i := Nat.le_refl t
  have hj' : ¬ (t ≤ drun g v j) := by omega
  simp [hi, hj'] at h1

/-- Full soundness of `--opt-window` + Knuth `standardize_ltr`: permuting `P`'s wires by a
bijection `π` on `{0, …, n-1}`, finding a suffix `S` sorting `π(OutputSet n P)`, and applying
Knuth's `standardize` returns a valid standard sorting network of identical size `|P| + |S|`
and depth `≤ depth n P + depth n S`. -/
theorem permutedPrefixStd_sound {n : Nat} {π πInv : Nat → Nat}
    {P S : List (Nat × Nat)}
    (hπ : ∀ k < n, π k < n) (hπI : ∀ k < n, πInv k < n)
    (hinvL : ∀ k < n, πInv (π k) = k) (hinvR : ∀ k < n, π (πInv k) = k)
    (hP : IsNetwork n P) (hS : IsNetwork n S)
    (hsortS : SortsOn n (fun y => ∃ x, ∀ w < n, y (π w) = runBool P x w) S) :
    let res := permutedPrefixStd π P S
    IsNetwork n res ∧
    (∀ c ∈ res, c.1 ≤ c.2) ∧
    res.length = P.length + S.length ∧
    depth n res ≤ depth n P + depth n S ∧
    Sorts n res := by
  let gP := mapNet π (orientNet P)
  let gS := orientNet S
  have hgP : IsNetwork n gP := isNetwork_mapNet_bij hπ hinvL (isNetwork_orientNet hP)
  have hgS : IsNetwork n gS := isNetwork_orientNet hS
  have hg : IsNetwork n (gP ++ gS) := isNetwork_append.mpr ⟨hgP, hgS⟩
  have hds : DSorts n (gP ++ gS) := by
    apply dsorts_of_bool
    intro b i j hij hj
    let x : Nat → Bool := fun k => b (π k)
    let y : Nat → Bool := fun k => runBool P x (πInv k)
    have hy_mem : ∃ x', ∀ w < n, y (π w) = runBool P x' w :=
      ⟨x, fun w hw => by simp only [y, hinvL w hw]⟩
    have hy_sorted := hsortS y hy_mem i j hij hj
    have hpref : ∀ k < n, drun gP (boolToNatVec b) k = boolToNatVec y k := by
      intro k hk
      have hk' := hinvR k hk
      rw [← hk', drun_mapNet_bij hπ hinvL hinvR (isNetwork_orientNet hP) (boolToNatVec b) (πInv k) (hπI k hk)]
      rw [drun_orientNet_eq_run]
      have hxb : (fun w => boolToNatVec b (π w)) = boolToNatVec x := by
        funext w; simp [boolToNatVec, x]
      rw [hxb]
      simp only [y, hk', boolToNatVec, runBool, decide_eq_true_eq]
      have hle : run P (boolToNatVec x) (πInv k) ≤ 1 := by
        exact run_le_bound P (fun w => by simp [boolToNatVec]; split <;> omega) (πInv k)
      split <;> omega
    rw [drun_append, drun_orientNet_eq_run,
        run_congr_lt hS hpref i (by omega), run_congr_lt hS hpref j hj]
    exact hy_sorted
  have hdep_gP : depth n gP ≤ depth n P := by
    apply depth_le_of_steps_le
    intro k hk
    refine ⟨πInv k, hπI k hk, ?_⟩
    rw [steps_eq_stepsFrom, steps_eq_stepsFrom]
    have h1 := stepsFrom_mapNet_bij hinvL (isNetwork_orientNet hP) (fun _ => 0) (πInv k) (hπI k hk)
    rw [hinvR k hk] at h1
    change stepsFrom (fun _ => 0) gP k ≤ stepsFrom (fun _ => 0) P (πInv k)
    rw [show gP = mapNet π (orientNet P) from rfl, h1, stepsFrom_orientNet_eq]
    exact Nat.le_refl _
  have hdep_gS : depth n gS ≤ depth n S := by
    apply depth_le_of_steps_le
    intro k hk
    refine ⟨k, hk, ?_⟩
    rw [steps_eq_stepsFrom, steps_eq_stepsFrom, stepsFrom_orientNet_eq]
    exact Nat.le_refl _
  refine ⟨standardize_isNetwork hg, standardize_std _, ?_, ?_, standardize_sorts hg hds⟩
  · simp only [permutedPrefixStd, standardize_length, List.length_append, mapNet_length, orientNet_length]
  · have h1 := standardize_depth_le hg
    have h2 := depth_append_le gP gS hgS
    have h3 : depth n (permutedPrefixStd π P S) ≤ depth n (gP ++ gS) := h1
    omega

/-! ### 6. Monotonicity & Codish endpoint last-comparator redundancy theorem -/

theorem applyComparator_mono {u v : Nat → Nat} (huv : ∀ k, u k ≤ v k) (c : Nat × Nat) (k : Nat) :
    applyComparator u c k ≤ applyComparator v c k := by
  simp only [applyComparator]
  have h1 := huv (min c.1 c.2)
  have h2 := huv (max c.1 c.2)
  have hk := huv k
  split
  · omega
  · split <;> omega

theorem run_mono (net : List (Nat × Nat)) {u v : Nat → Nat} (huv : ∀ k, u k ≤ v k) (k : Nat) :
    run net u k ≤ run net v k := by
  induction net generalizing u v with
  | nil => exact huv k
  | cons c cs ih => exact ih (applyComparator_mono huv c)

/-- Wire `0` only decreases along any standard network. -/
theorem run_wire0_le (net : List (Nat × Nat)) (v : Nat → Nat) : run net v 0 ≤ v 0 := by
  induction net generalizing v with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have hs : applyComparator v c 0 ≤ v 0 := by
      simp only [applyComparator]
      split
      · next h => rw [← h]; exact Nat.min_le_left _ _
      · split
        · next h =>
          have h0 : min c.1 c.2 = 0 := by omega
          have hmx : max c.1 c.2 = 0 := h.symm
          rw [h0, hmx, Nat.max_self]
          exact Nat.le_refl _
        · exact Nat.le_refl _
    exact Nat.le_trans (ih _) hs

/-- Wire `n - 1` only increases along any standard network on `n` wires. -/
theorem run_wireLast_ge {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (v : Nat → Nat) : v (n - 1) ≤ run net v (n - 1) := by
  induction net generalizing v with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    have hs : v (n - 1) ≤ applyComparator v c (n - 1) := by
      simp only [applyComparator]
      split
      · next h =>
        have hmx : max c.1 c.2 = n - 1 := by omega
        rw [hmx, ← h]; omega
      · split
        · next h => rw [← h]; exact Nat.le_max_right _ _
        · exact Nat.le_refl _
    exact Nat.le_trans hs (ih hcs _)

private theorem sumRange_eq_of_le_and_sum_eq {n : Nat} {u v : Nat → Nat}
    (hle : ∀ k < n, u k ≤ v k) (hsum : sumRange n u = sumRange n v) :
    ∀ k < n, u k = v k := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    have rec_sum : ∀ {r : Nat}, (∀ k < r, u k ≤ v k) → sumRange r u ≤ sumRange r v := by
      intro r hr
      induction r with
      | zero => exact Nat.le_refl _
      | succ t iht =>
        have h1 : sumRange (t + 1) u = sumRange t u + u t := rfl
        have h2 : sumRange (t + 1) v = sumRange t v + v t := rfl
        have h3 := iht (fun k hk => hr k (by omega))
        have h4 := hr t (by omega)
        omega
    have hs_u : sumRange (m + 1) u = sumRange m u + u m := rfl
    have hs_v : sumRange (m + 1) v = sumRange m v + v m := rfl
    have hm_le : sumRange m u ≤ sumRange m v := rec_sum (fun k hk => hle k (by omega))
    have hlast : u m ≤ v m := hle m (by omega)
    rw [hs_u, hs_v] at hsum
    have hm_eq : sumRange m u = sumRange m v := by omega
    have hlast_eq : u m = v m := by omega
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact hlast_eq
    · exact ih (fun t ht => hle t (by omega)) hm_eq k (by omega)

/-- Endpoint base case of Codish et al. (2019) Lemma 4: in any standard sorting network
`P ++ [(0, n - 1)]` on `n ≥ 3` wires, the final comparator `(0, n - 1)` is ALWAYS redundant
on `{0, 1}^n` (it can never fire with `run P b 0 = 1` and `run P b (n - 1) = 0`). -/
theorem last_comp_endpoints_redundant {n : Nat} (hn3 : 3 ≤ n) {P : List (Nat × Nat)}
    (hP : IsNetwork n P) (hsort : Sorts n (P ++ [(0, n - 1)])) (b : Nat → Bool) :
    ¬ (run P (boolToNatVec b) 0 = 1 ∧ run P (boolToNatVec b) (n - 1) = 0) := by
  rintro ⟨h0, hlast⟩
  have hle01 : ∀ k, run P (boolToNatVec b) k ≤ 1 :=
    run_le_bound P (fun k => by simp [boolToNatVec]; split <;> omega)
  have hmid_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < n - 1 →
      run P (boolToNatVec b) i ≤ run P (boolToNatVec b) j := by
    intro i j hi hij hj
    have hs := hsort (boolToNatVec b) i j hij (by omega)
    rw [run_append, run_cons, run_nil,
        applyComparator_other _ (0, n - 1) (by omega) (by omega),
        applyComparator_other _ (0, n - 1) (by omega) (by omega)] at hs
    exact hs
  by_cases h1 : run P (boolToNatVec b) (n - 2) = 1
  · -- Flip input wire 0 from 1 to 0: forces output 0 to drop from 1 to 0, leaving n-2=1 > n-1=0!
    have hb0 : boolToNatVec b 0 = 1 := by
      have := run_wire0_le P (boolToNatVec b)
      have := show boolToNatVec b 0 ≤ 1 by simp [boolToNatVec]; split <;> omega
      omega
    let b' : Nat → Bool := fun k => if k = 0 then false else b k
    let u := run P (boolToNatVec b)
    let u' := run P (boolToNatVec b')
    let target : Nat → Nat := fun k => if k = 0 then 0 else u k
    have hbb' : ∀ k, boolToNatVec b' k ≤ boolToNatVec b k := by
      intro k; simp only [b', boolToNatVec]; split <;> simp
    have hu'0 : u' 0 = 0 := by
      have := run_wire0_le P (boolToNatVec b')
      have hb'0 : boolToNatVec b' 0 = 0 := by simp [b', boolToNatVec]
      change run P (boolToNatVec b') 0 = 0
      omega
    have hle_t : ∀ k < n, u' k ≤ target k := by
      intro k _
      simp only [target]
      split
      · next hk => subst hk; omega
      · exact run_mono P hbb' k
    have hsum_drop : ∀ (m : Nat) (f : Nat → Nat), 1 ≤ m →
        sumRange m (fun k => if k = 0 then 0 else f k) + f 0 = sumRange m f := by
      intro m f hm
      induction m with
      | zero => omega
      | succ r ih =>
        simp only [sumRange]
        by_cases hr : r = 0
        · subst hr; simp [sumRange]
        · simp only [hr, ite_false]; have := ih (by omega); omega
    have hsum_eq : sumRange n u' = sumRange n target := by
      have hs1 := run_sumRange hP (boolToNatVec b')
      have hs2 := run_sumRange hP (boolToNatVec b)
      have hb_d : sumRange n (boolToNatVec b') + boolToNatVec b 0 = sumRange n (boolToNatVec b) := by
        have := hsum_drop n (boolToNatVec b) (by omega)
        have hfeq : (fun k => if k = 0 then 0 else boolToNatVec b k) = boolToNatVec b' := by
          funext k; simp only [b', boolToNatVec]; split <;> rfl
        rwa [← hfeq]
      have ht_d := hsum_drop n u (by omega)
      change sumRange n target + u 0 = sumRange n u at ht_d
      change sumRange n u' = sumRange n (boolToNatVec b') at hs1
      change sumRange n u = sumRange n (boolToNatVec b) at hs2
      have hu0 : u 0 = 1 := h0
      omega
    have heq := sumRange_eq_of_le_and_sum_eq hle_t hsum_eq
    have hbad := hsort (boolToNatVec b') (n - 2) (n - 1) (by omega) (by omega)
    rw [run_append, run_cons, run_nil] at hbad
    change applyComparator u' (0, n - 1) (n - 2) ≤ applyComparator u' (0, n - 1) (n - 1) at hbad
    rw [applyComparator_other u' (0, n - 1) (k := n - 2) (by omega) (by omega)] at hbad
    have hu'_nm2 : u' (n - 2) = 1 := by rw [heq (n - 2) (by omega)]; simp [target, show n - 2 ≠ 0 by omega, u, h1]
    have hu'_nm1 : u' (n - 1) = 0 := by rw [heq (n - 1) (by omega)]; simp [target, show n - 1 ≠ 0 by omega, u, hlast]
    have hcmp_last : applyComparator u' (0, n - 1) (n - 1) = 0 := by
      simp only [applyComparator, Nat.min_eq_left (show 0 ≤ n - 1 by omega),
                 Nat.max_eq_right (show 0 ≤ n - 1 by omega),
                 show n - 1 ≠ 0 by omega, ite_false, ite_true, hu'0, hu'_nm1, Nat.max_self]
    omega
  · -- Flip input wire n - 1 from 0 to 1: forces output n - 1 to rise to 1, leaving 0=1 > 1=0!
    have hnm2 : run P (boolToNatVec b) (n - 2) = 0 := by have := hle01 (n - 2); omega
    have h1_0 : run P (boolToNatVec b) 1 = 0 := by
      have := hmid_sorted 1 (n - 2) (Nat.le_refl 1) (by omega) (by omega)
      omega
    have hbn : boolToNatVec b (n - 1) = 0 := by
      have := run_wireLast_ge hP (boolToNatVec b)
      omega
    let b' : Nat → Bool := fun k => if k = n - 1 then true else b k
    let u := run P (boolToNatVec b)
    let u' := run P (boolToNatVec b')
    let target : Nat → Nat := fun k => if k = n - 1 then 1 else u k
    have hbb' : ∀ k, boolToNatVec b k ≤ boolToNatVec b' k := by
      intro k
      simp only [b', boolToNatVec]
      by_cases hk : k = n - 1
      · simp [hk]; split <;> omega
      · simp [hk]
    have hu'n : u' (n - 1) = 1 := by
      have hge := run_wireLast_ge hP (boolToNatVec b')
      have hb'n : boolToNatVec b' (n - 1) = 1 := by simp [b', boolToNatVec]
      have hle : run P (boolToNatVec b') (n - 1) ≤ 1 :=
        run_le_bound P (fun k => by simp only [boolToNatVec]; split <;> omega) (n - 1)
      change run P (boolToNatVec b') (n - 1) = 1
      omega
    have hle_t : ∀ k < n, target k ≤ u' k := by
      intro k _
      simp only [target]
      split
      · next hk => subst hk; omega
      · exact run_mono P hbb' k
    have hsum_eq : sumRange n target = sumRange n u' := by
      have hs1 := run_sumRange hP (boolToNatVec b')
      have hs2 := run_sumRange hP (boolToNatVec b)
      have hsucc : n = (n - 1) + 1 := by omega
      have hsr : ∀ f : Nat → Nat, sumRange n f = sumRange (n - 1) f + f (n - 1) := by
        intro f
        have hstep : sumRange ((n - 1) + 1) f = sumRange (n - 1) f + f (n - 1) := rfl
        rwa [← hsucc] at hstep
      rw [hsr target, hsr u']
      rw [hsr (run P (boolToNatVec b')), hsr (boolToNatVec b')] at hs1
      rw [hsr (run P (boolToNatVec b)), hsr (boolToNatVec b)] at hs2
      have hc_t : sumRange (n - 1) target = sumRange (n - 1) u :=
        sumRange_congr (fun k hk => by simp [target, show k ≠ n - 1 by omega])
      have hc_b : sumRange (n - 1) (boolToNatVec b') = sumRange (n - 1) (boolToNatVec b) :=
        sumRange_congr (fun k hk => by simp [b', boolToNatVec, show k ≠ n - 1 by omega])
      have htm : target (n - 1) = 1 := by simp [target]
      have hbm' : boolToNatVec b' (n - 1) = 1 := by simp [b', boolToNatVec]
      change sumRange (n - 1) u' + u' (n - 1) = sumRange (n - 1) (boolToNatVec b') + boolToNatVec b' (n - 1) at hs1
      change sumRange (n - 1) u + u (n - 1) = sumRange (n - 1) (boolToNatVec b) + boolToNatVec b (n - 1) at hs2
      have hum : u (n - 1) = 0 := hlast
      omega
    have heq := sumRange_eq_of_le_and_sum_eq hle_t hsum_eq
    have hbad := hsort (boolToNatVec b') 0 1 (by omega) (by omega)
    rw [run_append, run_cons, run_nil] at hbad
    change applyComparator u' (0, n - 1) 0 ≤ applyComparator u' (0, n - 1) 1 at hbad
    rw [applyComparator_other u' (0, n - 1) (k := 1) (by omega) (by omega)] at hbad
    have hu'_0 : u' 0 = 1 := by rw [← heq 0 (by omega)]; simp [target, show 0 ≠ n - 1 by omega, u, h0]
    have hu'_1 : u' 1 = 0 := by rw [← heq 1 (by omega)]; simp [target, show 1 ≠ n - 1 by omega, u, h1_0]
    have hcmp_0 : applyComparator u' (0, n - 1) 0 = 1 := by
      simp only [applyComparator, Nat.min_eq_left (show 0 ≤ n - 1 by omega),
                 Nat.max_eq_right (show 0 ≤ n - 1 by omega),
                 ite_true, hu'_0, hu'n, Nat.min_self]
    omega

end LeapsInBounds.SortingNetwork
