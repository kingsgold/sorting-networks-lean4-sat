import SortNet.Reachability

/-!
# Certified reflection closure, banded witnesses, `3^p * 2^(n - 2p)` bounds, and lifting

Pure Lean 4 Core formalization (zero external libraries, zero extra assumptions)
for Round 4 of the sorting-networks verification pipeline:

1. **Reflection-complement (`mirror`) symmetry closure**: defines `mirrorVec`,
   `mirrorNet` (reusing `reflectNet` / `reflectComp` from `SortNet.ZeroOne`),
   `runBool`, `mirrorClosure`, `IsMirrorSym`, `IsMirrorSymLayer`, and
   `IsMirrorSymLayered`. Proves involutivity on `w < n`, Hamming-weight
   complementation, sortedness invariance, equivariance of `run` and `runBool`
   for both exact and layerwise mirror-symmetric networks, exact equivalence
   `SortsOn n (mirrorClosure n S) net ↔ SortsOn n S net` (certifying symmetric
   CEGAR initialization `--sym-mirror-init`), mirror-closure of `OutputSet`, and
   symmetric redundancy/inversion equivalences.
2. **Banded-search & restricted-class witness soundness**: defines `compSpan`,
   `HasSpanBound`, `HasLayerSpanSeq`, `adjSwapVec`, `hammingDist`, and
   `OnlyAdjSwapUnsorted`. Proves unconditional `SizeUpperBound` / `DepthUpperBound`
   extraction from any filtered witness, exact Hamming distance `2` for
   adjacent-swap probes, `compSpan c = 1` for comparators repairing only
   adjacent-swap vectors (`span_bound_last_layer_adj`), and `exists_adj_last_layer`.
3. **Bit-sliced `3^p * 2^(n - 2p)` leading-layer kernel verifier & `n = 14..17`
   upper bounds**: builds `initWiresLeading` packing all `3^p * 2^(n - 2p)`
   Boolean inputs obeying a pairwise-disjoint leading layer into `n`
   arbitrary-precision `Nat` words, reuses `runSlice`, `isSortedSlice`, and
   `splitLeading`, proves exact word width and soundness, and certifies via pure
   kernel `decide`: `S(14) ≤ 51`, `D(14) ≤ 9`, `S(15) ≤ 56`, `D(15) ≤ 9`,
   `S(16) ≤ 60`, `D(16) ≤ 9`, `S(17) ≤ 71`, and `D(17) ≤ 10` (together with
   their concrete `(s, d)` Pareto witnesses, including `n = 17` `(72, 11)`).
4. **Pareto-dominance monotonicity & `n = 1..17` summary bundles**: defines
   `ParetoUpperBound`, proves dominance and trace-pruning monotonicity
   (`pareto_of_prune`, `pareto_of_pruneMinMax`, `pareto_mono_wires`), packages
   `exact_S1_to_S6_and_D1_to_D6`, `upper_bounds_1_to_16`, `bounds_bundle_1_to_16`,
   and conditional exactness lemmas including `conditional_exact_S16_of_lb60`.
5. **Two-layer / `k`-comparator lower-bound gap lemmas & conditional lifting**:
   proves layer/suffix capacity and `missingAdj` obstruction lemmas (including
   consecutive `missingAdj` 1-layer impossibility and 2-layer sorting
   impossibility for `n ≥ 3`), unconditional `D(17) ≥ 5` and `D(33) ≥ 6` (plus
   stronger unconditional bounds `D(17) ≥ 7`, `D(33) ≥ 9` via Van Voorhis
   lifting), and conditional `S(n)` lifting from the explicit hypothesis
   `SizeLowerBound 20 81` (Tomar 2026 preprint) through `n = 32` (and `n ≥ 32`).
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 1. Reflection-complement (`mirror`) symmetry closure -/

/-- Reflection-complement of a Boolean vector on `n` wires:
`w ↦ !b (n - 1 - w)`. -/
def mirrorVec (n : Nat) (b : Nat → Bool) : Nat → Bool :=
  fun w => !b (n - 1 - w)

/-- Reflection of a comparator network on `n` wires, reusing `reflectNet`. -/
def mirrorNet (n : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  reflectNet n net

/-- Boolean wire-output map obtained by running `net` on `boolToNatVec b`. -/
def runBool (net : List (Nat × Nat)) (b : Nat → Bool) : Nat → Bool :=
  fun k => decide (run net (boolToNatVec b) k = 1)

/-- Symmetric closure of a Boolean input set `S` under `mirrorVec n`. -/
def mirrorClosure (n : Nat) (S : (Nat → Bool) → Prop) : (Nat → Bool) → Prop :=
  fun b => S b ∨ S (mirrorVec n b)

/-- `S` is closed under `mirrorVec n`. -/
def IsMirrorClosed (n : Nat) (S : (Nat → Bool) → Prop) : Prop :=
  ∀ b, S b → S (mirrorVec n b)

/-- Exact list-level reflection symmetry of a network on `n` wires. -/
def IsMirrorSym (n : Nat) (net : List (Nat × Nat)) : Prop :=
  mirrorNet n net = net

/-- Set-level (order- and orientation-insensitive) reflection symmetry of a
single comparator layer on `n` wires. -/
def IsMirrorSymLayer (n : Nat) (L : List (Nat × Nat)) : Prop :=
  ∀ c ∈ L, ∃ d ∈ L,
    min d.1 d.2 = min (reflectComp n c).1 (reflectComp n c).2 ∧
    max d.1 d.2 = max (reflectComp n c).1 (reflectComp n c).2

/-- Layerwise reflection symmetry of a layered network on `n` wires. -/
def IsMirrorSymLayered (n : Nat) (layers : List (List (Nat × Nat))) : Prop :=
  ∀ L ∈ layers, IsMirrorSymLayer n L

theorem mirrorNet_eq_reflectNet (n : Nat) (net : List (Nat × Nat)) :
    mirrorNet n net = reflectNet n net := rfl

private theorem boolToNatVec_le_one_cb (b : Nat → Bool) (k : Nat) :
    boolToNatVec b k ≤ 1 := by
  simp only [boolToNatVec]
  split <;> omega

private theorem boolToNatVec_mirrorVec (n : Nat) (b : Nat → Bool) (w : Nat) :
    boolToNatVec (mirrorVec n b) w = 1 - boolToNatVec b (n - 1 - w) := by
  simp only [boolToNatVec, mirrorVec]
  by_cases h : b (n - 1 - w) = true <;> simp [h]

private theorem boolToNatVec_runBool (net : List (Nat × Nat)) (b : Nat → Bool) (k : Nat) :
    boolToNatVec (runBool net b) k = run net (boolToNatVec b) k := by
  have hk := run_le_bound net (boolToNatVec_le_one_cb b) k
  simp only [boolToNatVec, runBool, decide_eq_true_eq]
  split <;> omega

theorem mirrorVec_involutive {n : Nat} (b : Nat → Bool) {w : Nat} (hw : w < n) :
    mirrorVec n (mirrorVec n b) w = b w := by
  simp only [mirrorVec, show n - 1 - (n - 1 - w) = w by omega, Bool.not_not]

private theorem sumRange_add_cb (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih]
    omega

private theorem isBijectionOn_reflect (n : Nat) :
    IsBijectionOn n (fun k => n - 1 - k) := by
  refine ⟨fun k hk => by dsimp only; omega,
    fun a b ha hb hab => by dsimp only at hab; omega,
    fun y hy => ⟨n - 1 - y, by omega, by dsimp only; omega⟩⟩

theorem hammingWeight_mirrorVec_add (n : Nat) (b : Nat → Bool) :
    hammingWeight n (mirrorVec n b) + hammingWeight n b = n := by
  have href : sumRange n (fun w => boolToNatVec b (n - 1 - w)) = sumRange n (boolToNatVec b) :=
    sumRange_comp_bij (isBijectionOn_reflect n) (boolToNatVec b)
  unfold hammingWeight
  rw [← href, ← sumRange_add_cb]
  have hcongr : sumRange n (fun k => boolToNatVec (mirrorVec n b) k + boolToNatVec b (n - 1 - k)) =
      sumRange n (fun _ => 1) := by
    apply sumRange_congr
    intro k _
    rw [boolToNatVec_mirrorVec]
    have hle := boolToNatVec_le_one_cb b (n - 1 - k)
    omega
  rw [hcongr, sumRange_const, Nat.mul_one]

theorem hammingWeight_mirrorVec (n : Nat) (b : Nat → Bool) :
    hammingWeight n (mirrorVec n b) = n - hammingWeight n b := by
  have h := hammingWeight_mirrorVec_add n b
  omega

private theorem isSortedOn_of_mirror_rel {n : Nat} {u v : Nat → Nat}
    (hu : ∀ k < n, u k ≤ 1) (hrel : ∀ k < n, v k = 1 - u (n - 1 - k))
    (hs : IsSortedOn n u) : IsSortedOn n v := by
  intro i j hij hj
  rw [hrel i (by omega), hrel j hj]
  have hle := hs (n - 1 - j) (n - 1 - i) (by omega) (by omega)
  have _ := hu (n - 1 - i) (by omega)
  omega

theorem isSorted_mirrorVec_iff (n : Nat) (b : Nat → Bool) :
    IsSortedOn n (boolToNatVec (mirrorVec n b)) ↔ IsSortedOn n (boolToNatVec b) := by
  constructor
  · intro hs
    refine isSortedOn_of_mirror_rel (fun k _ => boolToNatVec_le_one_cb _ k) ?_ hs
    intro k hk
    rw [boolToNatVec_mirrorVec, show n - 1 - (n - 1 - k) = k by omega]
    have := boolToNatVec_le_one_cb b k
    omega
  · exact isSortedOn_of_mirror_rel (fun k _ => boolToNatVec_le_one_cb _ k)
      (fun k _ => boolToNatVec_mirrorVec n b k)

private theorem applyComparator_reflect_rel_cb {n : Nat} {c : Nat × Nat}
    (hc1 : c.1 < n) (hc2 : c.2 < n) {u v : Nat → Nat}
    (hu : ∀ k < n, u k ≤ 1) (hrel : ∀ k < n, v k = 1 - u (n - 1 - k)) :
    ∀ k < n, applyComparator v (reflectComp n c) k =
      1 - applyComparator u c (n - 1 - k) := by
  intro k hk
  dsimp only [applyComparator, reflectComp]
  have hrmin : min (n - 1 - c.2) (n - 1 - c.1) = n - 1 - max c.1 c.2 := by omega
  have hrmax : max (n - 1 - c.2) (n - 1 - c.1) = n - 1 - min c.1 c.2 := by omega
  let i := min c.1 c.2
  let j := max c.1 c.2
  have hi : i < n := by omega
  have hj : j < n := by omega
  have hvi : v (n - 1 - j) = 1 - u j := by
    rw [hrel (n - 1 - j) (by omega)]; congr 2; omega
  have hvj : v (n - 1 - i) = 1 - u i := by
    rw [hrel (n - 1 - i) (by omega)]; congr 2; omega
  simp only [hrmin, hrmax]
  change (if k = n - 1 - j then min (v (n - 1 - j)) (v (n - 1 - i))
          else if k = n - 1 - i then max (v (n - 1 - j)) (v (n - 1 - i)) else v k) =
    1 - (if n - 1 - k = i then min (u i) (u j) else if n - 1 - k = j then max (u i) (u j) else u (n - 1 - k))
  rw [hvi, hvj, hrel k hk]
  have hui := hu i hi; have huj := hu j hj
  by_cases h1 : k = n - 1 - j
  · have h1' : n - 1 - k = j := by omega
    rw [h1']; simp only [h1, ite_true]
    by_cases hji : j = i
    · simp only [hji, ite_true, Nat.min_self]
    · simp only [hji, ite_false]; omega
  · have h1' : n - 1 - k ≠ j := by omega
    simp only [h1, ite_false]
    by_cases h2 : k = n - 1 - i
    · have h2' : n - 1 - k = i := by omega
      rw [h2']; simp only [h2, ite_true]; omega
    · have h2' : n - 1 - k ≠ i := by omega
      simp only [h2, h2', h1', ite_false]

private theorem applyComparator_le_one_lt_cb {n : Nat} {c : Nat × Nat}
    (hc1 : c.1 < n) (hc2 : c.2 < n) {u : Nat → Nat} (hu : ∀ k < n, u k ≤ 1) :
    ∀ k < n, applyComparator u c k ≤ 1 := by
  intro k hk
  simp only [applyComparator]
  have h1 := hu (min c.1 c.2) (by omega)
  have h2 := hu (max c.1 c.2) (by omega)
  have h3 := hu k hk
  split
  · omega
  · split <;> omega

private theorem run_reflect_rel_cb {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {u v : Nat → Nat} (hu : ∀ k < n, u k ≤ 1)
    (hrel : ∀ k < n, v k = 1 - u (n - 1 - k)) :
    ∀ k < n, run (reflectNet n net) v k = 1 - run net u (n - 1 - k) := by
  induction net generalizing u v with
  | nil => exact hrel
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    simp only [reflectNet, List.map_cons, run_cons]
    exact ih hcs (applyComparator_le_one_lt_cb h1 h2 hu)
      (applyComparator_reflect_rel_cb h1 h2 hu hrel)

theorem run_mirrorNet_mirrorVec {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (b : Nat → Bool) {w : Nat} (hw : w < n) :
    run (mirrorNet n net) (boolToNatVec (mirrorVec n b)) w =
      1 - run net (boolToNatVec b) (n - 1 - w) :=
  run_reflect_rel_cb hn (fun k _ => boolToNatVec_le_one_cb b k)
    (fun k _ => boolToNatVec_mirrorVec n b k) w hw

theorem runBool_mirrorNet_mirrorVec {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (b : Nat → Bool) {w : Nat} (hw : w < n) :
    runBool (mirrorNet n net) (mirrorVec n b) w = mirrorVec n (runBool net b) w := by
  simp only [runBool, mirrorVec]
  rw [run_mirrorNet_mirrorVec hn b hw]
  have hle := run_le_bound net (boolToNatVec_le_one_cb b) (n - 1 - w)
  cases hd : decide (run net (boolToNatVec b) (n - 1 - w) = 1)
  · have hne := of_decide_eq_false hd
    have hz : run net (boolToNatVec b) (n - 1 - w) = 0 := by omega
    simp [hz]
  · have heq := of_decide_eq_true hd
    simp [heq]

private theorem applyComparator_eq_of_minmax {c d : Nat × Nat}
    (hmin : min c.1 c.2 = min d.1 d.2) (hmax : max c.1 c.2 = max d.1 d.2)
    (v : Nat → Nat) : applyComparator v c = applyComparator v d := by
  funext k
  simp only [applyComparator, hmin, hmax]

private theorem run_pairwiseDisjoint_at {L : List (Nat × Nat)} (hd : PairwiseDisjoint L)
    {c : Nat × Nat} (hc : c ∈ L) {k : Nat} (hk : k = c.1 ∨ k = c.2) (v : Nat → Nat) :
    run L v k = applyComparator v c k := by
  induction L generalizing v with
  | nil => simp at hc
  | cons d ds ih =>
    rcases List.pairwise_cons.mp hd with ⟨hhead, htail⟩
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp only [run_cons]
      refine run_other ?_ (applyComparator v c)
      intro e he
      have hce := hhead e he
      unfold DisjointComp at hce
      rcases hk with rfl | rfl
      · exact ⟨hce.1, hce.2.1⟩
      · exact ⟨hce.2.2.1, hce.2.2.2⟩
    · simp only [run_cons]
      rw [ih htail hc (applyComparator v d), applyComparator_comm (hhead c hc) v]
      have hdc := hhead c hc
      unfold DisjointComp at hdc
      apply applyComparator_other
      · rcases hk with rfl | rfl
        · exact hdc.1.symm
        · exact hdc.2.1.symm
      · rcases hk with rfl | rfl
        · exact hdc.2.2.1.symm
        · exact hdc.2.2.2.symm

private theorem pairwiseDisjoint_reflectNet {n : Nat} {L : List (Nat × Nat)}
    (hn : IsNetwork n L) (hd : PairwiseDisjoint L) : PairwiseDisjoint (reflectNet n L) := by
  unfold PairwiseDisjoint reflectNet
  rw [List.pairwise_map]
  refine hd.imp_of_mem ?_
  intro a b ha hb hab
  have ha' := hn a ha
  have hb' := hn b hb
  unfold DisjointComp at hab ⊢
  simp only [reflectComp]
  omega

private theorem reflectNet_append (n : Nat) (l₁ l₂ : List (Nat × Nat)) :
    reflectNet n (l₁ ++ l₂) = reflectNet n l₁ ++ reflectNet n l₂ := by
  simp [reflectNet, List.map_append]

theorem run_mirrorNet_eq_of_symLayer {n : Nat} {L : List (Nat × Nat)}
    (hn : IsNetwork n L) (hd : PairwiseDisjoint L) (hsym : IsMirrorSymLayer n L)
    (v : Nat → Nat) : run (mirrorNet n L) v = run L v := by
  funext k
  have hdr := pairwiseDisjoint_reflectNet hn hd
  by_cases hhit : ∃ c ∈ L, k = c.1 ∨ k = c.2
  · let ⟨c, hc, hk⟩ := hhit
    let ⟨d, hdL, hdmin, hdmax⟩ := hsym c hc
    have hc' := hn c hc
    have hd' := hn d hdL
    have hemin : min (reflectComp n d).1 (reflectComp n d).2 = min c.1 c.2 := by
      simp only [reflectComp] at hdmin hdmax ⊢; omega
    have hemax : max (reflectComp n d).1 (reflectComp n d).2 = max c.1 c.2 := by
      simp only [reflectComp] at hdmin hdmax ⊢; omega
    have hke : k = (reflectComp n d).1 ∨ k = (reflectComp n d).2 := by omega
    have hmem : reflectComp n d ∈ reflectNet n L := List.mem_map.mpr ⟨d, hdL, rfl⟩
    rw [mirrorNet_eq_reflectNet, run_pairwiseDisjoint_at hdr hmem hke v,
      run_pairwiseDisjoint_at hd hc hk v, applyComparator_eq_of_minmax hemin hemax v]
  · have hnoneL : ∀ c ∈ L, k ≠ c.1 ∧ k ≠ c.2 := fun c hc =>
      ⟨fun h => hhit ⟨c, hc, Or.inl h⟩, fun h => hhit ⟨c, hc, Or.inr h⟩⟩
    have hnoneR : ∀ e ∈ reflectNet n L, k ≠ e.1 ∧ k ≠ e.2 := by
      intro e he
      let ⟨d, hdL, hde⟩ := List.mem_map.mp he
      subst hde
      let ⟨c, hcL, hdmin, hdmax⟩ := hsym d hdL
      have hnc := hnoneL c hcL
      omega
    rw [mirrorNet_eq_reflectNet, run_other hnoneR v, run_other hnoneL v]

theorem run_mirrorNet_eq_of_symLayered {n : Nat} {layers : List (List (Nat × Nat))}
    (hl : IsLayeredNet n layers) (hsym : IsMirrorSymLayered n layers) (v : Nat → Nat) :
    run (mirrorNet n layers.flatten) v = run layers.flatten v := by
  induction layers generalizing v with
  | nil => rfl
  | cons L rest ih =>
    have ⟨hLn, hLd⟩ := hl L (by simp)
    have hLsym := hsym L (by simp)
    have hrest : IsLayeredNet n rest := fun M hM => hl M (by simp [hM])
    have hrestSym : IsMirrorSymLayered n rest := fun M hM => hsym M (by simp [hM])
    simp only [List.flatten_cons, mirrorNet, reflectNet_append, run_append]
    rw [show run (reflectNet n L) v = run L v from run_mirrorNet_eq_of_symLayer hLn hLd hLsym v]
    exact ih hrest hrestSym (run L v)

theorem run_mirrorVec_of_sym_run {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (hsym : ∀ v, run (mirrorNet n net) v = run net v) (b : Nat → Bool) {w : Nat} (hw : w < n) :
    run net (boolToNatVec (mirrorVec n b)) w = 1 - run net (boolToNatVec b) (n - 1 - w) := by
  rw [← hsym, run_mirrorNet_mirrorVec hn b hw]

theorem run_mirrorVec_of_sym {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (hsym : IsMirrorSym n net) (b : Nat → Bool) {w : Nat} (hw : w < n) :
    run net (boolToNatVec (mirrorVec n b)) w = 1 - run net (boolToNatVec b) (n - 1 - w) :=
  run_mirrorVec_of_sym_run hn (fun v => by rw [hsym]) b hw

theorem runBool_mirrorVec_of_sym {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (hsym : IsMirrorSym n net) (b : Nat → Bool) {w : Nat} (hw : w < n) :
    runBool net (mirrorVec n b) w = mirrorVec n (runBool net b) w := by
  have h := runBool_mirrorNet_mirrorVec hn b hw
  rwa [hsym] at h

theorem run_mirrorVec_of_symLayered {n : Nat} {layers : List (List (Nat × Nat))}
    (hl : IsLayeredNet n layers) (hsym : IsMirrorSymLayered n layers)
    (b : Nat → Bool) {w : Nat} (hw : w < n) :
    run layers.flatten (boolToNatVec (mirrorVec n b)) w =
      1 - run layers.flatten (boolToNatVec b) (n - 1 - w) :=
  run_mirrorVec_of_sym_run (isNetwork_flatten_of_layered hl)
    (run_mirrorNet_eq_of_symLayered hl hsym) b hw

theorem runBool_mirrorVec_of_symLayered {n : Nat} {layers : List (List (Nat × Nat))}
    (hl : IsLayeredNet n layers) (hsym : IsMirrorSymLayered n layers)
    (b : Nat → Bool) {w : Nat} (hw : w < n) :
    runBool layers.flatten (mirrorVec n b) w = mirrorVec n (runBool layers.flatten b) w := by
  have h := runBool_mirrorNet_mirrorVec (isNetwork_flatten_of_layered hl) b hw
  simpa only [runBool, run_mirrorNet_eq_of_symLayered hl hsym] using h

theorem isSortedOn_run_mirrorVec_iff_of_sym_run {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hsym : ∀ v, run (mirrorNet n net) v = run net v) (b : Nat → Bool) :
    IsSortedOn n (run net (boolToNatVec (mirrorVec n b))) ↔
      IsSortedOn n (run net (boolToNatVec b)) := by
  constructor
  · intro hm
    refine isSortedOn_of_mirror_rel
      (fun k _ => run_le_bound net (boolToNatVec_le_one_cb _) k) ?_ hm
    intro k hk
    rw [run_mirrorVec_of_sym_run hn hsym b (by omega), show n - 1 - (n - 1 - k) = k by omega]
    have := run_le_bound net (boolToNatVec_le_one_cb b) k
    omega
  · exact isSortedOn_of_mirror_rel
      (fun k _ => run_le_bound net (boolToNatVec_le_one_cb _) k)
      (fun k hk => run_mirrorVec_of_sym_run hn hsym b hk)

theorem sortsOn_mirrorClosure_iff_of_sym_run {n : Nat} {S : (Nat → Bool) → Prop}
    {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (hsym : ∀ v, run (mirrorNet n net) v = run net v) :
    SortsOn n (mirrorClosure n S) net ↔ SortsOn n S net := by
  constructor
  · intro h b hb
    exact h b (Or.inl hb)
  · intro h b hb
    rcases hb with hb | hmb
    · exact h b hb
    · exact (isSortedOn_run_mirrorVec_iff_of_sym_run hn hsym b).mp (h (mirrorVec n b) hmb)

/-- Soundness of `--sym-mirror-init` CEGAR closure for exact mirror-symmetric networks:
sorting `mirrorClosure n S` is equivalent to sorting `S`. -/
theorem sortsOn_mirrorClosure_iff {n : Nat} {S : (Nat → Bool) → Prop}
    {net : List (Nat × Nat)} (hn : IsNetwork n net) (hsym : IsMirrorSym n net) :
    SortsOn n (mirrorClosure n S) net ↔ SortsOn n S net :=
  sortsOn_mirrorClosure_iff_of_sym_run hn (fun v => by rw [hsym])

/-- Layerwise-symmetric form of `sortsOn_mirrorClosure_iff`. -/
theorem sortsOn_mirrorClosure_iff_layered {n : Nat} {S : (Nat → Bool) → Prop}
    {layers : List (List (Nat × Nat))} (hl : IsLayeredNet n layers)
    (hsym : IsMirrorSymLayered n layers) :
    SortsOn n (mirrorClosure n S) layers.flatten ↔ SortsOn n S layers.flatten :=
  sortsOn_mirrorClosure_iff_of_sym_run (isNetwork_flatten_of_layered hl)
    (run_mirrorNet_eq_of_symLayered hl hsym)

theorem outputSet_mirrorClosed_of_sym_run {n : Nat} {P : List (Nat × Nat)}
    (hP : IsNetwork n P) (hsym : ∀ v, run (mirrorNet n P) v = run P v) :
    IsMirrorClosed n (OutputSet n P) := by
  rintro y ⟨x, hx⟩
  refine ⟨mirrorVec n x, fun k hk => ?_⟩
  rw [run_mirrorVec_of_sym_run hP hsym x hk, hx (n - 1 - k) (by omega), boolToNatVec_mirrorVec]

theorem outputSet_mirrorClosed_of_sym {n : Nat} {P : List (Nat × Nat)}
    (hP : IsNetwork n P) (hsym : IsMirrorSym n P) :
    IsMirrorClosed n (OutputSet n P) :=
  outputSet_mirrorClosed_of_sym_run hP (fun v => by rw [hsym])

theorem outputSet_mirrorClosed_of_symLayered {n : Nat} {layers : List (List (Nat × Nat))}
    (hl : IsLayeredNet n layers) (hsym : IsMirrorSymLayered n layers) :
    IsMirrorClosed n (OutputSet n layers.flatten) :=
  outputSet_mirrorClosed_of_sym_run (isNetwork_flatten_of_layered hl)
    (run_mirrorNet_eq_of_symLayered hl hsym)

private theorem isRedundant_reflectComp_of_sym_run {n : Nat} {P : List (Nat × Nat)}
    (hP : IsNetwork n P) (hsym : ∀ v, run (mirrorNet n P) v = run P v)
    {c : Nat × Nat} (hc : c.1 < n ∧ c.2 < n) (hred : IsRedundant P c) :
    IsRedundant P (reflectComp n c) := by
  intro b
  have hrmin : min (reflectComp n c).1 (reflectComp n c).2 = n - 1 - max c.1 c.2 := by
    simp only [reflectComp]; omega
  have hrmax : max (reflectComp n c).1 (reflectComp n c).2 = n - 1 - min c.1 c.2 := by
    simp only [reflectComp]; omega
  rw [hrmin, hrmax]
  have hcongr : ∀ k < n, boolToNatVec b k = boolToNatVec (mirrorVec n (mirrorVec n b)) k :=
    fun k hk => by simp only [boolToNatVec, mirrorVec_involutive b hk]
  rw [run_congr_lt hP hcongr _ (by omega), run_congr_lt hP hcongr _ (by omega)]
  rw [run_mirrorVec_of_sym_run hP hsym (mirrorVec n b) (by omega),
    run_mirrorVec_of_sym_run hP hsym (mirrorVec n b) (by omega)]
  rw [show n - 1 - (n - 1 - max c.1 c.2) = max c.1 c.2 by omega,
    show n - 1 - (n - 1 - min c.1 c.2) = min c.1 c.2 by omega]
  have hle := hred (mirrorVec n b)
  omega

/-- After a mirror-symmetric prefix, a comparator is redundant iff its reflection is. -/
theorem isRedundant_reflectComp_iff_of_sym {n : Nat} {P : List (Nat × Nat)}
    (hP : IsNetwork n P) (hsym : ∀ v, run (mirrorNet n P) v = run P v)
    {c : Nat × Nat} (hc : c.1 < n ∧ c.2 < n) :
    IsRedundant P (reflectComp n c) ↔ IsRedundant P c := by
  constructor
  · intro hr
    have h := isRedundant_reflectComp_of_sym_run hP hsym (c := reflectComp n c)
      (by simp only [reflectComp]; omega) hr
    have hinv : reflectComp n (reflectComp n c) = c := by
      rcases c with ⟨a, b⟩; simp only [reflectComp] at hc ⊢; exact Prod.ext (by omega) (by omega)
    rwa [hinv] at h
  · exact isRedundant_reflectComp_of_sym_run hP hsym hc

/-- `S` depends only on the values of a Boolean vector on wires `0, …, n - 1`. -/
def ExtOn (n : Nat) (S : (Nat → Bool) → Prop) : Prop :=
  ∀ a b : Nat → Bool, (∀ w < n, a w = b w) → S a → S b

theorem outputSet_extOn (n : Nat) (P : List (Nat × Nat)) : ExtOn n (OutputSet n P) := by
  rintro a b hab ⟨x, hx⟩
  refine ⟨x, fun k hk => ?_⟩
  rw [hx k hk]
  simp only [boolToNatVec, hab k hk]

theorem mirrorClosure_isMirrorClosed {n : Nat} {S : (Nat → Bool) → Prop} (hext : ExtOn n S) :
    IsMirrorClosed n (mirrorClosure n S) := by
  intro b hb
  rcases hb with hsb | hsmb
  · exact Or.inr (hext b (mirrorVec n (mirrorVec n b))
      (fun w hw => (mirrorVec_involutive b hw).symm) hsb)
  · exact Or.inl hsmb

/-- On `mirrorClosure n S` (for `S` depending only on `0..n-1`), a comparator `(i, j)`
exhibits an inversion iff its reflection `reflectComp n (i, j)` does (certifying
paired operator filtering). -/
theorem exists_inversion_reflectComp_iff_mirrorClosure {n : Nat} {S : (Nat → Bool) → Prop}
    (hext : ExtOn n S) {c : Nat × Nat} (hc : c.1 < n ∧ c.2 < n) :
    (∃ b, mirrorClosure n S b ∧ b (min (reflectComp n c).1 (reflectComp n c).2) = true ∧
      b (max (reflectComp n c).1 (reflectComp n c).2) = false) ↔
    (∃ b, mirrorClosure n S b ∧ b (min c.1 c.2) = true ∧ b (max c.1 c.2) = false) := by
  have hmc := mirrorClosure_isMirrorClosed hext
  have hrmin : min (reflectComp n c).1 (reflectComp n c).2 = n - 1 - max c.1 c.2 := by
    simp only [reflectComp]; omega
  have hrmax : max (reflectComp n c).1 (reflectComp n c).2 = n - 1 - min c.1 c.2 := by
    simp only [reflectComp]; omega
  have hfwd : ∀ (d : Nat × Nat), d.1 < n ∧ d.2 < n →
      (∃ b, mirrorClosure n S b ∧ b (min d.1 d.2) = true ∧ b (max d.1 d.2) = false) →
      (∃ b, mirrorClosure n S b ∧
        b (n - 1 - max d.1 d.2) = true ∧ b (n - 1 - min d.1 d.2) = false) := by
    rintro d hd ⟨b, hb, h1, h2⟩
    refine ⟨mirrorVec n b, hmc b hb, ?_, ?_⟩
    · simp [mirrorVec, show n - 1 - (n - 1 - max d.1 d.2) = max d.1 d.2 by omega, h2]
    · simp [mirrorVec, show n - 1 - (n - 1 - min d.1 d.2) = min d.1 d.2 by omega, h1]
  rw [hrmin, hrmax]
  constructor
  · rintro ⟨b, hb, h1, h2⟩
    have := hfwd (reflectComp n c) (by simp only [reflectComp]; omega)
      ⟨b, hb, by rwa [hrmin], by rwa [hrmax]⟩
    simpa only [hrmin, hrmax, show n - 1 - (n - 1 - min c.1 c.2) = min c.1 c.2 by omega,
      show n - 1 - (n - 1 - max c.1 c.2) = max c.1 c.2 by omega] using this
  · exact hfwd c hc

/-! ### 2. Banded-search & restricted-class witness soundness -/

/-- Wire span `|c.2 - c.1|` of a comparator. -/
def compSpan (c : Nat × Nat) : Nat :=
  max c.1 c.2 - min c.1 c.2

/-- Every comparator in `net` has wire span at most `B`. -/
def HasSpanBound (B : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, compSpan c ≤ B

/-- Layered network obeying a per-layer span-bound schedule `bs` (modeling `--max-span-seq`). -/
def HasLayerSpanSeq : List Nat → List (List (Nat × Nat)) → Prop
  | [], [] => True
  | b :: bs, L :: ls => HasSpanBound b L ∧ HasLayerSpanSeq bs ls
  | _, _ => False

theorem hasSpanBound_mono {B₁ B₂ : Nat} (h : B₁ ≤ B₂) {net : List (Nat × Nat)}
    (hb : HasSpanBound B₁ net) : HasSpanBound B₂ net :=
  fun c hc => Nat.le_trans (hb c hc) h

theorem hasSpanBound_append {B : Nat} {net₁ net₂ : List (Nat × Nat)} :
    HasSpanBound B (net₁ ++ net₂) ↔ HasSpanBound B net₁ ∧ HasSpanBound B net₂ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
           fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem hasSpanBound_mirrorNet {n B : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hb : HasSpanBound B net) : HasSpanBound B (mirrorNet n net) := by
  intro c hc
  let ⟨d, hd, hcd⟩ := List.mem_map.mp hc
  subst hcd
  have hd' := hn d hd
  have hsd := hb d hd
  simp only [compSpan, reflectComp] at hsd ⊢
  omega

theorem hasSpanBound_one_iff_adj {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    HasSpanBound 1 net ↔ ∀ c ∈ net, max c.1 c.2 = min c.1 c.2 + 1 := by
  constructor
  · intro hb c hc
    have h1 := hb c hc
    have ⟨_, _, hne⟩ := hn c hc
    simp only [compSpan] at h1
    omega
  · intro ha c hc
    have h1 := ha c hc
    simp only [compSpan]
    omega

theorem hasSpanBound_flatten_of_seq {B : Nat} : ∀ {bs : List Nat}
    {layers : List (List (Nat × Nat))}, HasLayerSpanSeq bs layers →
    (∀ b ∈ bs, b ≤ B) → HasSpanBound B layers.flatten
  | [], [], _, _ => fun _ hc => by simp at hc
  | b :: bs', L :: ls', hseq, hB => by
    simp only [List.flatten_cons, hasSpanBound_append]
    exact ⟨hasSpanBound_mono (hB b (by simp)) hseq.1,
      hasSpanBound_flatten_of_seq hseq.2 (fun x hx => hB x (by simp [hx]))⟩

/-- Any sorting network found inside a restricted class `P` certifies an
unrestricted `SizeUpperBound`. -/
theorem size_upper_of_filtered_witness {n L : Nat} (P : List (Nat × Nat) → Prop)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) (hs : Sorts n net)
    (_hp : P net) (hl : net.length ≤ L) : SizeUpperBound n L :=
  ⟨net, hn, hs, hl⟩

/-- Any sorting network found inside a restricted class `P` certifies an
unrestricted `DepthUpperBound`. -/
theorem depth_upper_of_filtered_witness {n D : Nat} (P : List (Nat × Nat) → Prop)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) (hs : Sorts n net)
    (_hp : P net) (hd : depth n net ≤ D) : DepthUpperBound n D :=
  ⟨net, hn, hs, hd⟩

theorem size_upper_of_spanBound_witness {n B L : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hb : HasSpanBound B net) (hl : net.length ≤ L) :
    SizeUpperBound n L :=
  size_upper_of_filtered_witness (HasSpanBound B) hn hs hb hl

theorem depth_upper_of_spanBound_witness {n B D : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hb : HasSpanBound B net) (hd : depth n net ≤ D) :
    DepthUpperBound n D :=
  depth_upper_of_filtered_witness (HasSpanBound B) hn hs hb hd

private theorem hasLayerSpanSeq_length_eq : ∀ {bs : List Nat}
    {layers : List (List (Nat × Nat))}, HasLayerSpanSeq bs layers → layers.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [hasLayerSpanSeq_length_eq h.2]

theorem depth_upper_of_layered_spanSeq_witness {n : Nat} {bs : List Nat}
    {layers : List (List (Nat × Nat))} (hl : IsLayeredNet n layers)
    (hs : Sorts n layers.flatten) (hseq : HasLayerSpanSeq bs layers) :
    DepthUpperBound n bs.length := by
  refine ⟨layers.flatten, isNetwork_flatten_of_layered hl, hs, ?_⟩
  rw [← hasLayerSpanSeq_length_eq hseq]
  exact depth_flatten_le_layers (fun L hL => (hl L hL).2)

/-- Knuth's adjacent-inversion `{0, 1}` probe vector `0^k 1 0 1^{n - k - 2}`. -/
def adjSwapVec (k w : Nat) : Nat :=
  if w < k then 0 else if w = k then 1 else if w = k + 1 then 0 else 1

/-- Sorted step vector `0^t 1^{n - t}`. -/
def sortedStepVec (t w : Nat) : Nat :=
  if t ≤ w then 1 else 0

/-- Hamming distance between two wire-value vectors on `0, …, n - 1`. -/
def hammingDist (n : Nat) (u v : Nat → Nat) : Nat :=
  sumRange n (fun w => if u w = v w then 0 else 1)

/-- Every unsorted Boolean output of `pref` is an adjacent-swap (`hd = 2`) vector `0^k 1 0 1^{n-k-2}`. -/
def OnlyAdjSwapUnsorted (n : Nat) (pref : List (Nat × Nat)) : Prop :=
  ∀ b : Nat → Bool, OutputSet n pref b →
    IsSortedOn n (boolToNatVec b) ∨
      ∃ k, k + 1 < n ∧ ∀ w < n, boolToNatVec b w = adjSwapVec k w

/-- Every `adjSwapVec k` lies at exact Hamming distance `2` from the sorted vector `0^{k+1} 1^{n-k-1}`. -/
theorem hammingDist_adjSwapVec_sorted {n k : Nat} (hk : k + 1 < n) :
    hammingDist n (adjSwapVec k) (sortedStepVec (k + 1)) = 2 := by
  unfold hammingDist
  rw [sumRange_extract_two (a := k) (b := k + 1) (by omega) hk (by omega)]
  have hrest : sumRange n (fun w =>
      if w = k ∨ w = k + 1 then 0
      else if adjSwapVec k w = sortedStepVec (k + 1) w then 0 else 1) = 0 := by
    rw [sumRange_congr (g := fun _ => 0) (fun w _ => by
      by_cases hw1 : w = k ∨ w = k + 1
      · simp [hw1]
      · simp only [hw1, ite_false, adjSwapVec, sortedStepVec]
        by_cases hlt : w < k
        · have : ¬(k + 1 ≤ w) := by omega
          simp [hlt, this]
        · have hne1 : w ≠ k := fun h => hw1 (Or.inl h)
          have hne2 : w ≠ k + 1 := fun h => hw1 (Or.inr h)
          have hge : k + 1 ≤ w := by omega
          simp [hlt, hne1, hne2, hge]), sumRange_const, Nat.mul_zero]
  rw [hrest]
  have hk1 : ¬(k < k) := by omega
  have hk2 : ¬(k + 1 ≤ k) := by omega
  have hk3 : ¬(k + 1 < k) := by omega
  simp [adjSwapVec, sortedStepVec, hk1, hk2, hk3]

/-- Any comparator that swaps on `adjSwapVec k` must connect `{k, k + 1}` and have span `1`. -/
theorem comp_eq_adj_of_fires_adjSwap {k : Nat} {c : Nat × Nat}
    (hfire : adjSwapVec k (max c.1 c.2) < adjSwapVec k (min c.1 c.2)) :
    min c.1 c.2 = k ∧ max c.1 c.2 = k + 1 ∧ compSpan c = 1 := by
  have h1 : adjSwapVec k (min c.1 c.2) = 1 ∧ adjSwapVec k (max c.1 c.2) = 0 := by
    have hb : ∀ x, adjSwapVec k x ≤ 1 := fun x => by
      simp only [adjSwapVec]
      by_cases a : x < k
      · simp [a]
      · by_cases b : x = k
        · simp [b]
        · by_cases d : x = k + 1 <;> simp [a, b, d]
    have := hb (min c.1 c.2); have := hb (max c.1 c.2); omega
  simp only [adjSwapVec] at h1
  have hmin : min c.1 c.2 = k ∨ k + 1 < min c.1 c.2 := by
    by_cases a : min c.1 c.2 < k
    · simp [a] at h1
    · by_cases b : min c.1 c.2 = k
      · exact Or.inl b
      · by_cases d : min c.1 c.2 = k + 1
        · simp [d] at h1
        · right; omega
  have hmax : max c.1 c.2 < k ∨ max c.1 c.2 = k + 1 := by
    by_cases a : max c.1 c.2 < k
    · exact Or.inl a
    · by_cases b : max c.1 c.2 = k
      · simp [b] at h1
      · by_cases d : max c.1 c.2 = k + 1
        · exact Or.inr d
        · simp [a, b, d] at h1
  simp only [compSpan]
  omega

private theorem applyComparator_sorted_id {n : Nat} {v : Nat → Nat} {c : Nat × Nat}
    (hc : c.1 < n ∧ c.2 < n) (hs : IsSortedOn n v) : applyComparator v c = v :=
  applyComparator_id_of_le v c (hs (min c.1 c.2) (max c.1 c.2) (by omega) (by omega))

private theorem applyComparator_adjSwap_id {k : Nat} {c : Nat × Nat}
    (hsp : compSpan c ≠ 1) : applyComparator (adjSwapVec k) c = adjSwapVec k := by
  apply applyComparator_id_of_le
  by_cases h : adjSwapVec k (min c.1 c.2) ≤ adjSwapVec k (max c.1 c.2)
  · exact h
  · exact absurd (comp_eq_adj_of_fires_adjSwap (k := k) (c := c) (by omega)).2.2 hsp

private theorem applyComparator_adjSwap_self_or_sorted {k : Nat} (c : Nat × Nat) :
    applyComparator (adjSwapVec k) c = adjSwapVec k ∨
      applyComparator (adjSwapVec k) c = sortedStepVec (k + 1) := by
  by_cases h : adjSwapVec k (min c.1 c.2) ≤ adjSwapVec k (max c.1 c.2)
  · exact Or.inl (applyComparator_id_of_le _ c h)
  · right
    have ⟨hmin, hmax, _⟩ := comp_eq_adj_of_fires_adjSwap (k := k) (c := c) (by omega)
    funext w
    simp only [applyComparator, hmin, hmax, adjSwapVec, sortedStepVec]
    by_cases hwk : w = k
    · subst hwk; simp
    · by_cases hwk1 : w = k + 1
      · subst hwk1; simp
      · by_cases hlt : w < k
        · have : ¬(k + 1 ≤ w) := by omega
          simp [hwk, hwk1, hlt, this]
        · have : k + 1 ≤ w := by omega
          simp [hwk, hwk1, hlt, this]

private theorem isSortedOn_sortedStepVec (n t : Nat) : IsSortedOn n (sortedStepVec t) := by
  intro i j hij _
  simp only [sortedStepVec]
  split <;> split <;> omega

private theorem run_filter_span_one_eq {n : Nat} {suf : List (Nat × Nat)} (hs : IsNetwork n suf) :
    ∀ (v : Nat → Nat),
      (IsSortedOn n v ∨ ∃ k, ∀ w < n, v w = adjSwapVec k w) →
      ∀ w < n, run (suf.filter (fun c => decide (compSpan c = 1))) v w = run suf v w := by
  induction suf with
  | nil => intro v _ w _; rfl
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := isNetwork_cons.mp hs
    intro v hv w hw
    simp only [List.filter_cons, run_cons]
    by_cases hsp : compSpan c = 1
    · simp only [hsp, decide_true, ite_true, run_cons]
      refine ih hcs (applyComparator v c) ?_ w hw
      rcases hv with hvs | ⟨k, hvk⟩
      · rw [applyComparator_sorted_id ⟨hc.1, hc.2.1⟩ hvs]
        exact Or.inl hvs
      · have hstep : ∀ u < n, applyComparator v c u = applyComparator (adjSwapVec k) c u :=
          applyComparator_congr_lt hc.1 hc.2.1 hvk
        rcases applyComparator_adjSwap_self_or_sorted (k := k) c with heq | heq
        · exact Or.inr ⟨k, fun u hu => by rw [hstep u hu, heq]⟩
        · left
          intro i j hij hj
          rw [hstep i (by omega), hstep j hj, heq]
          exact isSortedOn_sortedStepVec n (k + 1) i j hij hj
    · simp only [hsp, decide_false, Bool.false_eq_true, ite_false]
      have hid : ∀ u < n, applyComparator v c u = v u := by
        rcases hv with hvs | ⟨k, hvk⟩
        · rw [applyComparator_sorted_id ⟨hc.1, hc.2.1⟩ hvs]; intro _ _; rfl
        · intro u hu
          rw [applyComparator_congr_lt hc.1 hc.2.1 hvk u hu,
            applyComparator_adjSwap_id (k := k) hsp, hvk u hu]
      rw [run_congr_lt hcs hid w hw]
      exact ih hcs v hv w hw

private theorem stepsFrom_filter_le (p : Nat × Nat → Bool) :
    ∀ (xs : List (Nat × Nat)) (t₁ t₂ : Nat → Nat),
      (∀ k, t₁ k ≤ t₂ k) → ∀ k, stepsFrom t₁ (xs.filter p) k ≤ stepsFrom t₂ xs k
  | [], _, _, h, k => h k
  | c :: cs, t₁, t₂, h, k => by
    simp only [List.filter_cons, stepsFrom_cons]
    split
    · simp only [stepsFrom_cons]
      exact stepsFrom_filter_le p cs _ _ (stepOne_mono h c) k
    · exact stepsFrom_filter_le p cs _ _ (fun j => Nat.le_trans (h j) (le_stepOne t₂ c j)) k

/-- Any non-redundant comparator `c` acting on a prefix whose only unsorted Boolean
outputs are `hd = 2` adjacent-swap vectors must satisfy `compSpan c = 1`
(and if `c.1 < c.2`, `c.2 = c.1 + 1`). -/
theorem span_one_of_not_redundant_adj {n : Nat} {pref : List (Nat × Nat)} {c : Nat × Nat}
    (hc : c.1 < n ∧ c.2 < n)
    (hadj : OnlyAdjSwapUnsorted n pref) (hnred : ¬ IsRedundant pref c) :
    max c.1 c.2 = min c.1 c.2 + 1 ∧ compSpan c = 1 := by
  have ⟨b, hb⟩ : ∃ b : Nat → Bool,
      run pref (boolToNatVec b) (max c.1 c.2) < run pref (boolToNatVec b) (min c.1 c.2) :=
    Classical.byContradiction fun hno => hnred fun b =>
      Classical.byContradiction fun hlt => hno ⟨b, by omega⟩
  have hmem := mem_outputSet_of_run n pref b
  let y : Nat → Bool := fun k => decide (run pref (boolToNatVec b) k = 1)
  have hy : ∀ k, boolToNatVec y k = run pref (boolToNatVec b) k :=
    boolToNatVec_runBool pref b
  rcases hadj y hmem with hys | ⟨k, _, hyk⟩
  · have hle := hys (min c.1 c.2) (max c.1 c.2) (by omega) (by omega)
    rw [hy, hy] at hle
    omega
  · rw [← hy, ← hy, hyk _ (by omega), hyk _ (by omega)] at hb
    have ⟨hmin, hmax, hsp⟩ := comp_eq_adj_of_fires_adjSwap hb
    exact ⟨by omega, hsp⟩

/-- Last-layer span-1 theorem for `hd = 2` adjacent-swap witnesses: if every
comparator in `last` is non-redundant after `pref` (whose unsorted outputs are
only `adjSwapVec k`), then `HasSpanBound 1 last`. -/
theorem span_bound_last_layer_adj {n : Nat} {pref last : List (Nat × Nat)}
    (hL : IsNetwork n last)
    (hadj : OnlyAdjSwapUnsorted n pref)
    (hnred : ∀ c ∈ last, ¬ IsRedundant pref c) :
    HasSpanBound 1 last := by
  intro c hc
  have ⟨h1, h2, _⟩ := hL c hc
  rw [(span_one_of_not_redundant_adj ⟨h1, h2⟩ hadj (hnred c hc)).2]
  exact Nat.le_refl 1

/-- General last-layer reduction for `hd = 2` adjacent-swap prefixes: if
`pref ++ last` sorts with `depth n (pref ++ last) ≤ d` and `OnlyAdjSwapUnsorted n pref`,
then keeping only span-1 comparators yields a sub-layer `last'` with
`HasSpanBound 1 last'`, `last'.length ≤ last.length`, `depth n (pref ++ last') ≤ d`,
`PairwiseDisjoint last'` (when `last` is pairwise disjoint), and `Sorts n (pref ++ last')`. -/
theorem exists_adj_last_layer {n d : Nat} {pref last : List (Nat × Nat)}
    (hL : IsNetwork n last) (hpd : PairwiseDisjoint last)
    (hadj : OnlyAdjSwapUnsorted n pref) (hs : Sorts n (pref ++ last))
    (hd : depth n (pref ++ last) ≤ d) :
    ∃ last' : List (Nat × Nat),
      IsNetwork n last' ∧
      PairwiseDisjoint last' ∧
      HasSpanBound 1 last' ∧
      last'.length ≤ last.length ∧
      depth n (pref ++ last') ≤ d ∧
      Sorts n (pref ++ last') := by
  let p : Nat × Nat → Bool := fun c => decide (compSpan c = 1)
  let last' := last.filter p
  have hL' : IsNetwork n last' := fun c hc => hL c (List.mem_filter.mp hc).1
  have hpd' : PairwiseDisjoint last' := List.Pairwise.filter p hpd
  have hsp' : HasSpanBound 1 last' := by
    intro c hc
    have hp := (List.mem_filter.mp hc).2
    simp only [p, decide_eq_true_eq] at hp
    omega
  have hlen' : last'.length ≤ last.length := List.length_filter_le p last
  have hd' : depth n (pref ++ last') ≤ d := by
    refine Nat.le_trans ?_ hd
    rw [depth_le_iff]
    intro k hk
    refine Nat.le_trans ?_ (steps_le_depth (pref ++ last) hk)
    simp only [steps_eq_stepsFrom, stepsFrom_append]
    exact stepsFrom_filter_le p last _ _ (fun _ => Nat.le_refl _) k
  have hs' : Sorts n (pref ++ last') := by
    rw [sorts_iff_sortsOn_outputSet hL']
    have hso := (sorts_iff_sortsOn_outputSet hL).mp hs
    intro b hb i j hij hj
    have hv : IsSortedOn n (boolToNatVec b) ∨ ∃ k, ∀ w < n, boolToNatVec b w = adjSwapVec k w :=
      (hadj b hb).imp_right fun ⟨k, _, hk⟩ => ⟨k, hk⟩
    rw [run_filter_span_one_eq hL (boolToNatVec b) hv i (by omega),
      run_filter_span_one_eq hL (boolToNatVec b) hv j hj]
    exact hso b hb i j hij hj
  exact ⟨last', hL', hpd', hsp', hlen', hd', hs'⟩

/-- Every missing adjacent pair `k ∈ missingAdj n pref` forces a span-1 comparator
between `k` and `k + 1` in any sorting suffix `last`. -/
theorem exists_adj_in_suffix_of_missingAdj {n k : Nat} {pref last : List (Nat × Nat)}
    (hn : IsNetwork n (pref ++ last)) (hs : Sorts n (pref ++ last))
    (hm : k ∈ missingAdj n pref) :
    ∃ c ∈ last, min c.1 c.2 = k ∧ max c.1 c.2 = k + 1 ∧ compSpan c = 1 := by
  have hmem := mem_orient_suffix_of_missingAdj hn hs hm
  let ⟨c, hc, hce⟩ := List.mem_map.mp hmem
  have hmin : min c.1 c.2 = k := congrArg Prod.fst hce
  have hmax : max c.1 c.2 = k + 1 := congrArg Prod.snd hce
  exact ⟨c, hc, hmin, hmax, by simp [compSpan, hmin, hmax]⟩

/-! ### 3. Bit-sliced `3^p * 2^(n - 2p)` leading-layer kernel verifier & `n = 14..17` bounds -/

/-- Replicate a `len`-bit word three times in positions `[0, len)`, `[len, 2*len)`, `[2*len, 3*len)`. -/
def tripleWord (len w : Nat) : Nat :=
  w ||| (w <<< len) ||| (w <<< (2 * len))

/-- Replicate a `len`-bit word twice in positions `[0, len)` and `[len, 2*len)`. -/
def doubleWord (len w : Nat) : Nat :=
  w ||| (w <<< len)

/-- Expand bit-sliced wire words by the `3` sorted pairs `(0,0), (0,1), (1,1)`
for each comparator in a pairwise-disjoint leading layer. -/
def expandPairsSlice (ws : List Nat) (len : Nat) : List (Nat × Nat) → List Nat × Nat
  | [] => (ws, len)
  | c :: cs =>
    let i := min c.1 c.2
    let j := max c.1 c.2
    let ws' := ws.map (tripleWord len)
    let hi := ((1 <<< len) - 1) <<< (2 * len)
    let midHi := ((1 <<< (2 * len)) - 1) <<< len
    expandPairsSlice ((ws'.set i hi).set j midHi) (3 * len) cs

/-- Expand bit-sliced wire words by the `2` values `{0, 1}` for each unpaired wire. -/
def expandSinglesSlice (ws : List Nat) (len : Nat) : List Nat → List Nat × Nat
  | [] => (ws, len)
  | u :: us =>
    let ws' := (ws.map (doubleWord len)).set u (((1 <<< len) - 1) <<< len)
    expandSinglesSlice ws' (2 * len) us

/-- Construct `n` bit-sliced `Nat` words of width `3^p * 2^(n - 2p)` covering
every Boolean assignment on `n` wires that satisfies `ObeysLayer first`. -/
def initWiresLeading (n : Nat) (first : List (Nat × Nat)) : List Nat × Nat :=
  let unpaired := (List.range n).filter (fun w => !isPaired first w)
  let p := expandPairsSlice (List.replicate n 0) 1 first
  expandSinglesSlice p.1 p.2 unpaired

/-- Bit-sliced verifier checking `rest` on the `3^p * 2^(n - 2p)` states
obeying the leading layer `first`. -/
def checkBitSlicedSplit (n : Nat) (first rest : List (Nat × Nat)) : Bool :=
  isSortedSlice (runSlice rest (initWiresLeading n first).1)

/-- Automatic leading-layer `3^p * 2^(n - 2p)` bit-sliced verifier. -/
def checkBitSlicedLeading (n : Nat) (net : List (Nat × Nat)) : Bool :=
  let p := splitLeading net
  checkBitSlicedSplit n p.1 p.2

private theorem getD_set_eq_cb (xs : List Nat) {i : Nat} (hi : i < xs.length) (v : Nat) :
    (xs.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne_cb (xs : List Nat) {i k : Nat} (hne : k ≠ i) (v : Nat) :
    (xs.set i v).getD k 0 = xs.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem getD_map_cb (f : Nat → Nat) (xs : List Nat) {k : Nat} (hk : k < xs.length) :
    (xs.map f).getD k 0 = f (xs.getD k 0) := by
  simp [List.getD_eq_getElem?_getD, hk]

private theorem shiftLeft_ones_lt (a b : Nat) :
    ((1 <<< a) - 1) <<< b < 2 ^ (a + b) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos a; omega) (Nat.two_pow_pos b)

private theorem testBit_shiftLeft_ones (a b m : Nat) :
    (((1 <<< a) - 1) <<< b).testBit m = (decide (b ≤ m) && decide (m - b < a)) := by
  rw [Nat.testBit_shiftLeft, testBit_one_shiftLeft_sub_one]

private theorem tripleWord_lt {len w : Nat} (hw : w < 2 ^ len) :
    tripleWord len w < 2 ^ (3 * len) := by
  unfold tripleWord
  have h0 : w < 2 ^ (3 * len) :=
    Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : w <<< len < 2 ^ (3 * len) := by
    rw [Nat.shiftLeft_eq]
    have hmul : w * 2 ^ len < 2 ^ len * 2 ^ len :=
      Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos len)
    rw [← Nat.pow_add] at hmul
    exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : w <<< (2 * len) < 2 ^ (3 * len) := by
    rw [Nat.shiftLeft_eq]
    have hmul : w * 2 ^ (2 * len) < 2 ^ len * 2 ^ (2 * len) :=
      Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos (2 * len))
    rwa [← Nat.pow_add, show len + 2 * len = 3 * len by omega] at hmul
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2

private theorem doubleWord_lt {len w : Nat} (hw : w < 2 ^ len) :
    doubleWord len w < 2 ^ (2 * len) := by
  unfold doubleWord
  have h0 : w < 2 ^ (2 * len) :=
    Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : w <<< len < 2 ^ (2 * len) := by
    rw [Nat.shiftLeft_eq]
    have hmul : w * 2 ^ len < 2 ^ len * 2 ^ len :=
      Nat.mul_lt_mul_of_pos_right hw (Nat.two_pow_pos len)
    rwa [← Nat.pow_add, show len + len = 2 * len by omega] at hmul
  exact Nat.or_lt_two_pow h0 h1

private theorem testBit_tripleWord_0 {len w m : Nat} (hm : m < len) :
    (tripleWord len w).testBit m = w.testBit m := by
  simp only [tripleWord, Nat.testBit_or, Nat.testBit_shiftLeft,
    decide_eq_false (show ¬(len ≤ m) by omega),
    decide_eq_false (show ¬(2 * len ≤ m) by omega),
    Bool.false_and, Bool.or_false]

private theorem testBit_tripleWord_1 {len w m : Nat} (hw : w < 2 ^ len) (hm : m < len) :
    (tripleWord len w).testBit (m + len) = w.testBit m := by
  have hz : w.testBit (m + len) = false :=
    testBit_false_of_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [tripleWord, Nat.testBit_or, Nat.testBit_shiftLeft, hz,
    decide_eq_true (show len ≤ m + len by omega),
    decide_eq_false (show ¬(2 * len ≤ m + len) by omega),
    show m + len - len = m by omega,
    Bool.false_or, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem testBit_tripleWord_2 {len w m : Nat} (hw : w < 2 ^ len) :
    (tripleWord len w).testBit (m + 2 * len) = w.testBit m := by
  have hz1 : w.testBit (m + 2 * len) = false :=
    testBit_false_of_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
  have hz2 : w.testBit (m + 2 * len - len) = false :=
    testBit_false_of_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [tripleWord, Nat.testBit_or, Nat.testBit_shiftLeft, hz1, hz2,
    decide_eq_true (show 2 * len ≤ m + 2 * len by omega),
    show m + 2 * len - 2 * len = m by omega,
    Bool.and_false, Bool.false_or, Bool.true_and]

private theorem testBit_doubleWord_0 {len w m : Nat} (hm : m < len) :
    (doubleWord len w).testBit m = w.testBit m := by
  simp only [doubleWord, Nat.testBit_or, Nat.testBit_shiftLeft,
    decide_eq_false (show ¬(len ≤ m) by omega), Bool.false_and, Bool.or_false]

private theorem testBit_doubleWord_1 {len w m : Nat} (hw : w < 2 ^ len) :
    (doubleWord len w).testBit (m + len) = w.testBit m := by
  have hz : w.testBit (m + len) = false :=
    testBit_false_of_lt_two_pow (Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by omega) (by omega)))
  simp only [doubleWord, Nat.testBit_or, Nat.testBit_shiftLeft, hz,
    decide_eq_true (show len ≤ m + len by omega),
    show m + len - len = m by omega, Bool.false_or, Bool.true_and]

private theorem expandPairsSlice_len (ws : List Nat) (len : Nat) (cs : List (Nat × Nat)) :
    (expandPairsSlice ws len cs).1.length = ws.length ∧
      (expandPairsSlice ws len cs).2 = 3 ^ cs.length * len := by
  induction cs generalizing ws len with
  | nil => simp [expandPairsSlice]
  | cons c cs ih =>
    simp only [expandPairsSlice, List.length_cons, Nat.pow_succ]
    have ⟨h1, h2⟩ := ih (((ws.map (tripleWord len)).set (min c.1 c.2) (((1 <<< len) - 1) <<< (2 * len))).set
      (max c.1 c.2) (((1 <<< (2 * len)) - 1) <<< len)) (3 * len)
    simp only [List.length_set, List.length_map] at h1
    exact ⟨h1, by rw [h2, ← Nat.mul_assoc]⟩

private theorem expandSinglesSlice_len (ws : List Nat) (len : Nat) (us : List Nat) :
    (expandSinglesSlice ws len us).1.length = ws.length ∧
      (expandSinglesSlice ws len us).2 = 2 ^ us.length * len := by
  induction us generalizing ws len with
  | nil => simp [expandSinglesSlice]
  | cons u us ih =>
    simp only [expandSinglesSlice, List.length_cons, Nat.pow_succ]
    have ⟨h1, h2⟩ := ih ((ws.map (doubleWord len)).set u (((1 <<< len) - 1) <<< len)) (2 * len)
    simp only [List.length_set, List.length_map] at h1
    exact ⟨h1, by rw [h2, ← Nat.mul_assoc]⟩

private theorem expandPairsSlice_cover {n : Nat} {b : Nat → Bool} (cs : List (Nat × Nat)) :
    ∀ (ws : List Nat) (len : Nat) (S : Nat → Prop),
      ws.length = n →
      (∀ k < n, ws.getD k 0 < 2 ^ len) →
      IsNetwork n cs →
      PairwiseDisjoint cs →
      (∀ c ∈ cs, ¬S c.1 ∧ ¬S c.2) →
      ObeysLayer cs b →
      (∃ m < len, ∀ k < n, S k → (ws.getD k 0).testBit m = b k) →
      (∀ k < n, ((expandPairsSlice ws len cs).1).getD k 0 < 2 ^ (expandPairsSlice ws len cs).2) ∧
        (∃ m < (expandPairsSlice ws len cs).2, ∀ k < n,
          (S k ∨ ∃ c ∈ cs, k = c.1 ∨ k = c.2) →
            (((expandPairsSlice ws len cs).1).getD k 0).testBit m = b k) := by
  induction cs with
  | nil =>
    intro ws len S _ hlt _ _ _ _ ⟨m, hm, hcov⟩
    exact ⟨hlt, m, hm, fun k hk h => hcov k hk (by simpa using h)⟩
  | cons c cs ih =>
    intro ws len S hlen hlt hn hpd hfresh hob ⟨m, hm, hcov⟩
    have ⟨⟨hc1, hc2, hcne⟩, hcsn⟩ := isNetwork_cons.mp hn
    rcases List.pairwise_cons.mp hpd with ⟨hhead, htail⟩
    have ⟨hns1, hns2⟩ := hfresh c (by simp)
    let i := min c.1 c.2
    let j := max c.1 c.2
    have hi : i < n := by omega
    have hj : j < n := by omega
    have hij : i ≠ j := by omega
    have hnsi : ¬S i := by
      simp only [i]; rcases Nat.le_total c.1 c.2 with h | h <;>
        simp [Nat.min_eq_left, Nat.min_eq_right, h, hns1, hns2]
    have hnsj : ¬S j := by
      simp only [j]; rcases Nat.le_total c.1 c.2 with h | h <;>
        simp [Nat.max_eq_left, Nat.max_eq_right, h, hns1, hns2]
    let hiW := ((1 <<< len) - 1) <<< (2 * len)
    let midHiW := ((1 <<< (2 * len)) - 1) <<< len
    let ws1 := ws.map (tripleWord len)
    let ws2 := (ws1.set i hiW).set j midHiW
    have hlen1 : ws1.length = n := by simp [ws1, hlen]
    have hlen2 : ws2.length = n := by simp [ws2, hlen1]
    have hget_j : ws2.getD j 0 = midHiW :=
      getD_set_eq_cb _ (by simp [hlen1, hj]) _
    have hget_i : ws2.getD i 0 = hiW := by
      rw [getD_set_ne_cb _ hij, getD_set_eq_cb _ (by simp [hlen1, hi])]
    have hget_o : ∀ k < n, k ≠ i → k ≠ j → ws2.getD k 0 = tripleWord len (ws.getD k 0) := by
      intro k hk hki hkj
      rw [getD_set_ne_cb _ hkj, getD_set_ne_cb _ hki, getD_map_cb _ _ (by omega)]
    have hlt2 : ∀ k < n, ws2.getD k 0 < 2 ^ (3 * len) := by
      intro k hk
      by_cases hkj : k = j
      · subst hkj; rw [hget_j]
        simpa [show 2 * len + len = 3 * len by omega] using shiftLeft_ones_lt (2 * len) len
      · by_cases hki : k = i
        · subst hki; rw [hget_i]
          simpa [show len + 2 * len = 3 * len by omega] using shiftLeft_ones_lt len (2 * len)
        · rw [hget_o k hk hki hkj]; exact tripleWord_lt (hlt k hk)
    let S' : Nat → Prop := fun k => S k ∨ k = c.1 ∨ k = c.2
    have hcov2 : ∃ m' < 3 * len, ∀ k < n, S' k → (ws2.getD k 0).testBit m' = b k := by
      cases hbi : b i <;> cases hbj : b j
      · refine ⟨m, by omega, fun k hk hsk => ?_⟩
        by_cases hkj : k = j
        · subst hkj; rw [hget_j, testBit_shiftLeft_ones, hbj]
          simp [decide_eq_false (show ¬(len ≤ m) by omega)]
        · by_cases hki : k = i
          · subst hki; rw [hget_i, testBit_shiftLeft_ones, hbi]
            simp [decide_eq_false (show ¬(2 * len ≤ m) by omega)]
          · rw [hget_o k hk hki hkj, testBit_tripleWord_0 hm]
            exact hcov k hk (by rcases hsk with h | h | h; exact h; omega; omega)
      · refine ⟨m + len, by omega, fun k hk hsk => ?_⟩
        by_cases hkj : k = j
        · subst hkj; rw [hget_j, testBit_shiftLeft_ones, hbj,
            decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
        · by_cases hki : k = i
          · subst hki; rw [hget_i, testBit_shiftLeft_ones, hbi]
            simp [decide_eq_false (show ¬(2 * len ≤ m + len) by omega)]
          · rw [hget_o k hk hki hkj, testBit_tripleWord_1 (hlt k hk) hm]
            exact hcov k hk (by rcases hsk with h | h | h; exact h; omega; omega)
      · exact absurd (hob c (by simp) hbi) (by rw [hbj]; decide)
      · refine ⟨m + 2 * len, by omega, fun k hk hsk => ?_⟩
        by_cases hkj : k = j
        · subst hkj; rw [hget_j, testBit_shiftLeft_ones, hbj]
          simp [decide_eq_true (show len ≤ m + 2 * len by omega),
            decide_eq_true (show m + 2 * len - len < 2 * len by omega)]
        · by_cases hki : k = i
          · subst hki; rw [hget_i, testBit_shiftLeft_ones, hbi,
              decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
          · rw [hget_o k hk hki hkj, testBit_tripleWord_2 (hlt k hk)]
            exact hcov k hk (by rcases hsk with h | h | h; exact h; omega; omega)
    have hfresh' : ∀ d ∈ cs, ¬S' d.1 ∧ ¬S' d.2 := by
      intro d hd
      have hcd := hhead d hd
      have hfd := hfresh d (by simp [hd])
      unfold DisjointComp at hcd
      exact ⟨fun h => by rcases h with h | h | h; exact hfd.1 h; exact hcd.1 h.symm; exact hcd.2.2.1 h.symm,
             fun h => by rcases h with h | h | h; exact hfd.2 h; exact hcd.2.1 h.symm; exact hcd.2.2.2 h.symm⟩
    have hob' : ObeysLayer cs b := fun d hd => hob d (by simp [hd])
    have ⟨hres_lt, m', hm', hres_cov⟩ := ih ws2 (3 * len) S' hlen2 hlt2 hcsn htail hfresh' hob' hcov2
    refine ⟨hres_lt, m', hm', fun k hk hmem => hres_cov k hk ?_⟩
    rcases hmem with h | ⟨d, hd, hkd⟩
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact Or.inl (Or.inr hkd)
      · exact Or.inr ⟨d, hd, hkd⟩

private theorem expandSinglesSlice_cover {n : Nat} {b : Nat → Bool} (us : List Nat) :
    ∀ (ws : List Nat) (len : Nat) (S : Nat → Prop),
      ws.length = n →
      (∀ k < n, ws.getD k 0 < 2 ^ len) →
      (∀ u ∈ us, u < n ∧ ¬S u) →
      us.Nodup →
      (∃ m < len, ∀ k < n, S k → (ws.getD k 0).testBit m = b k) →
      ∃ m < (expandSinglesSlice ws len us).2, ∀ k < n,
        (S k ∨ k ∈ us) → (((expandSinglesSlice ws len us).1).getD k 0).testBit m = b k := by
  induction us with
  | nil =>
    intro ws len S _ _ _ _ ⟨m, hm, hcov⟩
    exact ⟨m, hm, fun k hk h => hcov k hk (by simpa using h)⟩
  | cons u us ih =>
    intro ws len S hlen hlt hfresh hnd ⟨m, hm, hcov⟩
    have ⟨hu, hnsu⟩ := hfresh u (by simp)
    rcases List.pairwise_cons.mp hnd with ⟨hnot, hnd'⟩
    let hiW := ((1 <<< len) - 1) <<< len
    let ws1 := (ws.map (doubleWord len)).set u hiW
    have hlen1 : ws1.length = n := by simp [ws1, hlen]
    have hget_u : ws1.getD u 0 = hiW := getD_set_eq_cb _ (by simp [hlen, hu]) _
    have hget_o : ∀ k < n, k ≠ u → ws1.getD k 0 = doubleWord len (ws.getD k 0) := by
      intro k hk hku
      rw [getD_set_ne_cb _ hku, getD_map_cb _ _ (by omega)]
    have hlt1 : ∀ k < n, ws1.getD k 0 < 2 ^ (2 * len) := by
      intro k hk
      by_cases hku : k = u
      · subst hku; rw [hget_u]
        simpa [show len + len = 2 * len by omega] using shiftLeft_ones_lt len len
      · rw [hget_o k hk hku]; exact doubleWord_lt (hlt k hk)
    let S' : Nat → Prop := fun k => S k ∨ k = u
    have hcov1 : ∃ m' < 2 * len, ∀ k < n, S' k → (ws1.getD k 0).testBit m' = b k := by
      cases hbu : b u
      · refine ⟨m, by omega, fun k hk hsk => ?_⟩
        by_cases hku : k = u
        · subst hku; rw [hget_u, testBit_shiftLeft_ones, hbu]
          simp [decide_eq_false (show ¬(len ≤ m) by omega)]
        · rw [hget_o k hk hku, testBit_doubleWord_0 hm]
          exact hcov k hk (hsk.resolve_right hku)
      · refine ⟨m + len, by omega, fun k hk hsk => ?_⟩
        by_cases hku : k = u
        · subst hku; rw [hget_u, testBit_shiftLeft_ones, hbu,
            decide_eq_true (by omega), decide_eq_true (by omega)]; rfl
        · rw [hget_o k hk hku, testBit_doubleWord_1 (hlt k hk)]
          exact hcov k hk (hsk.resolve_right hku)
    have hfresh' : ∀ v ∈ us, v < n ∧ ¬S' v := by
      intro v hv
      have hfv := hfresh v (by simp [hv])
      exact ⟨hfv.1, fun h => h.elim hfv.2 (fun heq => hnot v hv heq.symm)⟩
    have ⟨m', hm', hres⟩ := ih ws1 (2 * len) S' hlen1 hlt1 hfresh' hnd' hcov1
    refine ⟨m', hm', fun k hk hmem => hres k hk ?_⟩
    rcases hmem with h | h
    · exact Or.inl (Or.inl h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h

/-- Exact state width `3^p * 2^(n - 2p)` of `initWiresLeading`. -/
theorem initWiresLeading_width {n : Nat} {first : List (Nat × Nat)}
    (hf : IsNetwork n first) (hd : PairwiseDisjoint first) :
    (initWiresLeading n first).2 = 3 ^ first.length * 2 ^ (n - 2 * first.length) := by
  simp only [initWiresLeading]
  have hp := expandPairsSlice_len (List.replicate n 0) 1 first
  have hs := expandSinglesSlice_len
    (expandPairsSlice (List.replicate n 0) 1 first).1
    (expandPairsSlice (List.replicate n 0) 1 first).2
    ((List.range n).filter (fun w => !isPaired first w))
  rw [hs.2, hp.2, Nat.mul_one, Nat.mul_comm]
  have hlm := leadingMasks_length hf hd
  simp only [leadingMasks, expandSingles_length, expandPairs_length,
    List.length_singleton, Nat.mul_one] at hlm
  rw [Nat.mul_comm] at hlm
  exact hlm

/-- Exact coverage specification of `initWiresLeading`. -/
theorem initWiresLeading_spec {n : Nat} {first : List (Nat × Nat)}
    (hf : IsNetwork n first) (hd : PairwiseDisjoint first) :
    (initWiresLeading n first).1.length = n ∧
    (initWiresLeading n first).2 = 3 ^ first.length * 2 ^ (n - 2 * first.length) ∧
    ∀ b : Nat → Bool, ObeysLayer first b →
      ∃ m < (initWiresLeading n first).2,
        ∀ k < n, ((initWiresLeading n first).1.getD k 0).testBit m = b k := by
  have hp := expandPairsSlice_len (List.replicate n 0) 1 first
  have hs := expandSinglesSlice_len
    (expandPairsSlice (List.replicate n 0) 1 first).1
    (expandPairsSlice (List.replicate n 0) 1 first).2
    ((List.range n).filter (fun w => !isPaired first w))
  refine ⟨by simp [initWiresLeading, hs.1, hp.1], initWiresLeading_width hf hd, ?_⟩
  intro b hob
  have hrep_lt : ∀ k < n, (List.replicate n 0).getD k 0 < 2 ^ 1 := by
    intro k hk; simp [List.getD_eq_getElem?_getD, hk]
  have ⟨hlt1, hm1⟩ := expandPairsSlice_cover first (List.replicate n 0) 1 (fun _ => False)
    (List.length_replicate) hrep_lt hf hd (fun _ _ => ⟨id, id⟩) hob
    ⟨0, by omega, fun _ _ h => False.elim h⟩
  let Sp : Nat → Prop := fun k => False ∨ ∃ c ∈ first, k = c.1 ∨ k = c.2
  let unpaired := (List.range n).filter (fun w => !isPaired first w)
  have hfresh : ∀ w ∈ unpaired, w < n ∧ ¬Sp w := by
    intro w hw
    simp only [unpaired, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hw
    refine ⟨hw.1, fun hsp => ?_⟩
    rcases hsp with h | ⟨c, hc, hwc⟩
    · exact h
    · have ht : isPaired first w = true := by
        simp only [isPaired, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨c, hc, by omega⟩
      rw [ht] at hw; cases hw.2
  have ⟨m, hm, hcov⟩ := expandSinglesSlice_cover unpaired _ _ Sp
    (by simpa [List.length_replicate] using hp.1) hlt1 hfresh
    (List.Pairwise.filter _ List.nodup_range) hm1
  refine ⟨m, hm, fun k hk => hcov k hk ?_⟩
  by_cases hpk : isPaired first k = true
  · simp only [isPaired, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hpk
    let ⟨c, hc, hck⟩ := hpk
    exact Or.inl (Or.inr ⟨c, hc, by omega⟩)
  · right
    simp only [unpaired, List.mem_filter, List.mem_range, Bool.not_eq_true']
    exact ⟨hk, by cases h : isPaired first k <;> simp_all⟩

private theorem applySlice_spec_cb {n : Nat} {ws : List Nat} (hlen : ws.length = n)
    {c : Nat × Nat} (hc : c.1 < n ∧ c.2 < n ∧ c.1 ≠ c.2) (m : Nat) :
    ∀ k < n, (if ((applySlice ws c).getD k 0).testBit m then 1 else 0) =
      applyComparator (fun r => if (ws.getD r 0).testBit m then 1 else 0) c k := by
  intro k hk
  dsimp only [applySlice, applyComparator]
  let i := min c.1 c.2
  let j := max c.1 c.2
  have hi : i < n := by omega
  have hj : j < n := by omega
  have hij : i ≠ j := by omega
  change (if (((ws.set i (ws.getD i 0 &&& ws.getD j 0)).set j (ws.getD i 0 ||| ws.getD j 0)).getD k 0).testBit m then 1 else 0) =
    if k = i then min (if (ws.getD i 0).testBit m then 1 else 0) (if (ws.getD j 0).testBit m then 1 else 0)
    else if k = j then max (if (ws.getD i 0).testBit m then 1 else 0) (if (ws.getD j 0).testBit m then 1 else 0)
    else if (ws.getD k 0).testBit m then 1 else 0
  by_cases hkj : k = j
  · rw [hkj, getD_set_eq_cb _ (by simp [hlen, hj]), Nat.testBit_or]
    have hji : j ≠ i := hij.symm
    simp only [hji, ite_false, ite_true]
    cases (ws.getD i 0).testBit m <;> cases (ws.getD j 0).testBit m <;> decide
  · rw [getD_set_ne_cb _ hkj]
    by_cases hki : k = i
    · rw [hki, getD_set_eq_cb _ (by omega), Nat.testBit_and]
      simp only [ite_true]
      cases (ws.getD i 0).testBit m <;> cases (ws.getD j 0).testBit m <;> decide
    · rw [getD_set_ne_cb _ hki]
      simp only [hki, hkj, ite_false]

private theorem runSlice_spec_cb {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    ∀ (ws : List Nat), ws.length = n →
      (runSlice net ws).length = n ∧
      ∀ m k, k < n →
        (if ((runSlice net ws).getD k 0).testBit m then 1 else 0) =
          run net (fun r => if (ws.getD r 0).testBit m then 1 else 0) k := by
  induction net with
  | nil => intro ws hlen; exact ⟨hlen, fun _ _ _ => rfl⟩
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := isNetwork_cons.mp hn
    intro ws hlen
    have hlen' : (applySlice ws c).length = n := by simp [applySlice, hlen]
    let ⟨hl, hv⟩ := ih hcs (applySlice ws c) hlen'
    refine ⟨hl, fun m k hk => ?_⟩
    simp only [runSlice, List.foldl_cons, run_cons]
    change (if ((runSlice cs (applySlice ws c)).getD k 0).testBit m then 1 else 0) = _
    rw [hv m k hk]
    exact run_congr_lt hcs (applySlice_spec_cb hlen hc m) k hk

private theorem isSortedSlice_sound_cb : ∀ (ws : List Nat),
    isSortedSlice ws = true →
      ∀ i, i + 1 < ws.length → ∀ m,
        (ws.getD i 0).testBit m = true → (ws.getD (i + 1) 0).testBit m = true
  | [], _, _, hi, _, _ => by simp at hi
  | [_], _, _, hi, _, _ => by simp at hi
  | a :: b :: rest, h, i, hi, m, hbi => by
    simp only [isSortedSlice, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hbi ⊢
      have ht := congrArg (fun x => x.testBit m) h.1
      rwa [Nat.testBit_and, hbi, Bool.true_and] at ht
    | succ r =>
      simp only [List.getD_cons_succ] at hbi ⊢
      exact isSortedSlice_sound_cb (b :: rest) h.2 r (by simp at hi ⊢; omega) m hbi

private theorem isSortedOn_of_adj {n : Nat} {v : Nat → Nat}
    (hadj : ∀ i, i + 1 < n → v i ≤ v (i + 1)) : IsSortedOn n v := by
  intro i j hij hj
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi; exact Nat.le_refl _
  | succ r ih =>
    by_cases h : i ≤ r
    · exact Nat.le_trans (ih h (by omega)) (hadj r hj)
    · have hi : i = r + 1 := by omega
      subst hi; exact Nat.le_refl _

/-- Soundness of the explicit-split `3^p * 2^(n - 2p)` bit-sliced verifier. -/
theorem sorts_of_checkBitSlicedSplit {n : Nat} {first rest : List (Nat × Nat)}
    (hf : IsNetwork n first) (hr : IsNetwork n rest) (hd : PairwiseDisjoint first)
    (hs : checkBitSlicedSplit n first rest = true) : Sorts n (first ++ rest) := by
  rw [sorts_iff_leading_layer n hd]
  intro b hob
  let ⟨hlen0, _, hcov⟩ := initWiresLeading_spec hf hd
  let ⟨m, _, hagree⟩ := hcov b hob
  let ⟨hlen1, hval1⟩ := runSlice_spec_cb hr (initWiresLeading n first).1 hlen0
  have hag : ∀ r < n, (if ((initWiresLeading n first).1.getD r 0).testBit m then 1 else 0) =
      boolToNatVec b r := fun r hr' => by simp only [boolToNatVec, hagree r hr']
  apply isSortedOn_of_adj
  intro i hi
  rw [← run_congr_lt hr hag i (by omega), ← run_congr_lt hr hag (i + 1) hi,
    ← hval1 m i (by omega), ← hval1 m (i + 1) hi]
  cases hbi : ((runSlice rest (initWiresLeading n first).1).getD i 0).testBit m
  · simp
  · rw [isSortedSlice_sound_cb _ hs i (by omega) m hbi]
    exact Nat.le_refl 1

private theorem splitLeadingAux_isNetwork {n : Nat} :
    ∀ (used : List Nat) (net : List (Nat × Nat)), IsNetwork n net →
      IsNetwork n (splitLeadingAux used net).1 ∧ IsNetwork n (splitLeadingAux used net).2
  | _, [], _ => ⟨isNetwork_nil n, isNetwork_nil n⟩
  | used, c :: cs, hn => by
    have ⟨hc, hcs⟩ := isNetwork_cons.mp hn
    have ⟨h1, h2⟩ := splitLeadingAux_isNetwork (c.1 :: c.2 :: used) cs hcs
    simp only [splitLeadingAux]
    split
    · exact ⟨isNetwork_cons.mpr ⟨hc, h1⟩, h2⟩
    · exact ⟨h1, isNetwork_cons.mpr ⟨hc, h2⟩⟩

/-- Soundness of the automatic `3^p * 2^(n - 2p)` bit-sliced verifier. -/
theorem sorts_of_checkBitSlicedLeading {n : Nat} {net : List (Nat × Nat)}
    (hn : checkIsNetwork n net = true) (hs : checkBitSlicedLeading n net = true) :
    Sorts n net := by
  have hnet := isNetwork_of_check hn
  have ⟨hf, hr⟩ := splitLeadingAux_isNetwork [] net hnet
  have hsp := sorts_of_checkBitSlicedSplit hf hr (splitLeading_pairwise net) hs
  intro v i j hij hj
  rw [← splitLeading_run net v]
  exact hsp v i j hij hj

/-- Combined Pareto `(s, d)` upper bound: a single network of size `≤ s` and depth `≤ d`. -/
def ParetoUpperBound (n s d : Nat) : Prop :=
  ∃ net : List (Nat × Nat), IsNetwork n net ∧ Sorts n net ∧ net.length ≤ s ∧ depth n net ≤ d

theorem pareto_upper_of_checkLeading {n s d : Nat} (net : List (Nat × Nat))
    (hn : checkIsNetwork n net = true)
    (hs : checkBitSlicedLeading n net = true)
    (hl : net.length ≤ s) (hd : depth n net ≤ d) : ParetoUpperBound n s d :=
  ⟨net, isNetwork_of_check hn, sorts_of_checkBitSlicedLeading hn hs, hl, hd⟩

theorem size_upper_of_checkLeading {n L : Nat} (net : List (Nat × Nat))
    (hn : checkIsNetwork n net = true)
    (hs : checkBitSlicedLeading n net = true)
    (hl : net.length ≤ L) : SizeUpperBound n L :=
  ⟨net, isNetwork_of_check hn, sorts_of_checkBitSlicedLeading hn hs, hl⟩

theorem depth_upper_of_checkLeading {n D : Nat} (net : List (Nat × Nat))
    (hn : checkIsNetwork n net = true)
    (hs : checkBitSlicedLeading n net = true)
    (hd : depth n net ≤ D) : DepthUpperBound n D :=
  ⟨net, isNetwork_of_check hn, sorts_of_checkBitSlicedLeading hn hs, hd⟩

/-- Best-known size `n = 14` sorting network (size 51, depth 10; `p = 7`, `3^7 = 2,187` states). -/
def witnessNet14Size : List (Nat × Nat) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13),
   (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13),
   (0, 4), (1, 2), (3, 7), (5, 8), (6, 10), (9, 13), (11, 12),
   (0, 6), (1, 5), (3, 9), (4, 10), (7, 13), (8, 12),
   (2, 10), (3, 11), (4, 6), (7, 9),
   (1, 3), (2, 8), (5, 11), (6, 7), (10, 12),
   (1, 4), (2, 6), (3, 5), (7, 11), (8, 10), (9, 12),
   (2, 4), (3, 6), (5, 8), (7, 10), (9, 11),
   (3, 4), (5, 6), (7, 8), (9, 10),
   (6, 7)]

/-- Optimal-depth `n = 14` sorting network (size 52, depth 9; `p = 7`, `3^7 = 2,187` states). -/
def witnessNet14Depth : List (Nat × Nat) :=
  [(0, 1), (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13),
   (0, 2), (1, 3), (4, 8), (5, 9), (10, 12), (11, 13),
   (0, 10), (1, 6), (2, 11), (3, 13), (5, 8), (7, 12),
   (1, 4), (2, 8), (3, 6), (5, 11), (7, 10), (9, 12),
   (0, 1), (3, 9), (4, 10), (5, 7), (6, 8), (12, 13),
   (1, 5), (2, 4), (3, 7), (6, 10), (8, 12), (9, 11),
   (1, 2), (3, 5), (4, 6), (7, 9), (8, 10), (11, 12),
   (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
   (3, 4), (5, 6), (7, 8), (9, 10)]

/-- Best-known size `n = 15` sorting network (size 56, depth 10; `p = 7`, `3^7 * 2 = 4,374` states). -/
def witnessNet15Size : List (Nat × Nat) :=
  [(1, 2), (3, 10), (4, 14), (5, 8), (6, 13), (7, 12), (9, 11),
   (0, 14), (1, 5), (2, 8), (3, 7), (6, 9), (10, 12), (11, 13),
   (0, 7), (1, 6), (2, 9), (4, 10), (5, 11), (8, 13), (12, 14),
   (0, 6), (2, 4), (3, 5), (7, 11), (8, 10), (9, 12), (13, 14),
   (0, 3), (1, 2), (4, 7), (5, 9), (6, 8), (10, 11), (12, 13),
   (0, 1), (2, 3), (4, 6), (7, 9), (10, 12), (11, 13),
   (1, 2), (3, 5), (8, 10), (11, 12),
   (3, 4), (5, 6), (7, 8), (9, 10),
   (2, 3), (4, 5), (6, 7), (8, 9), (10, 11),
   (5, 6), (7, 8)]

/-- Optimal-depth `n = 15` sorting network (size 57, depth 9; `p = 7`, `3^7 * 2 = 4,374` states). -/
def witnessNet15Depth : List (Nat × Nat) :=
  [(0, 6), (1, 10), (2, 14), (3, 9), (4, 12), (5, 13), (7, 11),
   (0, 7), (2, 5), (3, 4), (6, 11), (8, 10), (9, 12), (13, 14),
   (1, 13), (2, 3), (4, 6), (5, 9), (7, 8), (10, 14), (11, 12),
   (0, 3), (1, 4), (5, 7), (6, 13), (8, 9), (10, 11), (12, 14),
   (0, 2), (1, 5), (3, 8), (4, 6), (7, 10), (9, 11), (12, 13),
   (0, 1), (2, 5), (3, 10), (4, 8), (6, 7), (9, 12), (11, 13),
   (1, 2), (3, 4), (5, 6), (7, 9), (8, 10), (11, 12),
   (3, 5), (4, 6), (7, 8), (9, 10),
   (2, 3), (4, 5), (6, 7), (8, 9), (10, 11)]

/-- Best-known size `n = 16` sorting network (size 60, depth 10; `p = 8`, `3^8 = 6,561` states). -/
def witnessNet16Size : List (Nat × Nat) :=
  [(0, 13), (1, 12), (2, 15), (3, 14), (4, 8), (5, 6), (7, 11), (9, 10),
   (0, 5), (1, 7), (2, 9), (3, 4), (6, 13), (8, 14), (10, 15), (11, 12),
   (0, 1), (2, 3), (4, 5), (6, 8), (7, 9), (10, 11), (12, 13), (14, 15),
   (0, 2), (1, 3), (4, 10), (5, 11), (6, 7), (8, 9), (12, 14), (13, 15),
   (1, 2), (3, 12), (4, 6), (5, 7), (8, 10), (9, 11), (13, 14),
   (1, 4), (2, 6), (5, 8), (7, 10), (9, 13), (11, 14),
   (2, 4), (3, 6), (9, 12), (11, 13),
   (3, 5), (6, 8), (7, 9), (10, 12),
   (3, 4), (5, 6), (7, 8), (9, 10), (11, 12),
   (6, 7), (8, 9)]

/-- Optimal-depth `n = 16` sorting network (size 61, depth 9; `p = 8`, `3^8 = 6,561` states). -/
def witnessNet16Depth : List (Nat × Nat) :=
  [(0, 5), (1, 4), (2, 12), (3, 13), (6, 7), (8, 9), (10, 15), (11, 14),
   (0, 2), (1, 10), (3, 6), (4, 7), (5, 14), (8, 11), (9, 12), (13, 15),
   (0, 8), (1, 3), (2, 11), (4, 13), (5, 9), (6, 10), (7, 15), (12, 14),
   (0, 1), (2, 4), (3, 8), (5, 6), (7, 12), (9, 10), (11, 13), (14, 15),
   (1, 3), (2, 5), (4, 8), (6, 9), (7, 11), (10, 13), (12, 14),
   (1, 2), (3, 5), (4, 11), (6, 8), (7, 9), (10, 12), (13, 14),
   (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13),
   (4, 6), (5, 7), (8, 10), (9, 11),
   (3, 4), (5, 6), (7, 8), (9, 10), (11, 12)]

/-- Best-known size `n = 17` sorting network (size 71, depth 12; `p = 8`, `3^8 * 2 = 13,122` states). -/
def witnessNet17Size : List (Nat × Nat) :=
  [(0, 11), (1, 15), (2, 10), (3, 5), (4, 6), (8, 12), (9, 16), (13, 14),
   (0, 6), (1, 13), (2, 8), (4, 14), (5, 15), (7, 11),
   (0, 8), (3, 7), (4, 9), (6, 16), (10, 11), (12, 14),
   (0, 2), (1, 4), (5, 6), (7, 13), (8, 9), (10, 12), (11, 14), (15, 16),
   (0, 3), (2, 5), (6, 11), (7, 10), (9, 13), (12, 15), (14, 16),
   (0, 1), (3, 4), (5, 10), (6, 9), (7, 8), (11, 15), (13, 14),
   (1, 2), (3, 7), (4, 8), (6, 12), (11, 13), (14, 15),
   (1, 3), (2, 7), (4, 5), (9, 11), (10, 12), (13, 14),
   (2, 3), (4, 6), (5, 7), (8, 10),
   (3, 4), (6, 8), (7, 9), (10, 12),
   (5, 6), (7, 8), (9, 10), (11, 12),
   (4, 5), (6, 7), (8, 9), (10, 11), (12, 13)]

/-- Pareto-intermediate `n = 17` sorting network (size 72, depth 11; `p = 8`, `3^8 * 2 = 13,122` states). -/
def witnessNet17Mid : List (Nat × Nat) :=
  [(0, 8), (1, 3), (2, 6), (4, 15), (5, 13), (9, 16), (10, 11), (12, 14),
   (0, 2), (1, 4), (3, 15), (5, 8), (6, 14), (7, 9), (13, 16),
   (2, 13), (3, 11), (5, 10), (6, 9), (7, 12), (8, 15), (14, 16),
   (0, 7), (1, 5), (3, 6), (4, 10), (8, 14), (9, 11), (12, 13), (15, 16),
   (0, 1), (2, 6), (4, 12), (5, 7), (9, 14), (10, 13), (11, 15),
   (1, 4), (2, 3), (6, 11), (7, 12), (8, 9), (13, 14), (15, 16),
   (2, 5), (3, 8), (7, 10), (9, 12), (11, 13), (14, 15),
   (1, 2), (3, 7), (4, 5), (6, 9), (8, 10), (13, 14),
   (3, 4), (5, 7), (6, 8), (9, 11), (10, 12),
   (2, 4), (5, 6), (7, 8), (9, 10), (11, 12),
   (2, 3), (4, 5), (6, 7), (8, 9), (10, 11), (12, 13)]

/-- Optimal-depth `n = 17` sorting network (size 74, depth 10; `p = 8`, `3^8 * 2 = 13,122` states). -/
def witnessNet17Depth : List (Nat × Nat) :=
  [(1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16),
   (1, 3), (2, 4), (5, 7), (6, 8), (9, 11), (10, 12), (13, 15), (14, 16),
   (1, 5), (2, 6), (3, 7), (4, 8), (9, 13), (10, 14), (11, 15), (12, 16),
   (0, 3), (1, 13), (2, 10), (4, 7), (5, 11), (6, 12), (8, 9), (14, 15),
   (0, 13), (1, 8), (2, 5), (3, 6), (4, 14), (7, 15), (9, 16), (10, 11),
   (0, 1), (2, 8), (3, 4), (5, 10), (6, 13), (7, 11), (12, 14),
   (1, 5), (3, 8), (4, 10), (6, 7), (9, 12), (11, 13),
   (1, 2), (4, 6), (5, 8), (7, 10), (9, 11), (12, 14), (13, 15),
   (2, 3), (4, 5), (6, 8), (7, 9), (10, 11), (12, 13), (14, 15),
   (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16)]

private theorem witnessNet14Size_check : checkBitSlicedLeading 14 witnessNet14Size = true := by decide
private theorem witnessNet14Depth_check : checkBitSlicedLeading 14 witnessNet14Depth = true := by decide
private theorem witnessNet15Size_check : checkBitSlicedLeading 15 witnessNet15Size = true := by decide
private theorem witnessNet15Depth_check : checkBitSlicedLeading 15 witnessNet15Depth = true := by decide
private theorem witnessNet16Size_check : checkBitSlicedLeading 16 witnessNet16Size = true := by decide
private theorem witnessNet16Depth_check : checkBitSlicedLeading 16 witnessNet16Depth = true := by decide
private theorem witnessNet17Size_check : checkBitSlicedLeading 17 witnessNet17Size = true := by decide
private theorem witnessNet17Mid_check : checkBitSlicedLeading 17 witnessNet17Mid = true := by decide
private theorem witnessNet17Depth_check : checkBitSlicedLeading 17 witnessNet17Depth = true := by decide

theorem pareto_upper_14_size : ParetoUpperBound 14 51 10 :=
  pareto_upper_of_checkLeading witnessNet14Size (by decide) witnessNet14Size_check (by decide) (by decide)

theorem pareto_upper_14_depth : ParetoUpperBound 14 52 9 :=
  pareto_upper_of_checkLeading witnessNet14Depth (by decide) witnessNet14Depth_check (by decide) (by decide)

theorem pareto_upper_15_size : ParetoUpperBound 15 56 10 :=
  pareto_upper_of_checkLeading witnessNet15Size (by decide) witnessNet15Size_check (by decide) (by decide)

theorem pareto_upper_15_depth : ParetoUpperBound 15 57 9 :=
  pareto_upper_of_checkLeading witnessNet15Depth (by decide) witnessNet15Depth_check (by decide) (by decide)

theorem pareto_upper_16_size : ParetoUpperBound 16 60 10 :=
  pareto_upper_of_checkLeading witnessNet16Size (by decide) witnessNet16Size_check (by decide) (by decide)

theorem pareto_upper_16_depth : ParetoUpperBound 16 61 9 :=
  pareto_upper_of_checkLeading witnessNet16Depth (by decide) witnessNet16Depth_check (by decide) (by decide)

theorem pareto_upper_17_size : ParetoUpperBound 17 71 12 :=
  pareto_upper_of_checkLeading witnessNet17Size (by decide) witnessNet17Size_check (by decide) (by decide)

theorem pareto_upper_17_mid : ParetoUpperBound 17 72 11 :=
  pareto_upper_of_checkLeading witnessNet17Mid (by decide) witnessNet17Mid_check (by decide) (by decide)

theorem pareto_upper_17_depth : ParetoUpperBound 17 74 10 :=
  pareto_upper_of_checkLeading witnessNet17Depth (by decide) witnessNet17Depth_check (by decide) (by decide)

theorem pareto_size_upper {n s d : Nat} (h : ParetoUpperBound n s d) : SizeUpperBound n s :=
  let ⟨net, hn, hs, hl, _⟩ := h; ⟨net, hn, hs, hl⟩

theorem pareto_depth_upper {n s d : Nat} (h : ParetoUpperBound n s d) : DepthUpperBound n d :=
  let ⟨net, hn, hs, _, hd⟩ := h; ⟨net, hn, hs, hd⟩

theorem size_upper_14 : SizeUpperBound 14 51 := pareto_size_upper pareto_upper_14_size
theorem depth_upper_14 : DepthUpperBound 14 9 := pareto_depth_upper pareto_upper_14_depth
theorem size_upper_15 : SizeUpperBound 15 56 := pareto_size_upper pareto_upper_15_size
theorem depth_upper_15 : DepthUpperBound 15 9 := pareto_depth_upper pareto_upper_15_depth
theorem size_upper_16 : SizeUpperBound 16 60 := pareto_size_upper pareto_upper_16_size
theorem depth_upper_16 : DepthUpperBound 16 9 := pareto_depth_upper pareto_upper_16_depth
theorem size_upper_17 : SizeUpperBound 17 71 := pareto_size_upper pareto_upper_17_size
theorem depth_upper_17 : DepthUpperBound 17 10 := pareto_depth_upper pareto_upper_17_depth

theorem witnessNet14_leading_states :
    (initWiresLeading 14 (splitLeading witnessNet14Size).1).2 = 2187 := by decide

theorem witnessNet15_leading_states :
    (initWiresLeading 15 (splitLeading witnessNet15Size).1).2 = 4374 := by decide

theorem witnessNet16_leading_states :
    (initWiresLeading 16 (splitLeading witnessNet16Size).1).2 = 6561 := by decide

theorem witnessNet17_leading_states :
    (initWiresLeading 17 (splitLeading witnessNet17Size).1).2 = 13122 := by decide

/-! ### 4. Pareto-dominance monotonicity & `n = 1..16` summary bundles -/

theorem pareto_mono {n s₁ d₁ s₂ d₂ : Nat} (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂)
    (h : ParetoUpperBound n s₁ d₁) : ParetoUpperBound n s₂ d₂ :=
  let ⟨net, hn, hsort, hl, hdep⟩ := h
  ⟨net, hn, hsort, Nat.le_trans hl hs, Nat.le_trans hdep hd⟩

theorem pareto_of_filtered_witness {n s d : Nat} (P : List (Nat × Nat) → Prop)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) (hs : Sorts n net)
    (_hp : P net) (hl : net.length ≤ s) (hd : depth n net ≤ d) :
    ParetoUpperBound n s d :=
  ⟨net, hn, hs, hl, hd⟩

/-- Sharp trace-deletion preserves `depth ≤ d` while reducing size by `k + 1`
whenever `2 ^ k < n`. -/
theorem pareto_of_prune {n s d k : Nat} (hn1 : 1 ≤ n) (hk : 2 ^ k < n)
    (h : ParetoUpperBound n s d) : ParetoUpperBound (n - 1) (s - (k + 1)) d := by
  let ⟨net, hn, hs, hl, hd⟩ := h
  let ⟨w, hw, hpow⟩ := exists_traceMaxLen_pow_ge hn hs hn1
  have htk : k + 1 ≤ traceMaxLen net w := by
    by_cases hc : traceMaxLen net w ≤ k
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hc; omega
    · omega
  have hpl := pruneMax_length net w
  exact ⟨pruneMax net w, pruneMax_isNetwork hn hw, pruneMax_sorts hn hs hw,
    by omega, Nat.le_trans (pruneMax_depth_le hn hw) hd⟩

theorem pareto_of_pruneMax {n w : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hw : w < n) :
    ParetoUpperBound (n - 1) (net.length - traceMaxLen net w) (depth n net) := by
  have hpl := pruneMax_length net w
  exact ⟨pruneMax net w, pruneMax_isNetwork hn hw, pruneMax_sorts hn hs hw,
    by omega, pruneMax_depth_le hn hw⟩

theorem pareto_of_pruneMin {n w : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hw : w < n) :
    ParetoUpperBound (n - 1) (net.length - traceMinLen net w) (depth n net) := by
  have hpl := pruneMin_length hn hw
  exact ⟨pruneMin n net w, pruneMin_isNetwork hn hw, pruneMin_sorts hn hs hw,
    by omega, pruneMin_depth_le hn hw⟩

theorem pareto_of_pruneMinMax {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net)
    (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    ParetoUpperBound (n - 2) (net.length - pruneMinMaxRemoved net w₁ w₂) (depth n net) := by
  have hpl := pruneMinMax_length hn hw₁ hw₂ hne
  exact ⟨pruneMinMax n net w₁ w₂, pruneMinMax_isNetwork hn hw₁ hw₂ hne,
    pruneMinMax_sorts hn hs hw₁ hw₂ hne, by omega, pruneMinMax_depth_le hn hw₁ hw₂ hne⟩

theorem pareto_mono_wires_pred {n s d : Nat} (h : ParetoUpperBound (n + 1) s d) :
    ParetoUpperBound n s d := by
  let ⟨net, hn, hs, hl, hd⟩ := h
  have hpl := pruneMax_length net 0
  exact ⟨pruneMax net 0, pruneMax_isNetwork hn (by omega),
    pruneMax_sorts hn hs (by omega), by omega, Nat.le_trans (pruneMax_depth_le hn (by omega)) hd⟩

theorem pareto_mono_wires {m n s d : Nat} (hmn : m ≤ n) (h : ParetoUpperBound n s d) :
    ParetoUpperBound m s d := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; exact h
  | succ r ih =>
    by_cases hmr : m ≤ r
    · exact ih hmr (pareto_mono_wires_pred h)
    · have hm : m = r + 1 := by omega
      subst hm; exact h

theorem pareto_of_prune_const {m n s d k : Nat} (hmn : m ≤ n) (hk : 2 ^ k < m + 1)
    (h : ParetoUpperBound n s d) : ParetoUpperBound m (s - (k + 1) * (n - m)) d := by
  induction n generalizing s with
  | zero =>
    have hm : m = 0 := by omega
    subst hm; simpa using h
  | succ r ih =>
    by_cases hmr : m ≤ r
    · have hstep := pareto_of_prune (n := r + 1) (k := k) (by omega) (by omega) h
      have hrec := ih hmr (by simpa using hstep)
      have harith : (k + 1) * (r + 1 - m) = (k + 1) + (k + 1) * (r - m) := by
        rw [show r + 1 - m = (r - m) + 1 by omega, Nat.mul_succ, Nat.add_comm]
      exact pareto_mono (by omega) (Nat.le_refl d) hrec
    · have hm : m = r + 1 := by omega
      subst hm; simpa using h

theorem not_pareto_of_size_lower {m n s d : Nat} (hmn : m ≤ n) (hl : SizeLowerBound m (s + 1)) :
    ¬ ParetoUpperBound n s d :=
  fun hp => not_size_upper_of_lower hmn hl (pareto_size_upper hp)

theorem not_pareto_of_depth_lower {m n s d : Nat} (hmn : m ≤ n) (hl : DepthLowerBound m (d + 1)) :
    ¬ ParetoUpperBound n s d :=
  fun hp => not_depth_upper_of_lower hmn hl (pareto_depth_upper hp)

/-- Combined exact optimality for `S(1..6)` and `D(1..6)`. -/
theorem exact_S1_to_S6_and_D1_to_D6 :
    (SizeLowerBound 1 0 ∧ SizeUpperBound 1 0) ∧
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
    (DepthLowerBound 6 5 ∧ DepthUpperBound 6 5) :=
  ⟨⟨size_lower_1, size_upper_1⟩, ⟨size_lower_2, size_upper_2⟩,
   ⟨size_lower_3, size_upper_3⟩, ⟨size_lower_4, size_upper_4⟩,
   ⟨size_lower_5_exact, size_upper_5⟩, ⟨size_lower_6_exact_12, size_upper_6⟩,
   ⟨depth_lower_1, depth_upper_1⟩, ⟨depth_lower_2, depth_upper_2⟩,
   ⟨depth_lower_3, depth_upper_3⟩, ⟨depth_lower_4, depth_upper_4⟩,
   ⟨depth_lower_5_exact, depth_upper_5⟩, ⟨depth_lower_6_exact, depth_upper_6⟩⟩

/-- Complete kernel-checked size and depth upper-bound bundle for `n = 1..16`. -/
theorem upper_bounds_1_to_16 :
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
    (SizeUpperBound 16 60 ∧ DepthUpperBound 16 9) :=
  ⟨⟨size_upper_1, depth_upper_1⟩, ⟨size_upper_2, depth_upper_2⟩,
   ⟨size_upper_3, depth_upper_3⟩, ⟨size_upper_4, depth_upper_4⟩,
   ⟨size_upper_5, depth_upper_5⟩, ⟨size_upper_6, depth_upper_6⟩,
   ⟨size_upper_7, depth_upper_7⟩, ⟨size_upper_8, depth_upper_8⟩,
   ⟨size_upper_9, depth_upper_9⟩, ⟨size_upper_10, depth_upper_10⟩,
   ⟨size_upper_11, depth_upper_11⟩, ⟨size_upper_12, depth_upper_12⟩,
   ⟨size_upper_13, depth_upper_13⟩, ⟨size_upper_14, depth_upper_14⟩,
   ⟨size_upper_15, depth_upper_15⟩, ⟨size_upper_16, depth_upper_16⟩⟩

/-- Complete unconditional two-sided summary bundle for `n = 1..16` (exact for
`n = 1..6`, Van Voorhis lower bounds + kernel-checked upper bounds for `n = 7..16`). -/
theorem bounds_bundle_1_to_16 :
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
    (DepthLowerBound 16 7 ∧ DepthUpperBound 16 9) :=
  ⟨⟨size_lower_1, size_upper_1⟩, ⟨size_lower_2, size_upper_2⟩,
   ⟨size_lower_3, size_upper_3⟩, ⟨size_lower_4, size_upper_4⟩,
   ⟨size_lower_5_exact, size_upper_5⟩, ⟨size_lower_6_exact_12, size_upper_6⟩,
   ⟨size_lower_7_15, size_upper_7⟩, ⟨size_lower_8_18, size_upper_8⟩,
   ⟨size_lower_9_22, size_upper_9⟩, ⟨size_lower_10_26, size_upper_10⟩,
   ⟨size_lower_11_30, size_upper_11⟩, ⟨size_lower_12_34, size_upper_12⟩,
   ⟨size_lower_13_38, size_upper_13⟩, ⟨size_lower_14_42, size_upper_14⟩,
   ⟨size_lower_15_46, size_upper_15⟩, ⟨size_lower_16_50, size_upper_16⟩,
   ⟨depth_lower_1, depth_upper_1⟩, ⟨depth_lower_2, depth_upper_2⟩,
   ⟨depth_lower_3, depth_upper_3⟩, ⟨depth_lower_4, depth_upper_4⟩,
   ⟨depth_lower_5_exact, depth_upper_5⟩, ⟨depth_lower_6_exact, depth_upper_6⟩,
   ⟨depth_lower_7_5, depth_upper_7⟩, ⟨depth_lower_8_5, depth_upper_8⟩,
   ⟨depth_lower_9_6, depth_upper_9⟩, ⟨depth_lower_10_6, depth_upper_10⟩,
   ⟨depth_lower_11_6, depth_upper_11⟩, ⟨depth_lower_12_6, depth_upper_12⟩,
   ⟨depth_lower_13_7, depth_upper_13⟩, ⟨depth_lower_14_7, depth_upper_14⟩,
   ⟨depth_lower_15_7, depth_upper_15⟩, ⟨depth_lower_16_7, depth_upper_16⟩⟩

theorem conditional_exact_S16_of_lb60 (h : SizeLowerBound 16 60) :
    SizeLowerBound 16 60 ∧ SizeUpperBound 16 60 :=
  ⟨h, size_upper_16⟩

theorem conditional_exact_S15_of_lb56 (h : SizeLowerBound 15 56) :
    SizeLowerBound 15 56 ∧ SizeUpperBound 15 56 :=
  ⟨h, size_upper_15⟩

theorem conditional_exact_S14_of_lb51 (h : SizeLowerBound 14 51) :
    SizeLowerBound 14 51 ∧ SizeUpperBound 14 51 :=
  ⟨h, size_upper_14⟩

theorem conditional_exact_D14_to_D16_of_lb9 (h14 : DepthLowerBound 14 9) :
    (DepthLowerBound 14 9 ∧ DepthUpperBound 14 9) ∧
    (DepthLowerBound 15 9 ∧ DepthUpperBound 15 9) ∧
    (DepthLowerBound 16 9 ∧ DepthUpperBound 16 9) :=
  ⟨⟨h14, depth_upper_14⟩,
   ⟨depth_lower_mono (by omega) h14, depth_upper_15⟩,
   ⟨depth_lower_mono (by omega) h14, depth_upper_16⟩⟩

theorem conditional_exact_S17_of_lb71 (h : SizeLowerBound 17 71) :
    SizeLowerBound 17 71 ∧ SizeUpperBound 17 71 :=
  ⟨h, size_upper_17⟩

theorem conditional_exact_D17_of_lb10 (h : DepthLowerBound 17 10) :
    DepthLowerBound 17 10 ∧ DepthUpperBound 17 10 :=
  ⟨h, depth_upper_17⟩

/-- Complete kernel-checked size and depth upper-bound bundle for `n = 1..17`. -/
theorem upper_bounds_1_to_17 :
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
    (SizeUpperBound 17 71 ∧ DepthUpperBound 17 10) :=
  ⟨⟨size_upper_1, depth_upper_1⟩, ⟨size_upper_2, depth_upper_2⟩,
   ⟨size_upper_3, depth_upper_3⟩, ⟨size_upper_4, depth_upper_4⟩,
   ⟨size_upper_5, depth_upper_5⟩, ⟨size_upper_6, depth_upper_6⟩,
   ⟨size_upper_7, depth_upper_7⟩, ⟨size_upper_8, depth_upper_8⟩,
   ⟨size_upper_9, depth_upper_9⟩, ⟨size_upper_10, depth_upper_10⟩,
   ⟨size_upper_11, depth_upper_11⟩, ⟨size_upper_12, depth_upper_12⟩,
   ⟨size_upper_13, depth_upper_13⟩, ⟨size_upper_14, depth_upper_14⟩,
   ⟨size_upper_15, depth_upper_15⟩, ⟨size_upper_16, depth_upper_16⟩,
   ⟨size_upper_17, depth_upper_17⟩⟩

/-! ### 5. Two-layer / `k`-comparator gap lemmas, unconditional depth bounds, and `S(20) ≥ 81` lift -/

theorem layer_length_le_div_two {n : Nat} {L : List (Nat × Nat)}
    (hn : IsNetwork n L) (hd : PairwiseDisjoint L) : L.length ≤ n / 2 := by
  have h1 := size_le_div_two_mul_depth hn
  have h2 : depth n L ≤ 1 := by
    have := depth_flatten_le_layers (n := n) (layers := [L]) (fun M hM => by
      simp only [List.mem_singleton] at hM; rwa [hM])
    simpa using this
  have h3 := Nat.mul_le_mul_left (n / 2) h2
  omega

theorem two_layer_length_le {n : Nat} {L₁ L₂ : List (Nat × Nat)}
    (h1 : IsNetwork n L₁) (d1 : PairwiseDisjoint L₁)
    (h2 : IsNetwork n L₂) (d2 : PairwiseDisjoint L₂) :
    (L₁ ++ L₂).length ≤ 2 * (n / 2) := by
  have a := layer_length_le_div_two h1 d1
  have b := layer_length_le_div_two h2 d2
  simp only [List.length_append]
  omega

theorem no_two_layer_sorts {n : Nat} (hn3 : 3 ≤ n) {L₁ L₂ : List (Nat × Nat)}
    (h1 : IsNetwork n L₁) (d1 : PairwiseDisjoint L₁)
    (h2 : IsNetwork n L₂) (d2 : PairwiseDisjoint L₂) :
    ¬ Sorts n (L₁ ++ L₂) := by
  intro hs
  have hdl := depth_lower_mono hn3 depth_lower_3 (L₁ ++ L₂) (isNetwork_append.mpr ⟨h1, h2⟩) hs
  have hdu : depth n (L₁ ++ L₂) ≤ 2 := by
    have := depth_flatten_le_layers (n := n) (layers := [L₁, L₂]) (fun M hM => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl <;> assumption)
    simpa using this
  omega

/-- Remaining-comparator gap: any `k`-comparator suffix completing `pref` into a
sorting network requires `L ≤ pref.length + k` whenever `S(n) ≥ L`. -/
theorem size_lower_prefix_suffix_gap {n L : Nat} (hl : SizeLowerBound n L)
    {pref suf : List (Nat × Nat)} (hn : IsNetwork n (pref ++ suf))
    (hs : Sorts n (pref ++ suf)) : L ≤ pref.length + suf.length := by
  have h := hl (pref ++ suf) hn hs
  simpa only [List.length_append] using h

theorem no_k_comp_suffix_of_size_gap {n L k : Nat} (hl : SizeLowerBound n L)
    {pref : List (Nat × Nat)} (hgap : pref.length + k < L) :
    ∀ suf : List (Nat × Nat), IsNetwork n (pref ++ suf) → suf.length ≤ k →
      ¬ Sorts n (pref ++ suf) := by
  intro suf hn hlen hs
  have h := size_lower_prefix_suffix_gap hl hn hs
  omega

theorem no_k_comp_suffix_of_missingAdj {n k : Nat} {pref : List (Nat × Nat)}
    (hgap : k < (missingAdj n pref).length) :
    ∀ suf : List (Nat × Nat), IsNetwork n (pref ++ suf) → suf.length ≤ k →
      ¬ Sorts n (pref ++ suf) := by
  intro suf hn hlen hs
  have h := suffix_length_ge_missingAdj hn hs
  omega

/-- Depth-`r` suffix gap from a global size lower bound `S(n) ≥ L`. -/
theorem size_gap_of_rem_depth {n L r : Nat} (hl : SizeLowerBound n L)
    {pref suf : List (Nat × Nat)} (hn : IsNetwork n (pref ++ suf))
    (hs : Sorts n (pref ++ suf)) (hd : depth n suf ≤ r) :
    L ≤ pref.length + r * (n / 2) := by
  have h1 := size_lower_prefix_suffix_gap hl hn hs
  have h2 := size_le_div_two_mul_depth (isNetwork_append.mp hn).2
  have h3 := Nat.mul_le_mul_left (n / 2) hd
  rw [Nat.mul_comm (n / 2) r] at h3
  omega

theorem no_two_layer_suffix_of_size_gap {n L : Nat} (hl : SizeLowerBound n L)
    {pref : List (Nat × Nat)} (hgap : pref.length + 2 * (n / 2) < L) :
    ∀ suf : List (Nat × Nat), IsNetwork n (pref ++ suf) → depth n suf ≤ 2 →
      ¬ Sorts n (pref ++ suf) := by
  intro suf hn hd hs
  have h := size_gap_of_rem_depth hl hn hs hd
  omega

theorem no_r_layer_suffix_of_missingAdj {n r : Nat} {pref : List (Nat × Nat)}
    (hgap : r * (n / 2) < (missingAdj n pref).length) :
    ∀ suf : List (Nat × Nat), IsNetwork n (pref ++ suf) → depth n suf ≤ r →
      ¬ Sorts n (pref ++ suf) := by
  intro suf hn hd hs
  have h1 := suffix_length_ge_missingAdj hn hs
  have h2 := size_le_div_two_mul_depth (isNetwork_append.mp hn).2
  have h3 := Nat.mul_le_mul_left (n / 2) hd
  rw [Nat.mul_comm (n / 2) r] at h3
  omega

/-- If two consecutive adjacent pairs `k` and `k + 1` are both missing from `pref`,
no single pairwise-disjoint layer `L` can complete `pref` into a sorting network. -/
theorem no_one_layer_suffix_of_consec_missingAdj {n k : Nat} {pref L : List (Nat × Nat)}
    (hm1 : k ∈ missingAdj n pref) (hm2 : k + 1 ∈ missingAdj n pref)
    (hn : IsNetwork n (pref ++ L)) (hpd : PairwiseDisjoint L) :
    ¬ Sorts n (pref ++ L) := by
  intro hs
  let ⟨c₁, hc₁, hmin₁, hmax₁, _⟩ := exists_adj_in_suffix_of_missingAdj hn hs hm1
  let ⟨c₂, hc₂, hmin₂, hmax₂, _⟩ := exists_adj_in_suffix_of_missingAdj hn hs hm2
  have hne : c₁ ≠ c₂ := fun heq => by subst heq; omega
  have hdisj : DisjointComp c₁ c₂ := by
    have haux : ∀ xs : List (Nat × Nat), xs.Pairwise DisjointComp →
        ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → DisjointComp a b := by
      intro xs hpw
      induction hpw with
      | nil => intro _ ha; simp at ha
      | @cons x rest hx _ ih =>
        intro a ha b hb hab
        rcases List.mem_cons.mp ha with hax | ha'
        · subst hax
          rcases List.mem_cons.mp hb with hbx | hb'
          · exact absurd hbx.symm hab
          · exact hx b hb'
        · rcases List.mem_cons.mp hb with hbx | hb'
          · subst hbx
            exact disjointComp_symm (hx a ha')
          · exact ih a ha' b hb' hab
    exact haux L hpd c₁ hc₁ c₂ hc₂ hne
  unfold DisjointComp at hdisj
  omega

/-- Exact single-step `S(n)` lower-bound gap in terms of `ceilLog2 (n + 1)`. -/
theorem size_lower_step_ceilLog2 {n L : Nat} (h : SizeLowerBound n L) :
    SizeLowerBound (n + 1) (L + ceilLog2 (n + 1)) := by
  cases n with
  | zero =>
    have h0 := h [] (isNetwork_nil 0) (fun _ _ _ _ hj => by omega)
    simp only [List.length_nil] at h0
    have hL : L = 0 := by omega
    subst hL
    simpa [ceilLog2] using size_lower_1
  | succ r =>
    have hpos : 2 ^ Nat.log2 (r + 1) < r + 2 := by
      have := Nat.log2_self_le (n := r + 1) (by omega)
      omega
    have hstep := size_lower_step h hpos
    have hcl : ceilLog2 (r + 2) = Nat.log2 (r + 1) + 1 := by simp [ceilLog2]
    rwa [hcl, ← Nat.add_assoc]

/-- Two-step `S(n)` lower-bound gap via `ceilLog2`. -/
theorem size_lower_step_two_ceilLog2 {n L : Nat} (h : SizeLowerBound n L) :
    SizeLowerBound (n + 2) (L + ceilLog2 (n + 1) + ceilLog2 (n + 2)) :=
  size_lower_step_ceilLog2 (size_lower_step_ceilLog2 h)

/-- Unconditional `D(17) ≥ 5` (via dependency-cone doubling `17 > 2^4`). -/
theorem depth_lower_17_ge_5 : DepthLowerBound 17 5 :=
  depth_lower_17_log2

/-- Unconditional `D(33) ≥ 6` (via dependency-cone doubling `33 > 2^5`). -/
theorem depth_lower_33_ge_6 : DepthLowerBound 33 6 :=
  depth_lower_33_log2

/-- Stronger unconditional size and depth lower bounds from `S(16) ≥ 50`. -/
theorem size_lower_17_55 : SizeLowerBound 17 55 :=
  size_lower_ge_16_uncond (m := 17) (by omega)

theorem size_lower_32_130 : SizeLowerBound 32 130 :=
  size_lower_ge_16_uncond (m := 32) (by omega)

theorem size_lower_33_136 : SizeLowerBound 33 136 :=
  size_lower_step size_lower_32_130 (k := 5) (by decide)

theorem depth_lower_17_uncond_7 : DepthLowerBound 17 7 :=
  depth_lower_mono (by omega) depth_lower_16_7

theorem depth_lower_21_uncond_8 : DepthLowerBound 21 8 :=
  depth_lower_of_size_lower (size_lower_ge_16_uncond (m := 21) (by omega)) (d := 7) (by omega)

theorem depth_lower_33_uncond_9 : DepthLowerBound 33 9 :=
  depth_lower_of_size_lower size_lower_33_136 (d := 8) (by omega)

/-- Conditional Van Voorhis lift from the explicit hypothesis `S(20) ≥ 81`
(Tomar 2026 preprint): `S(m) ≥ 81 + 5 * (m - 20)` for all `m ≥ 20`. -/
theorem size_lower_of_20_ge_81 (h20 : SizeLowerBound 20 81) {m : Nat} (hm : 20 ≤ m) :
    SizeLowerBound m (81 + 5 * (m - 20)) :=
  size_lower_lift_const h20 (k := 4) (by decide) hm

theorem size_lower_21_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 21 86 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_22_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 22 91 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_23_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 23 96 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_24_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 24 101 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_25_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 25 106 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_26_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 26 111 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_27_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 27 116 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_28_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 28 121 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_29_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 29 126 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_30_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 30 131 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_31_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 31 136 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_32_of_20_ge_81 (h20 : SizeLowerBound 20 81) : SizeLowerBound 32 141 :=
  size_lower_of_20_ge_81 h20 (by omega)

theorem size_lower_of_20_ge_81_from_32 (h20 : SizeLowerBound 20 81) {m : Nat} (hm : 32 ≤ m) :
    SizeLowerBound m (141 + 6 * (m - 32)) :=
  size_lower_lift_const (size_lower_32_of_20_ge_81 h20) (k := 5) (by decide) hm

theorem depth_lower_20_of_20_ge_81 (h20 : SizeLowerBound 20 81) : DepthLowerBound 20 9 :=
  depth_lower_of_size_lower h20 (d := 8) (by omega)

theorem depth_lower_31_of_20_ge_81 (h20 : SizeLowerBound 20 81) : DepthLowerBound 31 10 :=
  depth_lower_of_size_lower (size_lower_31_of_20_ge_81 h20) (d := 9) (by omega)

/-- Combined conditional lift table from `S(20) ≥ 81` (Tomar 2026 preprint)
through `n = 32`. -/
theorem size_lower_21_to_32_of_20_ge_81 (h20 : SizeLowerBound 20 81) :
    SizeLowerBound 21 86 ∧
    SizeLowerBound 22 91 ∧
    SizeLowerBound 23 96 ∧
    SizeLowerBound 24 101 ∧
    SizeLowerBound 25 106 ∧
    SizeLowerBound 26 111 ∧
    SizeLowerBound 27 116 ∧
    SizeLowerBound 28 121 ∧
    SizeLowerBound 29 126 ∧
    SizeLowerBound 30 131 ∧
    SizeLowerBound 31 136 ∧
    SizeLowerBound 32 141 :=
  ⟨size_lower_21_of_20_ge_81 h20, size_lower_22_of_20_ge_81 h20,
   size_lower_23_of_20_ge_81 h20, size_lower_24_of_20_ge_81 h20,
   size_lower_25_of_20_ge_81 h20, size_lower_26_of_20_ge_81 h20,
   size_lower_27_of_20_ge_81 h20, size_lower_28_of_20_ge_81 h20,
   size_lower_29_of_20_ge_81 h20, size_lower_30_of_20_ge_81 h20,
   size_lower_31_of_20_ge_81 h20, size_lower_32_of_20_ge_81 h20⟩

end LeapsInBounds.SortingNetwork
