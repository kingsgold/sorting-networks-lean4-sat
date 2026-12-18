import SortNet.Defs

/-!
# Knuth's 0-1 principle, bitmask equivalence, reflection symmetry, and leading layers

Proves:
- Commutation of `applyComparator` and `run` with arbitrary monotone functions and
  with step thresholds `fun k => if t ≤ v k then 1 else 0`.
- Knuth's 0-1 principle (`sorts_iff_sortsBool`) and equivalence to `Nat` bitmasks
  `mask < 2 ^ n` (`sorts_iff_runBits`).
- Reflection symmetry `(i, j) ↦ (n - 1 - j, n - 1 - i)` preserving `IsNetwork`,
  `Sorts`, `length`, and `depth`.
- Commutation of disjoint comparators, extraction of the maximal leading disjoint
  layer (`splitLeading`), and sufficiency of the `3^p * 2^(n - 2p)` reduced
  Boolean input set (including the exact cardinality lemma for its enumeration).
-/

namespace LeapsInBounds.SortingNetwork

/-! ### Monotonicity and threshold commutation -/

/-- Threshold projection mapping `x` to `1` iff `t ≤ x`. -/
def threshold (t : Nat) (v : Nat → Nat) : Nat → Nat :=
  fun k => if t ≤ v k then 1 else 0

theorem applyComparator_comp_mono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (v : Nat → Nat) (c : Nat × Nat) :
    applyComparator (fun k => f (v k)) c = fun k => f (applyComparator v c k) := by
  funext k
  simp only [applyComparator]
  rcases Nat.le_total (v (min c.1 c.2)) (v (max c.1 c.2)) with h | h
  · have hfa := hf _ _ h
    rw [Nat.min_eq_left h, Nat.max_eq_right h, Nat.min_eq_left hfa, Nat.max_eq_right hfa]
    split
    · rfl
    · split <;> rfl
  · have hfa := hf _ _ h
    rw [Nat.min_eq_right h, Nat.max_eq_left h, Nat.min_eq_right hfa, Nat.max_eq_left hfa]
    split
    · rfl
    · split <;> rfl

theorem run_comp_mono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (net : List (Nat × Nat)) (v : Nat → Nat) :
    run net (fun k => f (v k)) = fun k => f (run net v k) := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [run_cons, applyComparator_comp_mono hf v c]
    exact ih (applyComparator v c)

theorem threshold_mono (t : Nat) :
    ∀ a b, a ≤ b → (if t ≤ a then 1 else 0) ≤ (if t ≤ b then 1 else 0) := by
  intro a b hab
  split <;> split <;> omega

theorem applyComparator_threshold (t : Nat) (v : Nat → Nat) (c : Nat × Nat) :
    applyComparator (fun k => if t ≤ v k then 1 else 0) c =
      fun k => if t ≤ applyComparator v c k then 1 else 0 :=
  applyComparator_comp_mono (threshold_mono t) v c

theorem run_threshold (t : Nat) (net : List (Nat × Nat)) (v : Nat → Nat) :
    run net (fun k => if t ≤ v k then 1 else 0) =
      fun k => if t ≤ run net v k then 1 else 0 :=
  run_comp_mono (threshold_mono t) net v

theorem applyComparator_pointwise_mono {u v : Nat → Nat} (h : ∀ k, u k ≤ v k)
    (c : Nat × Nat) : ∀ k, applyComparator u c k ≤ applyComparator v c k := by
  intro k
  simp only [applyComparator]
  have h1 := h (min c.1 c.2); have h2 := h (max c.1 c.2); have hk := h k
  split
  · omega
  · split <;> omega

theorem run_pointwise_mono {u v : Nat → Nat} (h : ∀ k, u k ≤ v k)
    (net : List (Nat × Nat)) : ∀ k, run net u k ≤ run net v k := by
  induction net generalizing u v with
  | nil => exact h
  | cons c cs ih => exact ih (applyComparator_pointwise_mono h c)

/-! ### Knuth's 0-1 principle -/

theorem sorts_iff_sortsBool (n : Nat) (net : List (Nat × Nat)) :
    Sorts n net ↔ SortsBool n net := by
  constructor
  · intro hs b
    exact hs (boolToNatVec b)
  · intro hb v i j hij hj
    let t := run net v i
    let b : Nat → Bool := fun k => decide (t ≤ v k)
    have hbv : boolToNatVec b = fun k => if t ≤ v k then 1 else 0 := by
      funext k; simp [boolToNatVec, b]
    have hle := hb b i j hij hj
    rw [hbv, run_threshold] at hle
    have hi : t ≤ run net v i := Nat.le_refl t
    by_cases hj' : t ≤ run net v j
    · exact hj'
    · simp [hi, hj'] at hle

/-! ### Bitmask representation on `Nat` -/

/-- Apply comparator `c` to a `Nat` whose `k`-th bit encodes wire `k`. -/
def applyComparatorBits (mask : Nat) (c : Nat × Nat) : Nat :=
  let i := min c.1 c.2
  let j := max c.1 c.2
  if mask.testBit i && !mask.testBit j then
    (mask ^^^ (1 <<< i)) ^^^ (1 <<< j)
  else
    mask

/-- Run a comparator network on a `Nat` bitmask. -/
def runBits (net : List (Nat × Nat)) (mask : Nat) : Nat :=
  net.foldl applyComparatorBits mask

/-- Decidable check that bits `0, …, n - 1` of `mask` are sorted non-decreasingly. -/
def isSortedBits (n mask : Nat) : Bool :=
  let lo := (1 <<< (n - 1)) - 1
  ((mask &&& (mask >>> 1)) &&& lo) == (mask &&& lo)

/-- Pack bits `0, …, n - 1` of `b` into a `Nat < 2 ^ n`. -/
def packBits (b : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => packBits b k ||| (if b k then 1 <<< k else 0)

theorem testBit_one_shiftLeft (i k : Nat) :
    (1 <<< i).testBit k = decide (i = k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem testBit_false_of_lt_two_pow {a m : Nat} (h : a < 2 ^ m) :
    a.testBit m = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

theorem testBit_one_shiftLeft_sub_one (m k : Nat) :
    ((1 <<< m) - 1).testBit k = decide (k < m) := by
  have h1 : (1 <<< m) - 1 = 2 ^ m - 1 := by simp [Nat.shiftLeft_eq]
  rw [h1, Nat.testBit_two_pow_sub_one]

theorem isSortedBits_eq_true_iff (n mask : Nat) :
    isSortedBits n mask = true ↔
      ∀ i, i + 1 < n → mask.testBit i = true → mask.testBit (i + 1) = true := by
  simp only [isSortedBits, beq_iff_eq]
  constructor
  · intro heq i hi hbi
    have ht := congrArg (fun x => x.testBit i) heq
    have hlt : i < n - 1 := by omega
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_one_shiftLeft_sub_one,
      hlt, decide_true, Bool.and_true, hbi, Bool.true_and, Nat.add_comm 1 i] at ht
    exact ht
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_one_shiftLeft_sub_one]
    by_cases hlt : i < n - 1
    · simp only [hlt, decide_true, Bool.and_true]
      cases hbi : mask.testBit i
      · simp
      · have := hall i (by omega) hbi
        simp [Nat.add_comm 1 i, this]
    · simp [hlt]

theorem testBit_applyComparatorBits (mask : Nat) (c : Nat × Nat) (k : Nat) :
    (if (applyComparatorBits mask c).testBit k then 1 else 0) =
      applyComparator (fun r => if mask.testBit r then 1 else 0) c k := by
  dsimp only [applyComparatorBits, applyComparator]
  let i := min c.1 c.2
  let j := max c.1 c.2
  change (if (if mask.testBit i && !mask.testBit j then (mask ^^^ (1 <<< i)) ^^^ (1 <<< j) else mask).testBit k then 1 else 0) =
    (if k = i then min (if mask.testBit i then 1 else 0) (if mask.testBit j then 1 else 0)
     else if k = j then max (if mask.testBit i then 1 else 0) (if mask.testBit j then 1 else 0)
     else if mask.testBit k then 1 else 0)
  by_cases hij : i = j
  · rw [hij]
    cases hbi : mask.testBit j <;> by_cases hkj : k = j <;> simp [hbi, hkj]
  · cases hbi : mask.testBit i <;> cases hbj : mask.testBit j
    · by_cases hki : k = i
      · subst hki; simp [hbi]
      · by_cases hkj : k = j
        · subst hkj; simp [hbj, hki]
        · simp [hki, hkj]
    · by_cases hki : k = i
      · subst hki; simp [hbi]
      · by_cases hkj : k = j
        · subst hkj; simp [hbj, hki]
        · simp [hki, hkj]
    · simp only [Bool.not_false, Bool.and_self, ite_true, Nat.testBit_xor,
        testBit_one_shiftLeft]
      by_cases hki : k = i
      · subst hki
        have hji : j ≠ i := fun h => hij h.symm
        simp [hbi, hji]
      · by_cases hkj : k = j
        · subst hkj
          have hik : i ≠ j := hij
          simp [hbj, hik, hki]
        · have hik : i ≠ k := fun h => hki h.symm
          have hjk : j ≠ k := fun h => hkj h.symm
          simp [hki, hkj, hik, hjk]
    · by_cases hki : k = i
      · subst hki; simp [hbi]
      · by_cases hkj : k = j
        · subst hkj; simp [hbj, hki]
        · simp [hki, hkj]

theorem runBits_eq_run (net : List (Nat × Nat)) (mask : Nat) :
    (fun k => if (runBits net mask).testBit k then 1 else 0) =
      run net (fun k => if mask.testBit k then 1 else 0) := by
  induction net generalizing mask with
  | nil => rfl
  | cons c cs ih =>
    simp only [runBits, List.foldl_cons, run_cons]
    change (fun k => if (runBits cs (applyComparatorBits mask c)).testBit k then 1 else 0) = _
    rw [ih (applyComparatorBits mask c)]
    congr 1
    funext k
    exact testBit_applyComparatorBits mask c k

theorem packBits_lt (b : Nat → Bool) (n : Nat) : packBits b n < 2 ^ n := by
  induction n with
  | zero => simp [packBits]
  | succ k ih =>
    simp only [packBits]
    cases hb : b k
    · simp only [Bool.false_eq_true, ite_false, Nat.or_zero]
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      omega
    · simp only [ite_true]
      have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
      rw [hsh]
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      have hlt : packBits b k ||| 2 ^ k < 2 ^ (k + 1) := by
        apply Nat.or_lt_two_pow
        · omega
        · omega
      exact hlt

theorem packBits_testBit (b : Nat → Bool) (n i : Nat) (hi : i < n) :
    (packBits b n).testBit i = b i := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [packBits, Nat.testBit_or]
    by_cases hik : i = k
    · subst hik
      have hlt := packBits_lt b i
      have h0 : (packBits b i).testBit i = false := testBit_false_of_lt_two_pow hlt
      rw [h0, Bool.false_or]
      cases hb : b i <;> simp
    · have hlt : i < k := by omega
      rw [ih hlt]
      cases hb : b k
      · simp
      · have hne : k ≠ i := fun h => hik h.symm
        simp only [ite_true, testBit_one_shiftLeft, hne, decide_false, Bool.or_false]

theorem sorts_iff_runBits {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    Sorts n net ↔ ∀ mask : Nat, mask < 2 ^ n → isSortedBits n (runBits net mask) = true := by
  rw [sorts_iff_sortsBool, sortsBool_iff_adj]
  constructor
  · intro hb mask _
    rw [isSortedBits_eq_true_iff]
    intro i hi hbi
    have hle := hb (fun k => mask.testBit k) i hi
    have h1 := congrFun (runBits_eq_run net mask) i
    have h2 := congrFun (runBits_eq_run net mask) (i + 1)
    change run net (fun k => if mask.testBit k then 1 else 0) i ≤
      run net (fun k => if mask.testBit k then 1 else 0) (i + 1) at hle
    rw [← h1, ← h2, hbi] at hle
    cases hbi1 : (runBits net mask).testBit (i + 1)
    · rw [hbi1] at hle; simp at hle
    · rfl
  · intro hmask b i hi
    let m := packBits b n
    have hm : m < 2 ^ n := packBits_lt b n
    have hsort := (isSortedBits_eq_true_iff n (runBits net m)).mp (hmask m hm) i hi
    have hagree : ∀ k < n, boolToNatVec b k = if m.testBit k then 1 else 0 := by
      intro k hk; simp [boolToNatVec, m, packBits_testBit b n k hk]
    rw [run_congr_lt hn hagree i (by omega), run_congr_lt hn hagree (i + 1) hi]
    rw [← congrFun (runBits_eq_run net m) i, ← congrFun (runBits_eq_run net m) (i + 1)]
    cases hbi : (runBits net m).testBit i
    · simp
    · simp [hsort hbi]

/-! ### Reflection symmetry -/

/-- Reflect a comparator on `n` wires via `(i, j) ↦ (n - 1 - j, n - 1 - i)`. -/
def reflectComp (n : Nat) (c : Nat × Nat) : Nat × Nat :=
  (n - 1 - c.2, n - 1 - c.1)

/-- Reflect an entire comparator network on `n` wires. -/
def reflectNet (n : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map (reflectComp n)

@[simp] theorem reflectNet_length (n : Nat) (net : List (Nat × Nat)) :
    (reflectNet n net).length = net.length := by
  simp [reflectNet]

theorem reflectNet_isNetwork {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsNetwork n (reflectNet n net) := by
  intro c hc
  simp only [reflectNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hn d hd
  simp only [reflectComp]
  omega

theorem reflectNet_involutive {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    reflectNet n (reflectNet n net) = net := by
  induction net with
  | nil => rfl
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    simp only [reflectNet, List.map_cons, reflectComp]
    congr 1
    · rcases c with ⟨a, b⟩; dsimp only at h1 h2 ⊢; congr 1 <;> omega
    · exact ih hcs

private theorem applyComparator_reflect_rel {n : Nat} {c : Nat × Nat}
    (hc1 : c.1 < n) (hc2 : c.2 < n) {u v : Nat → Nat}
    (hu : ∀ k < n, u k ≤ 1)
    (hrel : ∀ k < n, v k = 1 - u (n - 1 - k)) :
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

private theorem applyComparator_le_one_lt {n : Nat} {c : Nat × Nat}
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

private theorem run_reflect_rel {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {u v : Nat → Nat} (hu : ∀ k < n, u k ≤ 1)
    (hrel : ∀ k < n, v k = 1 - u (n - 1 - k)) :
    ∀ k < n, run (reflectNet n net) v k = 1 - run net u (n - 1 - k) := by
  induction net generalizing u v with
  | nil => exact hrel
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    simp only [reflectNet, List.map_cons, run_cons]
    exact ih hcs (applyComparator_le_one_lt h1 h2 hu)
      (applyComparator_reflect_rel h1 h2 hu hrel)

theorem reflectNet_sorts {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) : Sorts n (reflectNet n net) := by
  rw [sorts_iff_sortsBool] at hs ⊢
  intro b i j hij hj
  let b' : Nat → Bool := fun k => !b (n - 1 - k)
  have hu : ∀ k < n, boolToNatVec b' k ≤ 1 := fun k _ => by
    simp only [boolToNatVec]; split <;> omega
  have hrel : ∀ k < n, boolToNatVec b k = 1 - boolToNatVec b' (n - 1 - k) := by
    intro k hk
    have hinv : n - 1 - (n - 1 - k) = k := by omega
    simp only [boolToNatVec, b', hinv]
    cases b k <;> simp
  rw [run_reflect_rel hn hu hrel i (by omega), run_reflect_rel hn hu hrel j hj]
  have hle := hs b' (n - 1 - j) (n - 1 - i) (by omega) (by omega)
  omega

theorem reflectNet_sorts_iff {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    Sorts n (reflectNet n net) ↔ Sorts n net := by
  constructor
  · intro hr
    have h := reflectNet_sorts (reflectNet_isNetwork hn) hr
    rwa [reflectNet_involutive hn] at h
  · exact reflectNet_sorts hn

private theorem stepsFrom_reflect_rel {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) {t₁ t₂ : Nat → Nat}
    (hrel : ∀ k < n, t₂ k = t₁ (n - 1 - k)) :
    ∀ k < n, stepsFrom t₂ (reflectNet n net) k = stepsFrom t₁ net (n - 1 - k) := by
  induction net generalizing t₁ t₂ with
  | nil => exact hrel
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    simp only [reflectNet, List.map_cons, stepsFrom_cons]
    apply ih hcs
    intro k hk
    simp only [stepOne, reflectComp]
    have ht1 : t₂ (n - 1 - c.2) = t₁ c.2 := by
      rw [hrel (n - 1 - c.2) (by omega)]; congr 1; omega
    have ht2 : t₂ (n - 1 - c.1) = t₁ c.1 := by
      rw [hrel (n - 1 - c.1) (by omega)]; congr 1; omega
    rw [ht1, ht2, hrel k hk]
    by_cases h : k = n - 1 - c.2 ∨ k = n - 1 - c.1
    · have h' : n - 1 - k = c.1 ∨ n - 1 - k = c.2 := by omega
      simp [h, h', Nat.max_comm]
    · have h' : ¬(n - 1 - k = c.1 ∨ n - 1 - k = c.2) := by omega
      simp [h, h']

theorem reflectNet_steps {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    (k : Nat) (hk : k < n) :
    steps (reflectNet n net) k = steps net (n - 1 - k) := by
  rw [steps_eq_stepsFrom, steps_eq_stepsFrom]
  exact stepsFrom_reflect_rel hn (t₁ := fun _ => 0) (t₂ := fun _ => 0) (fun _ _ => rfl) k hk

theorem reflectNet_depth {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    depth n (reflectNet n net) = depth n net := by
  apply Nat.le_antisymm
  · rw [depth_le_iff]
    intro k hk
    rw [reflectNet_steps hn k hk]
    exact steps_le_depth (n := n) net (by omega)
  · rw [depth_le_iff]
    intro k hk
    have h := steps_le_depth (n := n) (reflectNet n net) (k := n - 1 - k) (by omega)
    rw [reflectNet_steps hn (n - 1 - k) (by omega)] at h
    have hinv : n - 1 - (n - 1 - k) = k := by omega
    rwa [hinv] at h

/-! ### Disjoint comparators and leading-layer `3^p * 2^(n - 2p)` reduction -/

/-- Two comparators are disjoint when they share no wires. -/
def DisjointComp (c₁ c₂ : Nat × Nat) : Prop :=
  c₁.1 ≠ c₂.1 ∧ c₁.1 ≠ c₂.2 ∧ c₁.2 ≠ c₂.1 ∧ c₁.2 ≠ c₂.2

/-- A list of comparators is pairwise disjoint. -/
def PairwiseDisjoint (L : List (Nat × Nat)) : Prop :=
  L.Pairwise DisjointComp

theorem disjointComp_symm {c₁ c₂ : Nat × Nat} (h : DisjointComp c₁ c₂) :
    DisjointComp c₂ c₁ :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

theorem applyComparator_comm {c₁ c₂ : Nat × Nat} (h : DisjointComp c₁ c₂)
    (v : Nat → Nat) :
    applyComparator (applyComparator v c₁) c₂ =
      applyComparator (applyComparator v c₂) c₁ := by
  funext k
  simp only [applyComparator]
  have hi12 : min c₁.1 c₁.2 ≠ min c₂.1 c₂.2 := by have := h; unfold DisjointComp at this; omega
  have hi1j2 : min c₁.1 c₁.2 ≠ max c₂.1 c₂.2 := by have := h; unfold DisjointComp at this; omega
  have hj1i2 : max c₁.1 c₁.2 ≠ min c₂.1 c₂.2 := by have := h; unfold DisjointComp at this; omega
  have hj1j2 : max c₁.1 c₁.2 ≠ max c₂.1 c₂.2 := by have := h; unfold DisjointComp at this; omega
  generalize min c₁.1 c₁.2 = i₁ at *
  generalize max c₁.1 c₁.2 = j₁ at *
  generalize min c₂.1 c₂.2 = i₂ at *
  generalize max c₂.1 c₂.2 = j₂ at *
  by_cases h1 : k = i₁
  · subst h1; simp [hi12, hi1j2, hj1i2, hj1j2]
  · by_cases h2 : k = j₁
    · subst h2; simp [h1, hi12, hi1j2, hj1i2, hj1j2]
    · by_cases h3 : k = i₂
      · subst h3; simp [h1, h2, hi1j2.symm, hj1j2.symm]
      · by_cases h4 : k = j₂
        · subst h4; simp [h1, h2, h3, hi12.symm, hj1i2.symm]
        · simp [h1, h2, h3, h4]

theorem run_applyComparator_comm {c : Nat × Nat} {net : List (Nat × Nat)}
    (hd : ∀ d ∈ net, DisjointComp c d) (v : Nat → Nat) :
    run net (applyComparator v c) = applyComparator (run net v) c := by
  induction net generalizing v with
  | nil => rfl
  | cons d ds ih =>
    simp only [run_cons]
    rw [applyComparator_comm (hd d (by simp)) v]
    exact ih (fun e he => hd e (by simp [he])) (applyComparator v d)

theorem run_other {net : List (Nat × Nat)} {k : Nat}
    (hk : ∀ c ∈ net, k ≠ c.1 ∧ k ≠ c.2) (v : Nat → Nat) :
    run net v k = v k := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have hc := hk c (by simp)
    rw [run_cons, ih (fun d hd => hk d (by simp [hd])), applyComparator_other v c hc.1 hc.2]

theorem run_pairwiseDisjoint_ordered {first : List (Nat × Nat)}
    (hd : PairwiseDisjoint first) (v : Nat → Nat) :
    ∀ c ∈ first, run first v (min c.1 c.2) ≤ run first v (max c.1 c.2) := by
  induction first generalizing v with
  | nil => intro c hc; simp at hc
  | cons c cs ih =>
    rcases List.pairwise_cons.mp hd with ⟨hhead, htail⟩
    intro d hmem
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · simp only [run_cons]
      have h1 : ∀ e ∈ cs, min d.1 d.2 ≠ e.1 ∧ min d.1 d.2 ≠ e.2 := by
        intro e he; have := hhead e he; unfold DisjointComp at this; omega
      have h2 : ∀ e ∈ cs, max d.1 d.2 ≠ e.1 ∧ max d.1 d.2 ≠ e.2 := by
        intro e he; have := hhead e he; unfold DisjointComp at this; omega
      rw [run_other h1, run_other h2]
      exact applyComparator_ordered v d
    · exact ih htail (applyComparator v c) d hmem

theorem run_id_of_all_le {first : List (Nat × Nat)} {v : Nat → Nat}
    (hle : ∀ c ∈ first, v (min c.1 c.2) ≤ v (max c.1 c.2)) :
    run first v = v := by
  induction first with
  | nil => rfl
  | cons c cs ih =>
    rw [run_cons, applyComparator_id_of_le v c (hle c (by simp))]
    exact ih (fun d hd => hle d (by simp [hd]))

/-- Helper splitting out all comparators that touch no previously seen wire. -/
def splitLeadingAux : List Nat → List (Nat × Nat) → List (Nat × Nat) × List (Nat × Nat)
  | _, [] => ([], [])
  | used, c :: cs =>
    let p := splitLeadingAux (c.1 :: c.2 :: used) cs
    if c.1 ∉ used ∧ c.2 ∉ used then (c :: p.1, p.2) else (p.1, c :: p.2)

/-- Split `net` into its maximal leading disjoint layer `first` and remaining `rest`. -/
def splitLeading (net : List (Nat × Nat)) : List (Nat × Nat) × List (Nat × Nat) :=
  splitLeadingAux [] net

private theorem splitLeadingAux_first_fresh (used : List Nat) (net : List (Nat × Nat)) :
    ∀ d ∈ (splitLeadingAux used net).1, d.1 ∉ used ∧ d.2 ∉ used := by
  induction net generalizing used with
  | nil => intro d hd; simp [splitLeadingAux] at hd
  | cons c cs ih =>
    simp only [splitLeadingAux]
    split
    · next hfresh =>
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hfresh
      · have h := ih (c.1 :: c.2 :: used) d hd
        exact ⟨fun hm => h.1 (by simp [hm]), fun hm => h.2 (by simp [hm])⟩
    · intro d hd
      have h := ih (c.1 :: c.2 :: used) d hd
      exact ⟨fun hm => h.1 (by simp [hm]), fun hm => h.2 (by simp [hm])⟩

private theorem splitLeadingAux_pairwise (used : List Nat) (net : List (Nat × Nat)) :
    PairwiseDisjoint (splitLeadingAux used net).1 := by
  induction net generalizing used with
  | nil => simp [splitLeadingAux, PairwiseDisjoint]
  | cons c cs ih =>
    simp only [splitLeadingAux]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih (c.1 :: c.2 :: used)⟩
      intro d hd
      have hf := splitLeadingAux_first_fresh (c.1 :: c.2 :: used) cs d hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact hf.1 (by simp [h])
      · intro h; exact hf.2 (by simp [h])
      · intro h; exact hf.1 (by simp [h])
      · intro h; exact hf.2 (by simp [h])
    · exact ih (c.1 :: c.2 :: used)

private theorem splitLeadingAux_run (used : List Nat) (net : List (Nat × Nat))
    (v : Nat → Nat) :
    run ((splitLeadingAux used net).1 ++ (splitLeadingAux used net).2) v = run net v := by
  induction net generalizing used v with
  | nil => rfl
  | cons c cs ih =>
    simp only [splitLeadingAux]
    split
    · simp only [List.cons_append, run_cons]
      exact ih (c.1 :: c.2 :: used) (applyComparator v c)
    · simp only [run_append, run_cons]
      have hdisj : ∀ d ∈ (splitLeadingAux (c.1 :: c.2 :: used) cs).1, DisjointComp c d := by
        intro d hd
        have hf := splitLeadingAux_first_fresh (c.1 :: c.2 :: used) cs d hd
        exact ⟨fun h => hf.1 (by simp [h]), fun h => hf.2 (by simp [h]),
               fun h => hf.1 (by simp [h]), fun h => hf.2 (by simp [h])⟩
      rw [← run_applyComparator_comm hdisj v, ← run_append]
      exact ih (c.1 :: c.2 :: used) (applyComparator v c)

theorem splitLeading_pairwise (net : List (Nat × Nat)) :
    PairwiseDisjoint (splitLeading net).1 :=
  splitLeadingAux_pairwise [] net

theorem splitLeading_run (net : List (Nat × Nat)) (v : Nat → Nat) :
    run ((splitLeading net).1 ++ (splitLeading net).2) v = run net v :=
  splitLeadingAux_run [] net v

/-- A Boolean assignment obeys a leading layer when every comparator in `first`
already has `b (min i j) ≤ b (max i j)`. -/
def ObeysLayer (first : List (Nat × Nat)) (b : Nat → Bool) : Prop :=
  ∀ c ∈ first, b (min c.1 c.2) = true → b (max c.1 c.2) = true

theorem sorts_iff_leading_layer (n : Nat) {first rest : List (Nat × Nat)}
    (hd : PairwiseDisjoint first) :
    Sorts n (first ++ rest) ↔
      ∀ b : Nat → Bool, ObeysLayer first b →
        ∀ i j, i ≤ j → j < n → run rest (boolToNatVec b) i ≤ run rest (boolToNatVec b) j := by
  rw [sorts_iff_sortsBool]
  constructor
  · intro hs b hob i j hij hj
    have hle : ∀ c ∈ first,
        boolToNatVec b (min c.1 c.2) ≤ boolToNatVec b (max c.1 c.2) := by
      intro c hc
      simp only [boolToNatVec]
      cases h1 : b (min c.1 c.2)
      · simp
      · simp [hob c hc h1]
    have h := hs b i j hij hj
    rwa [run_append, run_id_of_all_le hle] at h
  · intro hred b i j hij hj
    rw [run_append]
    let ⟨b', hb'⟩ := run_bool_closed first b
    rw [hb']
    apply hred b' _ i j hij hj
    intro c hc h1
    have hord := run_pairwiseDisjoint_ordered hd (boolToNatVec b) c hc
    rw [hb'] at hord
    simp only [boolToNatVec, h1, ite_true] at hord
    cases h2 : b' (max c.1 c.2)
    · simp [h2] at hord
    · rfl

theorem sorts_iff_splitLeading (n : Nat) (net : List (Nat × Nat)) :
    Sorts n net ↔
      ∀ b : Nat → Bool, ObeysLayer (splitLeading net).1 b →
        ∀ i j, i ≤ j → j < n →
          run (splitLeading net).2 (boolToNatVec b) i ≤
            run (splitLeading net).2 (boolToNatVec b) j := by
  have heq : Sorts n net ↔ Sorts n ((splitLeading net).1 ++ (splitLeading net).2) := by
    simp only [Sorts, splitLeading_run]
  rw [heq, sorts_iff_leading_layer n (splitLeading_pairwise net)]

/-- Wire appears as an endpoint of some comparator in `first`. -/
def isPaired (first : List (Nat × Nat)) (w : Nat) : Bool :=
  first.any fun c => c.1 == w || c.2 == w

/-- Extend a list of bitmasks by the 3 sorted pairs `(0,0), (0,1), (1,1)` on `first`. -/
def expandPairs : List (Nat × Nat) → List Nat → List Nat
  | [], ms => ms
  | c :: cs, ms =>
    let i := min c.1 c.2
    let j := max c.1 c.2
    let ms' := ms ++ ms.map (fun m => m ||| (1 <<< j)) ++
      ms.map (fun m => (m ||| (1 <<< i)) ||| (1 <<< j))
    expandPairs cs ms'

/-- Extend a list of bitmasks by the 2 choices `{0, 1}` on each wire in `ws`. -/
def expandSingles : List Nat → List Nat → List Nat
  | [], ms => ms
  | w :: ws, ms =>
    expandSingles ws (ms ++ ms.map (fun m => m ||| (1 <<< w)))

/-- Exact mixed-radix list of bitmasks satisfying `ObeysLayer first` on `n` wires. -/
def leadingMasks (n : Nat) (first : List (Nat × Nat)) : List Nat :=
  let unpaired := (List.range n).filter (fun w => !isPaired first w)
  expandSingles unpaired (expandPairs first [0])

theorem expandPairs_length (first : List (Nat × Nat)) (ms : List Nat) :
    (expandPairs first ms).length = 3 ^ first.length * ms.length := by
  induction first generalizing ms with
  | nil => simp [expandPairs]
  | cons c cs ih =>
    simp only [expandPairs, ih, List.length_append, List.length_map, List.length_cons]
    rw [Nat.pow_succ]
    have hmul : ms.length + ms.length + ms.length = 3 * ms.length := by omega
    rw [hmul, ← Nat.mul_assoc]

theorem expandSingles_length (ws : List Nat) (ms : List Nat) :
    (expandSingles ws ms).length = 2 ^ ws.length * ms.length := by
  induction ws generalizing ms with
  | nil => simp [expandSingles]
  | cons w ws ih =>
    simp only [expandSingles, ih, List.length_append, List.length_map, List.length_cons]
    rw [Nat.pow_succ]
    have hmul : ms.length + ms.length = 2 * ms.length := by omega
    rw [hmul, ← Nat.mul_assoc]

private theorem count_filter_remove {α : Type} (xs : List α) (p q : α → Bool)
    (hpq : ∀ x ∈ xs, p x = true → q x = false) :
    (xs.filter (fun x => !(p x || q x))).length + (xs.filter p).length =
      (xs.filter (fun x => !q x)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y hy => hpq y (by simp [hy]))
    have h := hpq x (by simp)
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x
    · simp only [Bool.or_false, Bool.not_false, ite_true, Bool.false_eq_true, ite_false,
        List.length_cons]; omega
    · simp only [Bool.or_true, Bool.not_true, Bool.false_eq_true, ite_false]; omega
    · simp only [Bool.true_or, Bool.not_true, Bool.false_eq_true, ite_false,
        Bool.not_false, ite_true, List.length_cons]; omega
    · exact absurd (h hp) (by simp [hq])

private theorem filter_eq_length_nodup {xs : List Nat} (hnd : xs.Nodup) {a : Nat}
    (ha : a ∈ xs) : (xs.filter (fun x => x == a)).length = 1 := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.pairwise_cons.mp hnd with ⟨hnot, hnd'⟩
    simp only [List.mem_cons] at ha
    simp only [List.filter_cons]
    rcases ha with rfl | ha
    · simp only [beq_self_eq_true, ite_true, List.length_cons]
      have h0 : xs.filter (fun y => y == a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        simp only [beq_iff_eq]
        intro heq; subst heq; exact hnot y hy rfl
      simp [h0]
    · have hne : (x == a) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; subst heq; exact hnot x ha rfl
      simp [hne, ih hnd' ha]

private theorem unpaired_length {n : Nat} {first : List (Nat × Nat)}
    (hn : IsNetwork n first) (hd : PairwiseDisjoint first) :
    ((List.range n).filter (fun w => !isPaired first w)).length = n - 2 * first.length := by
  have hgen : ∀ (xs : List Nat), xs.Nodup →
      (∀ c ∈ first, c.1 ∈ xs ∧ c.2 ∈ xs ∧ c.1 ≠ c.2) →
      (xs.filter (fun w => !isPaired first w)).length + 2 * first.length = xs.length := by
    intro xs hnd hmem
    induction first generalizing xs with
    | nil => simp [isPaired]
    | cons c cs ih =>
      rcases List.pairwise_cons.mp hd with ⟨hhead, htail⟩
      have ⟨hc1, hc2, hcne⟩ := hmem c (by simp)
      have hcs_mem : ∀ d ∈ cs, d.1 ∈ xs ∧ d.2 ∈ xs ∧ d.1 ≠ d.2 :=
        fun d hdm => hmem d (by simp [hdm])
      have hcs_net : IsNetwork n cs := (isNetwork_cons.mp hn).2
      have hstep := count_filter_remove xs
        (fun w => c.1 == w || c.2 == w) (isPaired cs)
        (by
          intro w _ hcw
          simp only [Bool.or_eq_true, beq_iff_eq] at hcw
          simp only [isPaired, List.any_eq_false, Bool.or_eq_true, beq_iff_eq]
          intro d hdm
          have hcd := hhead d hdm
          unfold DisjointComp at hcd
          rcases hcw with rfl | rfl <;> omega)
      have h2 : (xs.filter (fun w => c.1 == w || c.2 == w)).length = 2 := by
        have hstep2 := count_filter_remove xs
          (fun w => w == c.1) (fun w => w == c.2)
          (by intro w _ h1; simp only [beq_iff_eq] at h1; subst h1
              simp [hcne])
        have hf1 := filter_eq_length_nodup hnd hc1
        have hf2 := filter_eq_length_nodup hnd hc2
        have hcomp : ∀ (zs : List Nat) (q : Nat → Bool),
            (zs.filter q).length + (zs.filter (fun w => !q w)).length = zs.length := by
          intro zs q
          induction zs with
          | nil => simp
          | cons y ys ihy =>
            simp only [List.filter_cons, List.length_cons]
            cases q y <;> simp <;> omega
        have hca := hcomp xs (fun w => w == c.2)
        have hcb := hcomp xs (fun w => (w == c.1) || (w == c.2))
        have hswap : xs.filter (fun w => c.1 == w || c.2 == w) =
            xs.filter (fun w => (w == c.1) || (w == c.2)) := by
          congr 1; funext w
          have hbc : ∀ x y : Nat, (x == y) = (y == x) := fun x y => by
            by_cases h : x = y
            · subst h; simp
            · simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
          rw [hbc c.1 w, hbc c.2 w]
        rw [hswap]; omega
      have hisp : ∀ w, isPaired (c :: cs) w = ((c.1 == w || c.2 == w) || isPaired cs w) := by
        intro w; simp [isPaired]
      have hrewrite : xs.filter (fun w => !isPaired (c :: cs) w) =
          xs.filter (fun w => !((c.1 == w || c.2 == w) || isPaired cs w)) := by
        rfl
      rw [hrewrite]
      have hih := ih hcs_net htail xs hnd hcs_mem
      simp only [List.length_cons]
      omega
  have h := hgen (List.range n) List.nodup_range (by
    intro c hc
    have ⟨h1, h2, hne⟩ := hn c hc
    exact ⟨List.mem_range.mpr h1, List.mem_range.mpr h2, hne⟩)
  simp only [List.length_range] at h
  omega

/-- The mixed-radix mask list has exact size `3 ^ first.length * 2 ^ (n - 2 * first.length)`. -/
theorem leadingMasks_length {n : Nat} {first : List (Nat × Nat)}
    (hn : IsNetwork n first) (hd : PairwiseDisjoint first) :
    (leadingMasks n first).length = 3 ^ first.length * 2 ^ (n - 2 * first.length) := by
  simp only [leadingMasks, expandSingles_length, expandPairs_length,
    List.length_singleton, Nat.mul_one, unpaired_length hn hd]
  rw [Nat.mul_comm]

private theorem expandPairs_cover {b : Nat → Bool} (cs : List (Nat × Nat))
    (ms : List Nat) (S : Nat → Prop)
    (hnd : PairwiseDisjoint cs)
    (hfresh : ∀ c ∈ cs, ¬S c.1 ∧ ¬S c.2 ∧ c.1 ≠ c.2)
    (hob : ObeysLayer cs b)
    (hinit : ∃ m ∈ ms, (∀ k, S k → m.testBit k = b k) ∧ (∀ k, ¬S k → m.testBit k = false)) :
    ∃ m ∈ expandPairs cs ms,
      (∀ k, (S k ∨ ∃ c ∈ cs, k = c.1 ∨ k = c.2) → m.testBit k = b k) ∧
      (∀ k, ¬(S k ∨ ∃ c ∈ cs, k = c.1 ∨ k = c.2) → m.testBit k = false) := by
  induction cs generalizing ms S with
  | nil =>
    let ⟨m, hm, ht, hf⟩ := hinit
    exact ⟨m, hm, fun k hk => ht k (by simpa using hk), fun k hk => hf k (by simpa using hk)⟩
  | cons c cs ih =>
    rcases List.pairwise_cons.mp hnd with ⟨hhead, htail⟩
    have ⟨hns1, hns2, hcne⟩ := hfresh c (by simp)
    let i := min c.1 c.2
    let j := max c.1 c.2
    have hnsi : ¬S i := by
      simp only [i]
      rcases Nat.le_total c.1 c.2 with h | h <;> simp [Nat.min_eq_left, Nat.min_eq_right, h, hns1, hns2]
    have hnsj : ¬S j := by
      simp only [j]
      rcases Nat.le_total c.1 c.2 with h | h <;> simp [Nat.max_eq_left, Nat.max_eq_right, h, hns1, hns2]
    have hij : i ≠ j := by omega
    let ⟨m, hm, ht, hf⟩ := hinit
    let S' : Nat → Prop := fun k => S k ∨ k = c.1 ∨ k = c.2
    let ms' := ms ++ ms.map (fun x => x ||| (1 <<< j)) ++
      ms.map (fun x => (x ||| (1 <<< i)) ||| (1 <<< j))
    have hstep : ∃ m' ∈ ms',
        (∀ k, S' k → m'.testBit k = b k) ∧ (∀ k, ¬S' k → m'.testBit k = false) := by
      cases hbi : b i <;> cases hbj : b j
      · refine ⟨m, List.mem_append_left _ (List.mem_append_left _ hm), ?_, ?_⟩
        · intro k hk
          rcases hk with hk | hk | hk
          · exact ht k hk
          · have : k = i ∨ k = j := by omega
            rcases this with rfl | rfl
            · rw [hf i hnsi, hbi]
            · rw [hf j hnsj, hbj]
          · have : k = i ∨ k = j := by omega
            rcases this with rfl | rfl
            · rw [hf i hnsi, hbi]
            · rw [hf j hnsj, hbj]
        · intro k hk; exact hf k (fun hs => hk (Or.inl hs))
      · refine ⟨m ||| (1 <<< j),
          List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩)),
          ?_, ?_⟩
        · intro k hk
          simp only [Nat.testBit_or, testBit_one_shiftLeft]
          by_cases hkj : k = j
          · subst hkj; simp [hbj]
          · have hjk : j ≠ k := fun h => hkj h.symm
            simp only [hjk, decide_false, Bool.or_false]
            rcases hk with hk | hk | hk
            · exact ht k hk
            · have : k = i := by omega
              subst this; rw [hf i hnsi, hbi]
            · have : k = i := by omega
              subst this; rw [hf i hnsi, hbi]
        · intro k hk
          have hjk : j ≠ k := by intro h; apply hk; right; omega
          simp only [Nat.testBit_or, testBit_one_shiftLeft, hjk, decide_false, Bool.or_false,
            hf k (fun hs => hk (Or.inl hs))]
      · exact absurd (hob c (by simp) hbi) (by rw [hbj]; decide)
      · refine ⟨(m ||| (1 <<< i)) ||| (1 <<< j),
          List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩), ?_, ?_⟩
        · intro k hk
          simp only [Nat.testBit_or, testBit_one_shiftLeft]
          by_cases hkj : k = j
          · subst hkj; simp [hbj]
          · by_cases hki : k = i
            · subst hki; simp [hbi]
            · have hik : i ≠ k := fun h => hki h.symm
              have hjk : j ≠ k := fun h => hkj h.symm
              simp only [hik, hjk, decide_false, Bool.or_false]
              rcases hk with hk | hk | hk
              · exact ht k hk
              · omega
              · omega
        · intro k hk
          have hik : i ≠ k := by intro h; apply hk; right; omega
          have hjk : j ≠ k := by intro h; apply hk; right; omega
          simp only [Nat.testBit_or, testBit_one_shiftLeft, hik, hjk, decide_false, Bool.or_false,
            hf k (fun hs => hk (Or.inl hs))]
    have hfresh' : ∀ d ∈ cs, ¬S' d.1 ∧ ¬S' d.2 ∧ d.1 ≠ d.2 := by
      intro d hd
      have hcd := hhead d hd
      have hfd := hfresh d (by simp [hd])
      exact ⟨fun h => by rcases h with h | h | h; exact hfd.1 h; exact hcd.1 h.symm; exact hcd.2.2.1 h.symm,
             fun h => by rcases h with h | h | h; exact hfd.2.1 h; exact hcd.2.1 h.symm; exact hcd.2.2.2 h.symm,
             hfd.2.2⟩
    have hob' : ObeysLayer cs b := fun d hd => hob d (by simp [hd])
    have ⟨m', hm', ht', hf'⟩ := ih ms' S' htail hfresh' hob' hstep
    refine ⟨m', hm', ?_, ?_⟩
    · intro k hk
      apply ht' k
      rcases hk with hk | ⟨d, hd, hkd⟩
      · exact Or.inl (Or.inl hk)
      · simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact Or.inl (Or.inr hkd)
        · exact Or.inr ⟨d, hd, hkd⟩
    · intro k hk
      apply hf' k
      intro h
      apply hk
      rcases h with (h | h) | ⟨d, hd, hkd⟩
      · exact Or.inl h
      · exact Or.inr ⟨c, by simp, h⟩
      · exact Or.inr ⟨d, by simp [hd], hkd⟩

private theorem expandSingles_cover {b : Nat → Bool} (ws : List Nat)
    (ms : List Nat) (S : Nat → Prop)
    (hfresh : ∀ w ∈ ws, ¬S w)
    (hnd : ws.Nodup)
    (hinit : ∃ m ∈ ms, (∀ k, S k → m.testBit k = b k) ∧ (∀ k, ¬S k → m.testBit k = false)) :
    ∃ m ∈ expandSingles ws ms,
      ∀ k, (S k ∨ k ∈ ws) → m.testBit k = b k := by
  induction ws generalizing ms S with
  | nil =>
    let ⟨m, hm, ht, _⟩ := hinit
    exact ⟨m, hm, fun k hk => ht k (by simpa using hk)⟩
  | cons w ws ih =>
    rcases List.pairwise_cons.mp hnd with ⟨hnot, hnd'⟩
    have hnsw : ¬S w := hfresh w (by simp)
    let ⟨m, hm, ht, hf⟩ := hinit
    let S' : Nat → Prop := fun k => S k ∨ k = w
    let ms' := ms ++ ms.map (fun x => x ||| (1 <<< w))
    have hstep : ∃ m' ∈ ms',
        (∀ k, S' k → m'.testBit k = b k) ∧ (∀ k, ¬S' k → m'.testBit k = false) := by
      cases hbw : b w
      · refine ⟨m, List.mem_append_left _ hm, ?_, ?_⟩
        · intro k hk
          rcases hk with hk | rfl
          · exact ht k hk
          · rw [hf k hnsw, hbw]
        · intro k hk; exact hf k (fun hs => hk (Or.inl hs))
      · refine ⟨m ||| (1 <<< w),
          List.mem_append_right _ (List.mem_map.mpr ⟨m, hm, rfl⟩), ?_, ?_⟩
        · intro k hk
          simp only [Nat.testBit_or, testBit_one_shiftLeft]
          rcases hk with hk | rfl
          · have hwk : w ≠ k := fun h => hnsw (h ▸ hk)
            simp [hwk, ht k hk]
          · simp [hbw]
        · intro k hk
          have hwk : w ≠ k := fun h => hk (Or.inr h.symm)
          simp only [Nat.testBit_or, testBit_one_shiftLeft, hwk, decide_false, Bool.or_false,
            hf k (fun hs => hk (Or.inl hs))]
    have hfresh' : ∀ u ∈ ws, ¬S' u := by
      intro u hu h
      rcases h with h | rfl
      · exact hfresh u (by simp [hu]) h
      · exact hnot u hu rfl
    have ⟨m', hm', ht'⟩ := ih ms' S' hfresh' hnd' hstep
    refine ⟨m', hm', fun k hk => ht' k ?_⟩
    rcases hk with hk | hk
    · exact Or.inl (Or.inl hk)
    · simp only [List.mem_cons] at hk
      rcases hk with rfl | hk
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr hk

theorem mem_leadingMasks_of_obeys {n : Nat} {first : List (Nat × Nat)}
    (hn : IsNetwork n first) (hd : PairwiseDisjoint first)
    {b : Nat → Bool} (hob : ObeysLayer first b) :
    ∃ m ∈ leadingMasks n first, ∀ k < n, m.testBit k = b k := by
  have hp := expandPairs_cover first [0] (fun _ => False) hd
    (fun c hc => ⟨id, id, (hn c hc).2.2⟩) hob
    ⟨0, by simp, fun _ h => False.elim h, fun k _ => by simp⟩
  let Sp : Nat → Prop := fun k => False ∨ ∃ c ∈ first, k = c.1 ∨ k = c.2
  let unpaired := (List.range n).filter (fun w => !isPaired first w)
  have hfresh : ∀ w ∈ unpaired, ¬Sp w := by
    intro w hw hsp
    simp only [unpaired, List.mem_filter, Bool.not_eq_true'] at hw
    rcases hsp with h | ⟨c, hc, hwc⟩
    · exact h
    · have htrue : isPaired first w = true := by
        simp only [isPaired, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
        exact ⟨c, hc, by omega⟩
      rw [htrue] at hw; cases hw.2
  have hnd : unpaired.Nodup := List.Pairwise.filter _ List.nodup_range
  have ⟨m, hm, ht⟩ := expandSingles_cover unpaired (expandPairs first [0]) Sp hfresh hnd hp
  refine ⟨m, hm, fun k hk => ht k ?_⟩
  by_cases hpk : isPaired first k = true
  · simp only [isPaired, List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hpk
    let ⟨c, hc, hck⟩ := hpk
    exact Or.inl (Or.inr ⟨c, hc, by omega⟩)
  · right
    simp only [unpaired, List.mem_filter, List.mem_range, Bool.not_eq_true']
    exact ⟨hk, by cases h : isPaired first k <;> simp_all⟩

/-- Sufficiency of checking only the `3^p * 2^(n - 2p)` bitmasks produced by
`leadingMasks n first` on `rest`. -/
theorem sorts_of_leadingMasks {n : Nat} {first rest : List (Nat × Nat)}
    (hf : IsNetwork n first) (hr : IsNetwork n rest) (hd : PairwiseDisjoint first)
    (hcheck : ∀ m ∈ leadingMasks n first, isSortedBits n (runBits rest m) = true) :
    Sorts n (first ++ rest) := by
  rw [sorts_iff_leading_layer n hd]
  intro b hob
  have ⟨m, hm, hagree⟩ := mem_leadingMasks_of_obeys hf hd hob
  have hadj : ∀ i, i + 1 < n → run rest (boolToNatVec b) i ≤ run rest (boolToNatVec b) (i + 1) := by
    intro i hi
    have hsort := (isSortedBits_eq_true_iff n (runBits rest m)).mp (hcheck m hm) i hi
    have hag : ∀ k < n, boolToNatVec b k = if m.testBit k then 1 else 0 := by
      intro k hk; simp [boolToNatVec, hagree k hk]
    rw [run_congr_lt hr hag i (by omega), run_congr_lt hr hag (i + 1) hi]
    rw [← congrFun (runBits_eq_run rest m) i, ← congrFun (runBits_eq_run rest m) (i + 1)]
    cases hbi : (runBits rest m).testBit i
    · simp
    · simp [hsort hbi]
  intro i j hij hj
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · exact Nat.le_trans (ih h (by omega)) (hadj j hj)
    · have hi : i = j + 1 := by omega
      subst hi
      exact Nat.le_refl _

end LeapsInBounds.SortingNetwork
