import SortNet.LowerBounds

/-!
# Kernel-reducible Boolean verifiers and concrete upper bounds

Provides two verified, purely kernel-reducible decision procedures (checked via
`decide` with zero compiler-trust escapes):
1. `checkAllMasks`: exhaustive `Nat`-bitmask iteration over `0, …, 2^n - 1`.
2. `checkBitSliced`: bit-sliced `Nat` simulation evaluating all `2^n` Boolean
   inputs simultaneously using arbitrary-precision bitwise `&&&` and `|||`.

Using `checkBitSliced`, we verify `S(4) ≤ 5`, `D(4) ≤ 3`, `S(8) ≤ 19`,
`D(8) ≤ 6`, `S(9) ≤ 25`, and `D(9) ≤ 7` (plus helper lemmas `size_upper_of_check`
and `depth_upper_of_check`).
-/

namespace LeapsInBounds.SortingNetwork

/-! ### Decidable `IsNetwork` check -/

/-- Decidable Boolean check for `IsNetwork n net`. -/
def checkIsNetwork (n : Nat) (net : List (Nat × Nat)) : Bool :=
  net.all fun c => decide (c.1 < n) && decide (c.2 < n) && decide (c.1 ≠ c.2)

theorem isNetwork_of_check {n : Nat} {net : List (Nat × Nat)}
    (h : checkIsNetwork n net = true) : IsNetwork n net := by
  intro c hc
  simp only [checkIsNetwork, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have ⟨⟨h1, h2⟩, hne⟩ := h c hc
  exact ⟨h1, h2, hne⟩

/-! ### Exhaustive `Nat`-bitmask verifier -/

/-- Check bitmasks `0, …, k - 1`. -/
def checkAllMasksAux (n : Nat) (net : List (Nat × Nat)) : Nat → Bool
  | 0 => true
  | k + 1 => isSortedBits n (runBits net k) && checkAllMasksAux n net k

/-- Check all `2 ^ n` Boolean inputs via `Nat`-bitmask simulation. -/
def checkAllMasks (n : Nat) (net : List (Nat × Nat)) : Bool :=
  checkAllMasksAux n net (1 <<< n)

theorem checkAllMasksAux_sound (n : Nat) (net : List (Nat × Nat)) :
    ∀ k, checkAllMasksAux n net k = true →
      ∀ m, m < k → isSortedBits n (runBits net m) = true := by
  intro k
  induction k with
  | zero => intro _ _ hm; omega
  | succ r ih =>
    intro h m hm
    simp only [checkAllMasksAux, Bool.and_eq_true] at h
    by_cases hmr : m = r
    · subst hmr; exact h.1
    · exact ih h.2 m (by omega)

theorem sorts_of_checkAllMasks {n : Nat} {net : List (Nat × Nat)}
    (hn : checkIsNetwork n net = true) (hs : checkAllMasks n net = true) :
    Sorts n net := by
  rw [sorts_iff_runBits (isNetwork_of_check hn)]
  intro m hm
  have hsh : 1 <<< n = 2 ^ n := by simp [Nat.shiftLeft_eq]
  simp only [checkAllMasks, hsh] at hs
  exact checkAllMasksAux_sound n net (2 ^ n) hs m hm

/-! ### Bit-sliced `Nat` verifier -/

/-- Construct `n` arbitrary-precision `Nat` words of `2 ^ n` bits so that bit `m`
of wire `i` equals bit `i` of `m` for all `i < n` and `m < 2 ^ n`. -/
def initWires : Nat → List Nat
  | 0 => []
  | k + 1 =>
    let ws := initWires k
    let sh := 1 <<< k
    ws.map (fun w => w ||| (w <<< sh)) ++ [((1 <<< sh) - 1) <<< sh]

/-- Apply a comparator to a list of bit-sliced wire words. -/
def applySlice (ws : List Nat) (c : Nat × Nat) : List Nat :=
  let i := min c.1 c.2
  let j := max c.1 c.2
  let wi := ws.getD i 0
  let wj := ws.getD j 0
  (ws.set i (wi &&& wj)).set j (wi ||| wj)

/-- Run a comparator network on a list of bit-sliced wire words. -/
def runSlice (net : List (Nat × Nat)) (ws : List Nat) : List Nat :=
  net.foldl applySlice ws

/-- Check that consecutive bit-sliced wire words satisfy `w_i ≤ w_{i+1}` bitwise. -/
def isSortedSlice : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ((a &&& b) == a) && isSortedSlice (b :: rest)

/-- Bit-sliced verifier checking all `2 ^ n` Boolean inputs in parallel. -/
def checkBitSliced (n : Nat) (net : List (Nat × Nat)) : Bool :=
  isSortedSlice (runSlice net (initWires n))

private theorem getD_set_eq (xs : List Nat) {i : Nat} (hi : i < xs.length) (v : Nat) :
    (xs.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_set_ne (xs : List Nat) {i k : Nat} (hne : k ≠ i) (v : Nat) :
    (xs.set i v).getD k 0 = xs.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]

private theorem testBit_add_two_pow_high {r i k : Nat} (hik : i < k) :
    (r + 2 ^ k).testBit i = r.testBit i := by
  have hk : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - 1 - i)) := by
    have h1 : 2 ^ (k - i) = 2 * 2 ^ (k - 1 - i) := by
      have : k - i = (k - 1 - i) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [← h1, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [hk, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
  have hmod : (r / 2 ^ i + 2 * 2 ^ (k - 1 - i)) % 2 = (r / 2 ^ i) % 2 := by
    omega
  have h1 : ∀ a b : Nat, a % 2 = b % 2 → (1 &&& a) = (1 &&& b) := by
    intro a b hab
    rw [Nat.and_comm 1 a, Nat.and_comm 1 b, Nat.and_one_is_mod, Nat.and_one_is_mod, hab]
  rw [h1 _ _ hmod]

private theorem testBit_top_bit {k m : Nat} (hm : m < 2 ^ (k + 1)) :
    m.testBit k = decide (2 ^ k ≤ m) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  by_cases hle : 2 ^ k ≤ m
  · have hdiv : m / 2 ^ k = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    simp [hle, hdiv]
  · have hdiv : m / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hle, hdiv]

private theorem initWires_spec (n : Nat) :
    (initWires n).length = n ∧
    (∀ i < n, (initWires n).getD i 0 < 2 ^ (2 ^ n)) ∧
    (∀ i < n, ∀ m < 2 ^ n, ((initWires n).getD i 0).testBit m = m.testBit i) := by
  induction n with
  | zero =>
    refine ⟨rfl, fun i hi => by omega, fun i hi => by omega⟩
  | succ k ih =>
    let ⟨hlen, hlt, htb⟩ := ih
    have hsh : 1 <<< k = 2 ^ k := by simp [Nat.shiftLeft_eq]
    have hpow_k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpow_big : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
      rw [hpow_k, Nat.pow_add]
    have hlen' : (initWires (k + 1)).length = k + 1 := by
      simp [initWires, hlen]
    refine ⟨hlen', ?_, ?_⟩
    · intro i hi
      simp only [initWires, hsh, List.getD_eq_getElem?_getD]
      by_cases hik : i < k
      · have hm_len : ((initWires k).map (fun w => w ||| (w <<< 2 ^ k))).length = k := by
          simp [hlen]
        rw [List.getElem?_append_left (by omega), List.getElem?_map]
        have hi_lt : i < (initWires k).length := by omega
        rw [List.getElem?_eq_getElem hi_lt]
        simp only [Option.map_some, Option.getD_some]
        have hwi : (initWires k)[i] < 2 ^ (2 ^ k) := by
          have := hlt i hik
          rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some] at this
        have hle_big : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) :=
          Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
        apply Nat.or_lt_two_pow
        · omega
        · rw [Nat.shiftLeft_eq, hpow_big]
          exact Nat.mul_lt_mul_of_pos_right hwi (Nat.two_pow_pos _)
      · have heq : i = k := by omega
        subst heq
        have hm_len : ((initWires i).map (fun w => w ||| (w <<< 2 ^ i))).length = i := by
          simp [hlen]
        rw [List.getElem?_append_right (by omega), hm_len, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some]
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, hpow_big]
        have hpos : 0 < 2 ^ (2 ^ i) := Nat.two_pow_pos _
        exact Nat.mul_lt_mul_of_pos_right (by omega) hpos
    · intro i hi m hm
      simp only [initWires, hsh, List.getD_eq_getElem?_getD]
      by_cases hik : i < k
      · have hm_len : ((initWires k).map (fun w => w ||| (w <<< 2 ^ k))).length = k := by
          simp [hlen]
        rw [List.getElem?_append_left (by omega), List.getElem?_map]
        have hi_lt : i < (initWires k).length := by omega
        rw [List.getElem?_eq_getElem hi_lt]
        simp only [Option.map_some, Option.getD_some, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hwi_eq : (initWires k)[i] = (initWires k).getD i 0 := by
          simp [List.getD_eq_getElem?_getD, hi_lt]
        rw [hwi_eq]
        by_cases hmk : m < 2 ^ k
        · have hnot : ¬(2 ^ k ≤ m) := by omega
          rw [htb i hik m hmk, decide_eq_false hnot, Bool.false_and, Bool.or_false]
        · have hge : 2 ^ k ≤ m := by omega
          have hsub : m - 2 ^ k < 2 ^ k := by omega
          have hzero : ((initWires k).getD i 0).testBit m = false := by
            apply testBit_false_of_lt_two_pow
            exact Nat.lt_of_lt_of_le (hlt i hik) (Nat.pow_le_pow_right (by omega) hge)
          rw [hzero, Bool.false_or, decide_eq_true hge, Bool.true_and, htb i hik (m - 2 ^ k) hsub]
          have hm_eq : m = (m - 2 ^ k) + 2 ^ k := by omega
          conv => rhs; rw [hm_eq]
          exact (testBit_add_two_pow_high hik).symm
      · have heq : i = k := by omega
        subst heq
        have hm_len : ((initWires i).map (fun w => w ||| (w <<< 2 ^ i))).length = i := by
          simp [hlen]
        rw [List.getElem?_append_right (by omega), hm_len, Nat.sub_self]
        simp only [List.getElem?_cons_zero, Option.getD_some, Nat.testBit_shiftLeft,
          testBit_one_shiftLeft_sub_one]
        have hsub : m - 2 ^ i < 2 ^ i := by omega
        simp [hsub, testBit_top_bit hm]

private theorem applySlice_length (ws : List Nat) (c : Nat × Nat) :
    (applySlice ws c).length = ws.length := by
  simp [applySlice]

private theorem applySlice_spec {n : Nat} {ws : List Nat} (hlen : ws.length = n)
    {c : Nat × Nat} (hc : c.1 < n ∧ c.2 < n ∧ c.1 ≠ c.2) (m : Nat) :
    ∀ k < n, ((applySlice ws c).getD k 0).testBit m =
      (decide (applyComparator (fun r => if (ws.getD r 0).testBit m then 1 else 0) c k = 1)) := by
  intro k hk
  dsimp only [applySlice, applyComparator]
  let i := min c.1 c.2
  let j := max c.1 c.2
  have hi : i < n := by omega
  have hj : j < n := by omega
  have hij : i ≠ j := by omega
  have hlt_set : j < (ws.set i (ws.getD i 0 &&& ws.getD j 0)).length := by
    simp only [List.length_set, hlen, hj]
  have hlt_ws : i < ws.length := by rw [hlen]; exact hi
  change (((ws.set i (ws.getD i 0 &&& ws.getD j 0)).set j (ws.getD i 0 ||| ws.getD j 0)).getD k 0).testBit m =
    decide ((if k = i then min (if (ws.getD i 0).testBit m then 1 else 0) (if (ws.getD j 0).testBit m then 1 else 0)
             else if k = j then max (if (ws.getD i 0).testBit m then 1 else 0) (if (ws.getD j 0).testBit m then 1 else 0)
             else if (ws.getD k 0).testBit m then 1 else 0) = 1)
  by_cases hkj : k = j
  · rw [hkj, getD_set_eq _ hlt_set, Nat.testBit_or]
    have hji' : j ≠ i := hij.symm
    simp only [hji', ite_false, ite_true]
    cases (ws.getD i 0).testBit m <;> cases (ws.getD j 0).testBit m <;> decide
  · rw [getD_set_ne _ hkj]
    by_cases hki : k = i
    · rw [hki, getD_set_eq _ hlt_ws, Nat.testBit_and]
      simp only [ite_true]
      cases (ws.getD i 0).testBit m <;> cases (ws.getD j 0).testBit m <;> decide
    · rw [getD_set_ne _ hki]
      simp only [hki, hkj, ite_false]
      cases (ws.getD k 0).testBit m <;> decide

private theorem runSlice_spec {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    ∀ (ws : List Nat), ws.length = n →
      (runSlice net ws).length = n ∧
      ∀ m < 2 ^ n, ∀ k < n,
        (if ((runSlice net ws).getD k 0).testBit m then 1 else 0) =
          run net (fun r => if (ws.getD r 0).testBit m then 1 else 0) k := by
  induction net with
  | nil =>
    intro ws hlen
    exact ⟨hlen, fun _ _ _ _ => rfl⟩
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := isNetwork_cons.mp hn
    intro ws hlen
    have hlen' : (applySlice ws c).length = n := by rw [applySlice_length, hlen]
    let ⟨hres_len, hres_val⟩ := ih hcs (applySlice ws c) hlen'
    refine ⟨hres_len, ?_⟩
    intro m hm k hk
    simp only [runSlice, List.foldl_cons, run_cons]
    change (if ((runSlice cs (applySlice ws c)).getD k 0).testBit m then 1 else 0) = _
    rw [hres_val m hm k hk]
    apply run_congr_lt hcs _ k hk
    intro r hr
    rw [applySlice_spec hlen hc m r hr]
    have hle : applyComparator (fun x => if (ws.getD x 0).testBit m then 1 else 0) c r ≤ 1 :=
      applyComparator_le_bound (fun x => by split <;> omega) c r
    cases hd : decide (applyComparator (fun x => if (ws.getD x 0).testBit m then 1 else 0) c r = 1)
    · have hne : applyComparator (fun x => if (ws.getD x 0).testBit m then 1 else 0) c r ≠ 1 :=
        of_decide_eq_false hd
      simp only [Bool.false_eq_true, ite_false]
      omega
    · have heq := of_decide_eq_true hd
      simp only [ite_true]
      exact heq.symm

private theorem isSortedSlice_sound : ∀ (ws : List Nat),
    isSortedSlice ws = true →
      ∀ i, i + 1 < ws.length → ∀ m,
        (ws.getD i 0).testBit m = true → (ws.getD (i + 1) 0).testBit m = true := by
  intro ws
  match ws with
  | [] => intro _ _ hi; simp at hi
  | [_] => intro _ _ hi; simp at hi
  | a :: b :: rest =>
    intro h i hi m hbi
    simp only [isSortedSlice, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.getD_cons_succ] at hbi ⊢
      have ht := congrArg (fun x => x.testBit m) h.1
      rw [Nat.testBit_and, hbi, Bool.true_and] at ht
      exact ht
    | succ r =>
      simp only [List.getD_cons_succ] at hbi ⊢
      exact isSortedSlice_sound (b :: rest) h.2 r (by simp at hi ⊢; omega) m hbi

/-- Soundness of the kernel-reducible bit-sliced Boolean verifier. -/
theorem sorts_of_checkBitSliced {n : Nat} {net : List (Nat × Nat)}
    (hn : checkIsNetwork n net = true) (hs : checkBitSliced n net = true) :
    Sorts n net := by
  have hnet := isNetwork_of_check hn
  rw [sorts_iff_runBits hnet]
  intro m hm
  rw [isSortedBits_eq_true_iff]
  intro i hi hbi
  let ⟨hlen0, _, htb0⟩ := initWires_spec n
  let ⟨hlen1, hval1⟩ := runSlice_spec hnet (initWires n) hlen0
  have hagree : ∀ r < n, (if ((initWires n).getD r 0).testBit m then 1 else 0) =
      if m.testBit r then 1 else 0 := fun r hr => by rw [htb0 r hr m hm]
  have heq_i : (if ((runSlice net (initWires n)).getD i 0).testBit m then 1 else 0) =
      if (runBits net m).testBit i then 1 else 0 := by
    rw [hval1 m hm i (by omega), run_congr_lt hnet hagree i (by omega)]
    exact (congrFun (runBits_eq_run net m) i).symm
  have heq_j : (if ((runSlice net (initWires n)).getD (i + 1) 0).testBit m then 1 else 0) =
      if (runBits net m).testBit (i + 1) then 1 else 0 := by
    rw [hval1 m hm (i + 1) hi, run_congr_lt hnet hagree (i + 1) hi]
    exact (congrFun (runBits_eq_run net m) (i + 1)).symm
  have hwi : ((runSlice net (initWires n)).getD i 0).testBit m = true := by
    rw [hbi] at heq_i
    cases hc : ((runSlice net (initWires n)).getD i 0).testBit m
    · rw [hc] at heq_i; simp only [Bool.false_eq_true, ite_false, ite_true] at heq_i; omega
    · rfl
  have hwj := isSortedSlice_sound (runSlice net (initWires n)) hs i (by omega) m hwi
  rw [hwj] at heq_j
  cases hc : (runBits net m).testBit (i + 1)
  · simp [hc] at heq_j
  · rfl

theorem size_upper_of_check {n L : Nat} (net : List (Nat × Nat))
    (hn : checkIsNetwork n net = true)
    (hs : checkBitSliced n net = true)
    (hl : net.length ≤ L) : SizeUpperBound n L :=
  ⟨net, isNetwork_of_check hn, sorts_of_checkBitSliced hn hs, hl⟩

theorem depth_upper_of_check {n D : Nat} (net : List (Nat × Nat))
    (hn : checkIsNetwork n net = true)
    (hs : checkBitSliced n net = true)
    (hd : depth n net ≤ D) : DepthUpperBound n D :=
  ⟨net, isNetwork_of_check hn, sorts_of_checkBitSliced hn hs, hd⟩

/-! ### Concrete kernel-verified upper bounds -/

/-- Optimal `n = 4` network (size 5, depth 3). -/
def witnessNet4 : List (Nat × Nat) :=
  [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]

/-- Optimal `n = 8` Batcher odd-even network (size 19, depth 6). -/
def witnessNet8 : List (Nat × Nat) :=
  [(0, 2), (1, 3), (4, 6), (5, 7),
   (0, 4), (1, 5), (2, 6), (3, 7),
   (0, 1), (2, 3), (4, 5), (6, 7),
   (2, 4), (3, 5), (1, 4), (3, 6),
   (1, 2), (3, 4), (5, 6)]

/-- Optimal `n = 9` network (size 25, depth 7). -/
def witnessNet9 : List (Nat × Nat) :=
  [(0, 3), (1, 7), (2, 5), (4, 8),
   (0, 7), (2, 4), (3, 8), (5, 6),
   (0, 2), (1, 3), (4, 5), (7, 8),
   (1, 4), (3, 6), (5, 7),
   (0, 1), (2, 4), (3, 5), (6, 8),
   (2, 3), (4, 5), (6, 7),
   (1, 2), (3, 4), (5, 6)]

theorem size_upper_4_bitsliced : SizeUpperBound 4 5 :=
  size_upper_of_check witnessNet4 (by decide) (by decide) (by decide)

theorem depth_upper_4_bitsliced : DepthUpperBound 4 3 :=
  depth_upper_of_check witnessNet4 (by decide) (by decide) (by decide)

theorem size_upper_8 : SizeUpperBound 8 19 :=
  size_upper_of_check witnessNet8 (by decide) (by decide) (by decide)

theorem depth_upper_8 : DepthUpperBound 8 6 :=
  depth_upper_of_check witnessNet8 (by decide) (by decide) (by decide)

theorem size_upper_9 : SizeUpperBound 9 25 :=
  size_upper_of_check witnessNet9 (by decide) (by decide) (by decide)

theorem depth_upper_9 : DepthUpperBound 9 7 :=
  depth_upper_of_check witnessNet9 (by decide) (by decide) (by decide)

end LeapsInBounds.SortingNetwork
