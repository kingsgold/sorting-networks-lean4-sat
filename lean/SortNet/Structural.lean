import SortNet.Verify

/-!
# Structural theorems, exact `n = 5, 6` bounds, and symmetry breaking

Formalizes the structural theorems relied upon by the Round 1–2 GPU/SAT
sorting-network search and lifting pipelines, in pure Lean 4 Core:

1. **Knuth's mandatory adjacent-comparator theorem** (TAOCP 5.3.4 Ex. 37),
   its linear corollary `S(n) ≥ n - 1`, and lossless prefix `missingAdj`
   suffix-length lower bounds.
2. **Soundness of redundant-comparator pruning** (both Boolean and `Nat` forms,
   preserving `IsNetwork`, `Sorts`, and `depth ≤`).
3. **Knuth's canonical first- and first-two-comparator symmetry breaking** via
   transposition relabeling composed with Knuth's standardization (`swapStandardize`),
   preserving exact length, standardness, and `depth ≤`.
4. **Exact small bounds `S(5) = 9`, `D(5) = 5`, `S(6) = 12`, `D(6) = 5`**,
   kernel-verified concrete upper bounds for `n = 5, 6, 7, 10`, and unconditional
   Van Voorhis lifting of size and depth lower bounds through `n = 16` (and beyond).
5. **Simultaneous 2-value (`+∞` and `-∞`) trace-deletion (`pruneMinMax`)**, with
   exact length identity accounting for shared comparators (`traceSharedLen`),
   depth preservation, and 2-step Van Voorhis lower bounds (`size_lower_step2`).
6. **Conditional depth and size lifting table** for `leaps-in-bounds` targets.
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 1. Knuth's mandatory adjacent-comparator theorem -/

private def adjTestVec (k w : Nat) : Nat :=
  if w < k then 0 else if w = k then 1 else if w = k + 1 then 0 else 1

private theorem applyComparator_adjTestVec {k : Nat} {c : Nat × Nat}
    (h1 : c ≠ (k, k + 1)) (h2 : c ≠ (k + 1, k)) :
    applyComparator (adjTestVec k) c = adjTestVec k := by
  apply applyComparator_id_of_le
  simp only [adjTestVec]
  by_cases hi1 : min c.1 c.2 < k
  · simp [hi1]
  · by_cases hi2 : min c.1 c.2 = k
    · by_cases hj1 : max c.1 c.2 < k
      · omega
      · by_cases hj2 : max c.1 c.2 = k
        · simp [hi2, hj2]
        · by_cases hj3 : max c.1 c.2 = k + 1
          · exfalso
            rcases c with ⟨a, b⟩
            simp only at hi2 hj3
            rcases Nat.le_total a b with hab | hab
            · rw [Nat.min_eq_left hab] at hi2
              rw [Nat.max_eq_right hab] at hj3
              exact h1 (Prod.ext hi2 hj3)
            · rw [Nat.min_eq_right hab] at hi2
              rw [Nat.max_eq_left hab] at hj3
              exact h2 (Prod.ext hj3 hi2)
          · simp [hi2, hj1, hj2, hj3]
    · by_cases hi3 : min c.1 c.2 = k + 1
      · simp [hi3]
      · have hj_gt : k + 1 < max c.1 c.2 := by omega
        have hj1 : ¬ max c.1 c.2 < k := by omega
        have hj2 : max c.1 c.2 ≠ k := by omega
        have hj3 : max c.1 c.2 ≠ k + 1 := by omega
        simp [hi1, hi2, hi3, hj1, hj2, hj3]

private theorem run_adjTestVec {k : Nat} {net : List (Nat × Nat)}
    (h1 : (k, k + 1) ∉ net) (h2 : (k + 1, k) ∉ net) :
    run net (adjTestVec k) = adjTestVec k := by
  induction net with
  | nil => rfl
  | cons c cs ih =>
    have hc1 : c ≠ (k, k + 1) := fun heq => h1 (by simp [heq])
    have hc2 : c ≠ (k + 1, k) := fun heq => h2 (by simp [heq])
    rw [run_cons, applyComparator_adjTestVec hc1 hc2]
    exact ih (fun hm => h1 (by simp [hm])) (fun hm => h2 (by simp [hm]))

/-- Knuth's mandatory adjacent-comparator theorem (TAOCP 5.3.4 Ex. 37):
every sorting network on `n` wires contains a comparator between `k` and `k + 1`
for every `k + 1 < n`. -/
theorem exists_adj_of_sorts {n k : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hk : k + 1 < n) :
    (k, k + 1) ∈ net ∨ (k + 1, k) ∈ net := by
  have _ := hn
  by_cases h1 : (k, k + 1) ∈ net
  · exact Or.inl h1
  · by_cases h2 : (k + 1, k) ∈ net
    · exact Or.inr h2
    · exfalso
      have hle := hs (adjTestVec k) k (k + 1) (Nat.le_succ k) hk
      rw [run_adjTestVec h1 h2] at hle
      have hlt : ¬ k < k := by omega
      have hlt2 : ¬ k + 1 < k := by omega
      simp [adjTestVec, hlt, hlt2] at hle

/-- Oriented form of Knuth's mandatory adjacent-comparator theorem. -/
theorem exists_adj_of_sorts_oriented {n k : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hk : k + 1 < n) :
    (k, k + 1) ∈ orientNet net := by
  simp only [orientNet, List.mem_map]
  rcases exists_adj_of_sorts hn hs hk with h | h
  · refine ⟨(k, k + 1), h, ?_⟩
    exact Prod.ext (by omega) (by omega)
  · refine ⟨(k + 1, k), h, ?_⟩
    exact Prod.ext (by omega) (by omega)

/-- Adjacent wire indices `k ∈ {0, …, n - 2}` not yet joined by a comparator in `pref`. -/
def missingAdj (n : Nat) (pref : List (Nat × Nat)) : List Nat :=
  (List.range (n - 1)).filter fun k => !(orientNet pref).contains (k, k + 1)

theorem mem_orient_suffix_of_missingAdj {n k : Nat} {pref suf : List (Nat × Nat)}
    (hn : IsNetwork n (pref ++ suf)) (hs : Sorts n (pref ++ suf))
    (hm : k ∈ missingAdj n pref) :
    (k, k + 1) ∈ orientNet suf := by
  simp only [missingAdj, List.mem_filter, List.mem_range, Bool.not_eq_true'] at hm
  have hmem := exists_adj_of_sorts_oriented hn hs (k := k) (by omega)
  simp only [orientNet, List.map_append, List.mem_append] at hmem
  rcases hmem with hp | hsf
  · exfalso
    have hc : (orientNet pref).contains (k, k + 1) = true := List.contains_iff_mem.mpr hp
    rw [hc] at hm
    cases hm.2
  · exact hsf

private theorem le_length_of_adj_mem (ks : List Nat) (hnd : ks.Nodup) :
    ∀ (l : List (Nat × Nat)), (∀ k ∈ ks, (k, k + 1) ∈ l) → ks.length ≤ l.length := by
  induction ks with
  | nil => intro _ _; simp
  | cons k rest ih =>
    intro l hall
    have ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hmem := hall k (by simp)
    have hih := ih hnd' (l.erase (k, k + 1)) (by
      intro r hr
      have hne : (r, r + 1) ≠ (k, k + 1) := by
        intro heq
        have : r = k := congrArg Prod.fst heq
        exact hnot (this ▸ hr)
      exact (List.mem_erase_of_ne hne).mpr (hall r (by simp [hr])))
    have her := List.length_erase_of_mem hmem
    have hpos : 0 < l.length := List.length_pos_of_mem hmem
    simp only [List.length_cons]
    omega

private theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {xs : List α},
    xs.Nodup → (xs.filter p).Nodup
  | [], h => h
  | x :: xs, h => by
    have ⟨hnot, hxs⟩ := List.nodup_cons.mp h
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => hnot (List.mem_filter.mp hm).1, nodup_filter p hxs⟩
    · exact nodup_filter p hxs

/-- Lossless `missing_adj` pruning bound: any suffix completing `pref` into a
sorting network on `n` wires has at least `(missingAdj n pref).length` comparators. -/
theorem suffix_length_ge_missingAdj {n : Nat} {pref suf : List (Nat × Nat)}
    (hn : IsNetwork n (pref ++ suf)) (hs : Sorts n (pref ++ suf)) :
    (missingAdj n pref).length ≤ suf.length := by
  have hnd : (missingAdj n pref).Nodup := nodup_filter _ List.nodup_range
  have hle := le_length_of_adj_mem (missingAdj n pref) hnd (orientNet suf)
    (fun k hk => mem_orient_suffix_of_missingAdj hn hs hk)
  rwa [orientNet_length] at hle

/-- Every sorting network extending `pref` has total length at least
`pref.length + (missingAdj n pref).length`. -/
theorem size_lower_prefix_missingAdj {n : Nat} {pref suf : List (Nat × Nat)}
    (hn : IsNetwork n (pref ++ suf)) (hs : Sorts n (pref ++ suf)) :
    pref.length + (missingAdj n pref).length ≤ (pref ++ suf).length := by
  have h := suffix_length_ge_missingAdj hn hs
  simp only [List.length_append]
  omega

/-- Linear size lower bound `S(n) ≥ n - 1` for all `n ≥ 1`, directly from
Knuth's mandatory adjacent-comparator theorem. -/
theorem size_lower_pred : ∀ n ≥ 1, SizeLowerBound n (n - 1) := by
  intro n _ net hn hs
  have h := suffix_length_ge_missingAdj (pref := []) (suf := net) hn hs
  have hfilt : missingAdj n [] = List.range (n - 1) := by
    simp only [missingAdj, orientNet, List.map_nil, List.contains_nil, Bool.not_false]
    exact List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [hfilt, List.length_range] at h
  exact h

/-! ### 2. Soundness of redundant-comparator pruning -/

/-- Comparator `c` is redundant after `pref` if every Boolean output of `pref`
already places `min c.1 c.2` at or below `max c.1 c.2`. -/
def IsRedundant (pref : List (Nat × Nat)) (c : Nat × Nat) : Prop :=
  ∀ b : Nat → Bool,
    run pref (boolToNatVec b) (min c.1 c.2) ≤ run pref (boolToNatVec b) (max c.1 c.2)

/-- Boolean redundancy implies redundancy on every `Nat`-valued input via `run_threshold`. -/
theorem isRedundant_nat {pref : List (Nat × Nat)} {c : Nat × Nat}
    (hred : IsRedundant pref c) (v : Nat → Nat) :
    run pref v (min c.1 c.2) ≤ run pref v (max c.1 c.2) := by
  let t := run pref v (min c.1 c.2)
  let b : Nat → Bool := fun k => decide (t ≤ v k)
  have hbv : boolToNatVec b = fun k => if t ≤ v k then 1 else 0 := by
    funext k; simp [boolToNatVec, b]
  have hle := hred b
  rw [hbv, run_threshold] at hle
  change (if t ≤ t then 1 else 0) ≤ (if t ≤ run pref v (max c.1 c.2) then 1 else 0) at hle
  simp only [Nat.le_refl, ite_true] at hle
  by_cases h : t ≤ run pref v (max c.1 c.2)
  · exact h
  · simp [h] at hle

theorem isRedundant_iff_nat {pref : List (Nat × Nat)} {c : Nat × Nat} :
    IsRedundant pref c ↔
      ∀ v : Nat → Nat, run pref v (min c.1 c.2) ≤ run pref v (max c.1 c.2) :=
  ⟨fun h => isRedundant_nat h, fun h b => h (boolToNatVec b)⟩

theorem run_erase_redundant {pref suf : List (Nat × Nat)} {c : Nat × Nat}
    (hred : IsRedundant pref c) (v : Nat → Nat) :
    run (pref ++ c :: suf) v = run (pref ++ suf) v := by
  rw [run_append, run_cons, applyComparator_id_of_le _ c (isRedundant_nat hred v), ← run_append]

/-- Deleting a redundant comparator preserves `Sorts` (and conversely). -/
theorem sorts_erase_redundant {n : Nat} {pref suf : List (Nat × Nat)} {c : Nat × Nat}
    (hred : IsRedundant pref c) :
    Sorts n (pref ++ c :: suf) ↔ Sorts n (pref ++ suf) := by
  constructor <;> intro hs v i j hij hj
  · rw [← run_erase_redundant hred]; exact hs v i j hij hj
  · rw [run_erase_redundant hred]; exact hs v i j hij hj

/-- Standard-comparator form of redundant-comparator pruning soundness. -/
theorem sorts_erase_redundant_std {n : Nat} {pref suf : List (Nat × Nat)} {c : Nat × Nat}
    (hle : c.1 ≤ c.2)
    (hred : ∀ b : Nat → Bool, run pref (boolToNatVec b) c.1 ≤ run pref (boolToNatVec b) c.2) :
    Sorts n (pref ++ c :: suf) → Sorts n (pref ++ suf) := by
  apply (sorts_erase_redundant _).mp
  intro b
  rw [Nat.min_eq_left hle, Nat.max_eq_right hle]
  exact hred b

/-- Deleting any comparator preserves `IsNetwork`. -/
theorem isNetwork_erase_comp {n : Nat} {pref suf : List (Nat × Nat)} {c : Nat × Nat}
    (hn : IsNetwork n (pref ++ c :: suf)) : IsNetwork n (pref ++ suf) := by
  have ⟨h1, h2⟩ := isNetwork_append.mp hn
  exact isNetwork_append.mpr ⟨h1, (isNetwork_cons.mp h2).2⟩

/-- Deleting any comparator never increases network depth. -/
theorem depth_erase_comp_le {n : Nat} (pref suf : List (Nat × Nat)) (c : Nat × Nat) :
    depth n (pref ++ suf) ≤ depth n (pref ++ c :: suf) := by
  apply depth_le_of_steps_le
  intro k hk
  refine ⟨k, hk, ?_⟩
  rw [steps_eq_stepsFrom, steps_eq_stepsFrom, stepsFrom_append, stepsFrom_append, stepsFrom_cons]
  exact stepsFrom_mono (fun x => le_stepOne (stepsFrom (fun _ => 0) pref) c x) suf k

/-- No comparator in a minimum-length sorting network is redundant. -/
theorem not_redundant_of_min_length {n : Nat} {pref suf : List (Nat × Nat)} {c : Nat × Nat}
    (hn : IsNetwork n (pref ++ c :: suf)) (hs : Sorts n (pref ++ c :: suf))
    (hmin : ∀ net', IsNetwork n net' → Sorts n net' → (pref ++ c :: suf).length ≤ net'.length) :
    ¬ IsRedundant pref c := by
  intro hred
  have hle := hmin (pref ++ suf) (isNetwork_erase_comp hn) ((sorts_erase_redundant hred).mp hs)
  simp only [List.length_append, List.length_cons] at hle
  omega

/-! ### 3. Knuth's canonical first- and first-two-comparator symmetry breaking -/

/-- Every comparator in `net` is oriented strictly upward (`c.1 < c.2`). -/
def IsStandard (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, c.1 < c.2

/-- Orient `net`, swap wire labels `a` and `b`, and re-standardize via Knuth's
standardization algorithm. -/
def swapStandardize (a b : Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  standardize (mapNet (swapNat a b) (orientNet net))

theorem swapStandardize_length (a b : Nat) (net : List (Nat × Nat)) :
    (swapStandardize a b net).length = net.length := by
  simp [swapStandardize, standardize_length]

theorem swapStandardize_isNetwork {n a b : Nat} (ha : a < n) (hb : b < n)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsNetwork n (swapStandardize a b net) :=
  standardize_isNetwork (isNetwork_mapNet_swap ha hb (orientNet_isNetwork hn))

theorem swapStandardize_standard {n a b : Nat} (ha : a < n) (hb : b < n)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsStandard (swapStandardize a b net) := by
  intro c hc
  have hle := standardize_std (mapNet (swapNat a b) (orientNet net)) c hc
  have hne := (swapStandardize_isNetwork ha hb hn c hc).2.2
  omega

theorem swapStandardize_depth_le {n a b : Nat} (ha : a < n) (hb : b < n)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    depth n (swapStandardize a b net) ≤ depth n net := by
  have hg := orientNet_isNetwork hn
  have h1 := standardize_depth_le (isNetwork_mapNet_swap ha hb hg)
  have h2 : depth n (mapNet (swapNat a b) (orientNet net)) ≤ depth n (orientNet net) := by
    apply depth_le_of_steps_le
    intro k hk
    refine ⟨swapNat a b k, swapNat_lt ha hb hk, ?_⟩
    rw [steps_eq_stepsFrom, steps_eq_stepsFrom, stepsFrom_mapNet_swap]
    exact Nat.le_refl _
  rw [orientNet_depth] at h2
  exact Nat.le_trans h1 h2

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

private theorem drun_swap_of_dsorts {n a b : Nat} (ha : a < n) (hb : b < n)
    {g : List (Nat × Nat)} (hg : IsNetwork n g) (hs : DSorts n g) :
    ∀ k < n, drun g (swapNat a b) k = k := by
  have hstep : ∀ t ≤ n, ∀ k < n,
      (if t ≤ drun g (swapNat a b) k then 1 else 0) = if t ≤ k then 1 else 0 := by
    intro t ht
    have hcomp : drun g (fun x => if t ≤ swapNat a b x then 1 else 0) =
        fun k => if t ≤ drun g (swapNat a b) k then 1 else 0 :=
      drun_comp_mono (threshold_mono t) g (swapNat a b)
    have huniq := sorted_bool_unique ht
      (f := drun g (fun x => if t ≤ swapNat a b x then 1 else 0))
      (drun_le_one hg (fun x _ => by split <;> omega))
      (hs _)
      (by rw [drun_sumRange hg, sumRange_comp_swap ha hb (fun y => if t ≤ y then 1 else 0),
              sumRange_stepVec])
    intro k hk
    have := huniq k hk
    rwa [hcomp] at this
  intro k hk
  have h1 := hstep k (by omega) k hk
  have h2 := hstep (k + 1) (by omega) k hk
  simp only [Nat.le_refl, ite_true] at h1
  by_cases hge : k ≤ drun g (swapNat a b) k
  · by_cases hgt : k + 1 ≤ drun g (swapNat a b) k
    · simp only [hgt, ite_true] at h2
      split at h2 <;> omega
    · omega
  · simp [hge] at h1

/-- Transposition relabeling followed by Knuth standardization preserves `Sorts`. -/
theorem swapStandardize_sorts {n a b : Nat} (ha : a < n) (hb : b < n)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) (hs : Sorts n net) :
    Sorts n (swapStandardize a b net) := by
  let g := orientNet net
  let g₁ := mapNet (swapNat a b) g
  have hg : IsNetwork n g := orientNet_isNetwork hn
  have hds : DSorts n g := fun v i j hij hj => by rw [drun_orientNet]; exact hs v i j hij hj
  have hg₁ : IsNetwork n g₁ := isNetwork_mapNet_swap ha hb hg
  have hstd : ∀ c ∈ standardize g₁, c.1 ≤ c.2 := standardize_std g₁
  have hid : ∀ x < n, drun g₁ id x = swapNat a b x := by
    intro x hx
    have hinv : (fun k => swapNat a b (swapNat a b k)) = id := by
      funext k; exact swapNat_involutive a b k
    have h1 := drun_mapNet_swap a b g (swapNat a b) x
    rw [hinv] at h1
    change drun g₁ id x = drun g (swapNat a b) (swapNat a b x) at h1
    rw [h1, drun_swap_of_dsorts ha hb hg hds _ (swapNat_lt ha hb hx)]
  have hperm : ∀ k < n, stdPerm g₁ k = swapNat a b k := by
    intro k hk
    have h1 : k = drun (standardize g₁) id k := (congrFun (drun_std_id hstd) k).symm
    rw [standardize_drun, hid _ (stdPerm_lt hg₁ hk)] at h1
    have h2 := congrArg (swapNat a b) h1.symm
    rwa [swapNat_involutive] at h2
  intro v i j hij hj
  change run (standardize g₁) v i ≤ run (standardize g₁) v j
  rw [← drun_eq_run_of_std hstd, standardize_drun, standardize_drun,
    hperm i (by omega), hperm j hj]
  have hv : v = fun k => v (swapNat a b (swapNat a b k)) := by
    funext k; rw [swapNat_involutive]
  have heval : ∀ r, drun g₁ v (swapNat a b r) = drun g (fun k => v (swapNat a b k)) r := by
    intro r
    change drun (mapNet (swapNat a b) g) v (swapNat a b r) = _
    have hms := drun_mapNet_swap a b g (fun k => v (swapNat a b k)) (swapNat a b r)
    rw [← hv, swapNat_involutive] at hms
    exact hms
  rw [heval i, heval j]
  exact hds (fun k => v (swapNat a b k)) i j hij hj

private theorem swapStandardize_cons_of_le (a b p q : Nat) (rest : List (Nat × Nat))
    (hpq : p ≤ q) (hspq : swapNat a b p ≤ swapNat a b q) :
    ∃ rest', swapStandardize a b ((p, q) :: rest) = (swapNat a b p, swapNat a b q) :: rest' := by
  refine ⟨standardize (mapNet (swapNat a b) (orientNet rest)), ?_⟩
  simp only [swapStandardize, orientNet, List.map_cons, Nat.min_eq_left hpq, Nat.max_eq_right hpq,
    mapNet_cons]
  rw [standardize]
  simp only [hspq, ite_true]

private theorem swapStandardize_cons2_of_le (a b p₁ q₁ p₂ q₂ : Nat) (rest : List (Nat × Nat))
    (hpq₁ : p₁ ≤ q₁) (hpq₂ : p₂ ≤ q₂)
    (hs₁ : swapNat a b p₁ ≤ swapNat a b q₁) (hs₂ : swapNat a b p₂ ≤ swapNat a b q₂) :
    ∃ rest', swapStandardize a b ((p₁, q₁) :: (p₂, q₂) :: rest) =
      (swapNat a b p₁, swapNat a b q₁) :: (swapNat a b p₂, swapNat a b q₂) :: rest' := by
  refine ⟨standardize (mapNet (swapNat a b) (orientNet rest)), ?_⟩
  simp only [swapStandardize, orientNet, List.map_cons,
    Nat.min_eq_left hpq₁, Nat.max_eq_right hpq₁,
    Nat.min_eq_left hpq₂, Nat.max_eq_right hpq₂, mapNet_cons]
  rw [standardize]
  simp only [hs₁, ite_true]
  rw [standardize]
  simp only [hs₂, ite_true]

/-- Knuth's first-comparator canonicalization: every sorting network on `n ≥ 2` wires
is non-empty and equivalent (same length, depth no larger, all comparators strictly
standard) to a sorting network beginning with `(0, 1)`. -/
theorem canonical_first_comparator {n : Nat} {net : List (Nat × Nat)}
    (hn2 : 2 ≤ n) (hn : IsNetwork n net) (hs : Sorts n net) :
    net ≠ [] ∧ ∃ net', IsNetwork n net' ∧ Sorts n net' ∧ net'.length = net.length ∧
      IsStandard net' ∧ depth n net' ≤ depth n net ∧ net'.head? = some (0, 1) := by
  have hlen_ge : 1 ≤ net.length := by
    have := size_lower_pred n (by omega) net hn hs
    omega
  cases net with
  | nil => simp at hlen_ge
  | cons c cs =>
    refine ⟨by simp, ?_⟩
    have ⟨⟨hc1, hc2, hcne⟩, hcs⟩ := isNetwork_cons.mp hn
    let p := min c.1 c.2
    let q := max c.1 c.2
    have hpq : p < q := by omega
    have hqn : q < n := by omega
    let net₀ := (p, q) :: cs
    have hn₀ : IsNetwork n net₀ := isNetwork_cons.mpr ⟨⟨by omega, hqn, by omega⟩, hcs⟩
    have hs₀ : Sorts n net₀ := by
      intro v i j hij hj
      simp only [net₀, run_cons]
      have hcmp : applyComparator v (p, q) = applyComparator v c := by
        simp only [p, q]
        rcases Nat.le_total c.1 c.2 with h | h
        · rw [Nat.min_eq_left h, Nat.max_eq_right h]
        · rw [Nat.min_eq_right h, Nat.max_eq_left h, applyComparator_swap]
      rw [hcmp]
      exact hs v i j hij hj
    have hd₀ : depth n net₀ = depth n (c :: cs) := by
      rw [← orientNet_depth n net₀, ← orientNet_depth n (c :: cs)]
      simp only [net₀, orientNet, List.map_cons, Nat.min_eq_left (Nat.le_of_lt hpq),
        Nat.max_eq_right (Nat.le_of_lt hpq), p, q]
    -- Step 1: swap 0 and p -> head becomes (0, q)
    let net₁ := swapStandardize 0 p net₀
    have hsp0 : swapNat 0 p p = 0 := by simp [swapNat]
    have hsq0 : swapNat 0 p q = q := by
      simp [swapNat, show q ≠ 0 by omega, show q ≠ p by omega]
    let ⟨r₁, hr₁⟩ := swapStandardize_cons_of_le 0 p p q cs (by omega) (by omega)
    rw [hsp0, hsq0] at hr₁
    have hn₁ : IsNetwork n net₁ := swapStandardize_isNetwork (by omega) (by omega) hn₀
    have hs₁ : Sorts n net₁ := swapStandardize_sorts (by omega) (by omega) hn₀ hs₀
    have hl₁ : net₁.length = (c :: cs).length := by
      simp [net₁, swapStandardize_length, net₀]
    have hd₁ : depth n net₁ ≤ depth n (c :: cs) := by
      rw [← hd₀]; exact swapStandardize_depth_le (by omega) (by omega) hn₀
    -- Step 2: swap 1 and q -> head becomes (0, 1)
    let net₂ := swapStandardize 1 q net₁
    have hs01 : swapNat 1 q 0 = 0 := by simp [swapNat, show (0 : Nat) ≠ q by omega]
    have hsq1 : swapNat 1 q q = 1 := by simp [swapNat]
    let ⟨r₂, hr₂⟩ := swapStandardize_cons_of_le 1 q 0 q r₁ (by omega) (by omega)
    rw [hs01, hsq1, ← hr₁] at hr₂
    refine ⟨net₂, swapStandardize_isNetwork (by omega) hqn hn₁,
      swapStandardize_sorts (by omega) hqn hn₁ hs₁,
      by rw [swapStandardize_length, hl₁],
      swapStandardize_standard (by omega) hqn hn₁,
      Nat.le_trans (swapStandardize_depth_le (by omega) hqn hn₁) hd₁,
      by simp [net₂, net₁, net₀, hr₂]⟩

private def dropLeading (c : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | d :: ds => if d = c then dropLeading c ds else d :: ds

private theorem dropLeading_length_le (c : Nat × Nat) (xs : List (Nat × Nat)) :
    (dropLeading c xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dropLeading]
  | cons d ds ih =>
    simp only [dropLeading]
    split
    · simp only [List.length_cons]; omega
    · exact Nat.le_refl _

private theorem dropLeading_isNetwork {n : Nat} (c : Nat × Nat) {xs : List (Nat × Nat)}
    (hx : IsNetwork n xs) : IsNetwork n (dropLeading c xs) := by
  induction xs with
  | nil => simp [dropLeading, isNetwork_nil]
  | cons d ds ih =>
    simp only [dropLeading]
    split
    · exact ih (isNetwork_cons.mp hx).2
    · exact hx

private theorem dropLeading_standard (c : Nat × Nat) {xs : List (Nat × Nat)}
    (hs : IsStandard xs) : IsStandard (dropLeading c xs) := by
  induction xs with
  | nil => intro x hx; simp [dropLeading] at hx
  | cons d ds ih =>
    simp only [dropLeading]
    split
    · exact ih (fun x hx => hs x (by simp [hx]))
    · exact hs

private theorem dropLeading_sorts {n : Nat} (c : Nat × Nat) {xs : List (Nat × Nat)}
    (hs : Sorts n (c :: xs)) : Sorts n (c :: dropLeading c xs) := by
  induction xs with
  | nil => simpa [dropLeading] using hs
  | cons d ds ih =>
    simp only [dropLeading]
    split
    · next heq =>
      subst heq
      apply ih
      intro v i j hij hj
      have h := hs v i j hij hj
      simpa only [run_cons, applyComparator_idempotent] using h
    · exact hs

private theorem dropLeading_depth_le {n : Nat} (c : Nat × Nat) (xs : List (Nat × Nat)) :
    depth n (c :: dropLeading c xs) ≤ depth n (c :: xs) := by
  induction xs with
  | nil => simp [dropLeading]
  | cons d ds ih =>
    simp only [dropLeading]
    split
    · have hdel := depth_erase_comp_le (n := n) [c] ds d
      simp only [List.cons_append, List.nil_append] at hdel
      exact Nat.le_trans ih hdel
    · exact Nat.le_refl _

private theorem dropLeading_head_ne (c : Nat × Nat) (xs : List (Nat × Nat))
    {d : Nat × Nat} {rest : List (Nat × Nat)} (h : dropLeading c xs = d :: rest) : d ≠ c := by
  induction xs with
  | nil => simp [dropLeading] at h
  | cons x xs' ih =>
    simp only [dropLeading] at h
    split at h
    · exact ih h
    · next hne =>
      injection h with h1 _
      exact h1 ▸ hne

/-- Knuth's canonical first-two-comparator theorem (for all `n ≥ 3`):
every sorting network on `n ≥ 3` wires reduces to a strictly standard sorting network
of length `≤ net.length` and depth `≤ depth n net` starting with `(0, 1) :: c₂ :: rest`
where `c₂ ∈ [(0, 2), (1, 2), (2, 3)]`. -/
theorem canonical_first_two_comparators_gen {n : Nat} {net : List (Nat × Nat)}
    (hn3 : 3 ≤ n) (hn : IsNetwork n net) (hs : Sorts n net) :
    ∃ c₂ rest, c₂ ∈ [(0, 2), (1, 2), (2, 3)] ∧
      IsNetwork n ((0, 1) :: c₂ :: rest) ∧ Sorts n ((0, 1) :: c₂ :: rest) ∧
      ((0, 1) :: c₂ :: rest).length ≤ net.length ∧
      IsStandard ((0, 1) :: c₂ :: rest) ∧
      depth n ((0, 1) :: c₂ :: rest) ≤ depth n net := by
  let ⟨_, net₁, hn₁, hs₁, hl₁, hstd₁, hd₁, hhead⟩ := canonical_first_comparator (by omega) hn hs
  cases net₁ with
  | nil => simp at hhead
  | cons c₁ cs₁ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have ⟨hc₁, hcs₁⟩ := isNetwork_cons.mp hn₁
    have hcs₁_std : IsStandard cs₁ := fun x hx => hstd₁ x (by simp [hx])
    let cs₂ := dropLeading (0, 1) cs₁
    have hn₂ : IsNetwork n ((0, 1) :: cs₂) :=
      isNetwork_cons.mpr ⟨hc₁, dropLeading_isNetwork (0, 1) hcs₁⟩
    have hs₂ : Sorts n ((0, 1) :: cs₂) := dropLeading_sorts (0, 1) hs₁
    have hstd₂ : IsStandard ((0, 1) :: cs₂) := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact dropLeading_standard (0, 1) hcs₁_std x hx
    have hl₂ : ((0, 1) :: cs₂).length ≤ net.length := by
      have := dropLeading_length_le (0, 1) cs₁
      simp only [cs₂, List.length_cons] at hl₁ ⊢
      omega
    have hd₂ : depth n ((0, 1) :: cs₂) ≤ depth n net :=
      Nat.le_trans (dropLeading_depth_le (0, 1) cs₁) hd₁
    cases hcs₂_eq : cs₂ with
    | nil =>
      rw [hcs₂_eq] at hn₂ hs₂
      have hge := size_lower_pred n (by omega) [(0, 1)] hn₂ hs₂
      simp at hge
      omega
    | cons d ds =>
      rw [hcs₂_eq] at hn₂ hs₂ hstd₂ hl₂ hd₂
      have hd_ne : d ≠ (0, 1) := dropLeading_head_ne (0, 1) cs₁ hcs₂_eq
      rcases d with ⟨p, q⟩
      have hd_net := (isNetwork_cons.mp (isNetwork_cons.mp hn₂).2).1
      have hpq : p < q := hstd₂ (p, q) (by simp)
      have hqn : q < n := hd_net.2.1
      by_cases hp0 : p = 0
      · subst hp0
        have hq2 : 2 ≤ q := by
          by_cases hq1 : q = 1
          · subst hq1; exact absurd rfl hd_ne
          · omega
        have hs0 : swapNat 2 q 0 = 0 := by simp [swapNat]; omega
        have hs1 : swapNat 2 q 1 = 1 := by simp [swapNat]; omega
        have hsq : swapNat 2 q q = 2 := by simp [swapNat]
        let ⟨rest, hrest⟩ := swapStandardize_cons2_of_le 2 q 0 1 0 q ds
          (by omega) (by omega) (by omega) (by omega)
        rw [hs0, hs1, hsq] at hrest
        refine ⟨(0, 2), rest, by simp, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← hrest]; exact swapStandardize_isNetwork (by omega) hqn hn₂
        · rw [← hrest]; exact swapStandardize_sorts (by omega) hqn hn₂ hs₂
        · rw [← hrest, swapStandardize_length]; exact hl₂
        · rw [← hrest]; exact swapStandardize_standard (by omega) hqn hn₂
        · rw [← hrest]; exact Nat.le_trans (swapStandardize_depth_le (by omega) hqn hn₂) hd₂
      · by_cases hp1 : p = 1
        · subst hp1
          have hq2 : 2 ≤ q := by omega
          have hs0 : swapNat 2 q 0 = 0 := by simp [swapNat]; omega
          have hs1 : swapNat 2 q 1 = 1 := by simp [swapNat]; omega
          have hsq : swapNat 2 q q = 2 := by simp [swapNat]
          let ⟨rest, hrest⟩ := swapStandardize_cons2_of_le 2 q 0 1 1 q ds
            (by omega) (by omega) (by omega) (by omega)
          rw [hs0, hs1, hsq] at hrest
          refine ⟨(1, 2), rest, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hrest]; exact swapStandardize_isNetwork (by omega) hqn hn₂
          · rw [← hrest]; exact swapStandardize_sorts (by omega) hqn hn₂ hs₂
          · rw [← hrest, swapStandardize_length]; exact hl₂
          · rw [← hrest]; exact swapStandardize_standard (by omega) hqn hn₂
          · rw [← hrest]; exact Nat.le_trans (swapStandardize_depth_le (by omega) hqn hn₂) hd₂
        · have hp2 : 2 ≤ p := by omega
          have hq3 : 3 ≤ q := by omega
          have hpn : p < n := by omega
          -- First swap 2 and p -> (0, 1) :: (2, q) :: ds₁
          have ha0 : swapNat 2 p 0 = 0 := by simp [swapNat]; omega
          have ha1 : swapNat 2 p 1 = 1 := by simp [swapNat]; omega
          have hap : swapNat 2 p p = 2 := by simp [swapNat]
          have haq : swapNat 2 p q = q := by
            simp [swapNat, show q ≠ 2 by omega, show q ≠ p by omega]
          let ⟨ds₁, hds₁⟩ := swapStandardize_cons2_of_le 2 p 0 1 p q ds
            (by omega) (by omega) (by omega) (by omega)
          rw [ha0, ha1, hap, haq] at hds₁
          have hn₃ : IsNetwork n ((0, 1) :: (2, q) :: ds₁) := by
            rw [← hds₁]; exact swapStandardize_isNetwork (by omega) hpn hn₂
          have hs₃ : Sorts n ((0, 1) :: (2, q) :: ds₁) := by
            rw [← hds₁]; exact swapStandardize_sorts (by omega) hpn hn₂ hs₂
          have hl₃ : ((0, 1) :: (2, q) :: ds₁).length ≤ net.length := by
            rw [← hds₁, swapStandardize_length]; exact hl₂
          have hd₃ : depth n ((0, 1) :: (2, q) :: ds₁) ≤ depth n net := by
            rw [← hds₁]; exact Nat.le_trans (swapStandardize_depth_le (by omega) hpn hn₂) hd₂
          -- Next swap 3 and q -> (0, 1) :: (2, 3) :: rest
          have hb0 : swapNat 3 q 0 = 0 := by simp [swapNat]; omega
          have hb1 : swapNat 3 q 1 = 1 := by simp [swapNat]; omega
          have hb2 : swapNat 3 q 2 = 2 := by simp [swapNat]; omega
          have hbq : swapNat 3 q q = 3 := by simp [swapNat]
          let ⟨rest, hrest⟩ := swapStandardize_cons2_of_le 3 q 0 1 2 q ds₁
            (by omega) (by omega) (by omega) (by omega)
          rw [hb0, hb1, hb2, hbq] at hrest
          refine ⟨(2, 3), rest, by simp, ?_, ?_, ?_, ?_, ?_⟩
          · rw [← hrest]; exact swapStandardize_isNetwork (by omega) hqn hn₃
          · rw [← hrest]; exact swapStandardize_sorts (by omega) hqn hn₃ hs₃
          · rw [← hrest, swapStandardize_length]; exact hl₃
          · rw [← hrest]; exact swapStandardize_standard (by omega) hqn hn₃
          · rw [← hrest]; exact Nat.le_trans (swapStandardize_depth_le (by omega) hqn hn₃) hd₃

/-- Knuth's canonical first-two-comparator theorem for `n ≥ 4`. -/
theorem canonical_first_two_comparators {n : Nat} {net : List (Nat × Nat)}
    (hn4 : 4 ≤ n) (hn : IsNetwork n net) (hs : Sorts n net) :
    ∃ c₂ rest, c₂ ∈ [(0, 2), (1, 2), (2, 3)] ∧
      IsNetwork n ((0, 1) :: c₂ :: rest) ∧ Sorts n ((0, 1) :: c₂ :: rest) ∧
      ((0, 1) :: c₂ :: rest).length ≤ net.length ∧
      IsStandard ((0, 1) :: c₂ :: rest) ∧
      depth n ((0, 1) :: c₂ :: rest) ≤ depth n net :=
  canonical_first_two_comparators_gen (by omega) hn hs

/-- Exact-length form of canonical first-two-comparator symmetry breaking for
minimum-length sorting networks on `n ≥ 4` wires. -/
theorem canonical_first_two_comparators_min {n : Nat} {net : List (Nat × Nat)}
    (hn4 : 4 ≤ n) (hn : IsNetwork n net) (hs : Sorts n net)
    (hmin : ∀ net', IsNetwork n net' → Sorts n net' → net.length ≤ net'.length) :
    ∃ c₂ rest, c₂ ∈ [(0, 2), (1, 2), (2, 3)] ∧
      IsNetwork n ((0, 1) :: c₂ :: rest) ∧ Sorts n ((0, 1) :: c₂ :: rest) ∧
      ((0, 1) :: c₂ :: rest).length = net.length ∧
      IsStandard ((0, 1) :: c₂ :: rest) ∧
      depth n ((0, 1) :: c₂ :: rest) ≤ depth n net := by
  let ⟨c₂, rest, hc₂, hn', hs', hle, hstd', hd'⟩ := canonical_first_two_comparators hn4 hn hs
  have hge := hmin _ hn' hs'
  exact ⟨c₂, rest, hc₂, hn', hs', by omega, hstd', hd'⟩

/-! ### 4. Concrete upper bounds (`n = 5, 6, 7, 10`) -/

/-- Optimal `n = 5` sorting network (size 9, depth 5). -/
def witnessNet5 : List (Nat × Nat) :=
  [(0, 3), (1, 4), (0, 2), (1, 3), (0, 1), (2, 4), (3, 4), (1, 2), (2, 3)]

/-- Optimal `n = 6` sorting network (size 12, depth 5). -/
def witnessNet6 : List (Nat × Nat) :=
  [(0, 5), (1, 3), (2, 4), (1, 2), (3, 4), (0, 3),
   (2, 5), (0, 1), (2, 3), (4, 5), (1, 2), (3, 4)]

/-- Optimal `n = 7` sorting network (size 16, depth 6). -/
def witnessNet7 : List (Nat × Nat) :=
  [(0, 6), (2, 3), (4, 5), (0, 2), (1, 4), (3, 6),
   (0, 1), (2, 5), (3, 4), (1, 2), (4, 6), (2, 3),
   (4, 5), (1, 2), (3, 4), (5, 6)]

/-- Optimal-size `n = 10` sorting network (size 29, depth 8). -/
def witnessNet10Size : List (Nat × Nat) :=
  [(0, 8), (1, 9), (2, 7), (3, 5), (4, 6),
   (0, 2), (1, 4), (5, 8), (7, 9),
   (0, 3), (2, 4), (5, 7), (6, 9),
   (0, 1), (3, 6), (8, 9),
   (1, 5), (2, 3), (4, 8), (6, 7),
   (1, 2), (3, 5), (4, 6), (7, 8),
   (2, 3), (4, 5), (6, 7),
   (3, 4), (5, 6)]

/-- Optimal-depth `n = 10` sorting network (size 31, depth 7). -/
def witnessNet10Depth : List (Nat × Nat) :=
  [(0, 1), (2, 5), (3, 6), (4, 7), (8, 9),
   (0, 6), (1, 8), (2, 4), (3, 9), (5, 7),
   (0, 2), (1, 3), (4, 5), (6, 8), (7, 9),
   (0, 1), (2, 7), (3, 5), (4, 6), (8, 9),
   (1, 2), (3, 4), (5, 6), (7, 8),
   (1, 3), (2, 4), (5, 7), (6, 8),
   (2, 3), (4, 5), (6, 7)]

theorem size_upper_5 : SizeUpperBound 5 9 :=
  size_upper_of_check witnessNet5 (by decide) (by decide) (by decide)

theorem depth_upper_5 : DepthUpperBound 5 5 :=
  depth_upper_of_check witnessNet5 (by decide) (by decide) (by decide)

theorem size_upper_6 : SizeUpperBound 6 12 :=
  size_upper_of_check witnessNet6 (by decide) (by decide) (by decide)

theorem depth_upper_6 : DepthUpperBound 6 5 :=
  depth_upper_of_check witnessNet6 (by decide) (by decide) (by decide)

theorem size_upper_7 : SizeUpperBound 7 16 :=
  size_upper_of_check witnessNet7 (by decide) (by decide) (by decide)

theorem depth_upper_7 : DepthUpperBound 7 6 :=
  depth_upper_of_check witnessNet7 (by decide) (by decide) (by decide)

theorem size_upper_10 : SizeUpperBound 10 29 :=
  size_upper_of_check witnessNet10Size (by decide) (by decide) (by decide)

theorem depth_upper_10 : DepthUpperBound 10 7 :=
  depth_upper_of_check witnessNet10Depth (by decide) (by decide) (by decide)

/-! ### 5. Exact `S(5) ≥ 9` via a kernel-checked 6-layer downward-closed invariant -/

private structure Comp5 where
  i : Nat
  j : Nat
  keep : Nat
  move : Nat
  sh : Nat
  deriving DecidableEq

private def all5 : Nat := 0xffffffff
private def sorted5 : Nat := 0xd1010001

private def comps5 : List Comp5 :=
  [ ⟨0, 1, 0xdddddddd, 0x22222222, 1⟩
  , ⟨0, 2, 0xf5f5f5f5, 0x0a0a0a0a, 3⟩
  , ⟨0, 3, 0xff55ff55, 0x00aa00aa, 7⟩
  , ⟨0, 4, 0xffff5555, 0x0000aaaa, 15⟩
  , ⟨1, 2, 0xf3f3f3f3, 0x0c0c0c0c, 2⟩
  , ⟨1, 3, 0xff33ff33, 0x00cc00cc, 6⟩
  , ⟨1, 4, 0xffff3333, 0x0000cccc, 14⟩
  , ⟨2, 3, 0xff0fff0f, 0x00f000f0, 4⟩
  , ⟨2, 4, 0xffff0f0f, 0x0000f0f0, 12⟩
  , ⟨3, 4, 0xffff00ff, 0x0000ff00, 8⟩ ]

private def lookupComp5 (c : Nat × Nat) : Comp5 :=
  match c with
  | (0, 1) => ⟨0, 1, 0xdddddddd, 0x22222222, 1⟩
  | (0, 2) => ⟨0, 2, 0xf5f5f5f5, 0x0a0a0a0a, 3⟩
  | (0, 3) => ⟨0, 3, 0xff55ff55, 0x00aa00aa, 7⟩
  | (0, 4) => ⟨0, 4, 0xffff5555, 0x0000aaaa, 15⟩
  | (1, 2) => ⟨1, 2, 0xf3f3f3f3, 0x0c0c0c0c, 2⟩
  | (1, 3) => ⟨1, 3, 0xff33ff33, 0x00cc00cc, 6⟩
  | (1, 4) => ⟨1, 4, 0xffff3333, 0x0000cccc, 14⟩
  | (2, 3) => ⟨2, 3, 0xff0fff0f, 0x00f000f0, 4⟩
  | (2, 4) => ⟨2, 4, 0xffff0f0f, 0x0000f0f0, 12⟩
  | _      => ⟨3, 4, 0xffff00ff, 0x0000ff00, 8⟩

private def stepSet5 (k : Comp5) (S : Nat) : Nat :=
  (S &&& k.keep) ||| ((S &&& k.move) <<< k.sh)

private def runSet5 (net : List (Nat × Nat)) (S : Nat) : Nat :=
  net.foldl (fun acc c => stepSet5 (lookupComp5 c) acc) S

private def sub5 (A B : Nat) : Bool :=
  (A &&& B) == A

private def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allLt k p

private theorem allLt_sound {n : Nat} {p : Nat → Bool} (h : allLt n p = true) :
    ∀ m < n, p m = true := by
  induction n with
  | zero => intro _ hm; omega
  | succ k ih =>
    intro m hm
    simp only [allLt, Bool.and_eq_true] at h
    by_cases hmk : m = k
    · subst hmk; exact h.1
    · exact ih h.2 m (by omega)

private def checkComp5Entry (k : Comp5) : Bool :=
  decide (k.keep < 2 ^ 32) && decide (k.move < 2 ^ 32) &&
  allLt 32 fun m =>
    (k.keep.testBit m == !k.move.testBit m) &&
    (applyComparatorBits m (k.i, k.j) == if k.move.testBit m then m + k.sh else m) &&
    (!k.move.testBit m || decide (m + k.sh < 32))

private theorem checkComps5_ok : comps5.all checkComp5Entry = true := by decide

private theorem sorted5_ok : allLt 32 (fun m => sorted5.testBit m == isSortedBits 5 m) = true := by
  decide

private theorem lookupComp5_spec :
    allLt 5 (fun i => allLt 5 fun j =>
      !decide (i < j) ||
      (let k := lookupComp5 (i, j)
       decide (k ∈ comps5) && decide (k.i = i) && decide (k.j = j))) = true := by
  decide

private theorem sub5_iff (A B : Nat) :
    sub5 A B = true ↔ ∀ m, A.testBit m = true → B.testBit m = true := by
  simp only [sub5, beq_iff_eq]
  constructor
  · intro heq m hm
    have h := congrArg (fun x => x.testBit m) heq
    rw [Nat.testBit_and, hm, Bool.true_and] at h
    exact h
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro m
    rw [Nat.testBit_and]
    cases ha : A.testBit m
    · rfl
    · simp [hall m ha]

private theorem not_sub5_exists {A B : Nat} (h : sub5 A B = false) :
    ∃ m, A.testBit m = true ∧ B.testBit m = false := by
  apply Classical.byContradiction
  intro hno
  have hsub : sub5 A B = true := by
    rw [sub5_iff]
    intro m hm
    cases hb : B.testBit m
    · exact absurd ⟨m, hm, hb⟩ hno
    · rfl
  rw [hsub] at h
  cases h

private theorem stepSet5_mono (k : Comp5) {U S : Nat} (h : sub5 U S = true) :
    sub5 (stepSet5 k U) (stepSet5 k S) = true := by
  rw [sub5_iff] at h ⊢
  intro m hm
  simp only [stepSet5, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true] at hm ⊢
  rcases hm with ⟨hu, hk⟩ | ⟨hsh, hu, hmv⟩
  · exact Or.inl ⟨h m hu, hk⟩
  · exact Or.inr ⟨hsh, h (m - k.sh) hu, hmv⟩

private theorem sub5_trans {A B C : Nat} (h1 : sub5 A B = true) (h2 : sub5 B C = true) :
    sub5 A C = true := by
  rw [sub5_iff] at h1 h2 ⊢
  exact fun m hm => h2 m (h1 m hm)

private theorem lt_32_of_testBit {a m : Nat} (ha : a < 2 ^ 32) (hm : a.testBit m = true) :
    m < 32 := by
  by_cases h : m < 32
  · exact h
  · have hpow : 2 ^ 32 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    have hf := testBit_false_of_lt_two_pow (Nat.lt_of_lt_of_le ha hpow)
    rw [hf] at hm
    cases hm

private theorem lookupComp5_props {c : Nat × Nat} (h1 : c.1 < c.2) (h2 : c.2 < 5) :
    lookupComp5 c ∈ comps5 ∧ (lookupComp5 c).i = c.1 ∧ (lookupComp5 c).j = c.2 := by
  rcases c with ⟨i, j⟩
  have h := allLt_sound (allLt_sound lookupComp5_spec i (by omega)) j h2
  simp only [h1, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem stepSet5_preimage {c : Nat × Nat} (h1 : c.1 < c.2) (h2 : c.2 < 5)
    {S y : Nat} (hy : (stepSet5 (lookupComp5 c) S).testBit y = true) :
    y < 32 ∧ ∃ x < 32, S.testBit x = true ∧ applyComparatorBits x c = y := by
  have ⟨hmem, hi, hj⟩ := lookupComp5_props h1 h2
  have hchk := (List.all_eq_true.mp checkComps5_ok) (lookupComp5 c) hmem
  simp only [checkComp5Entry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have ⟨⟨hkeep_lt, hmove_lt⟩, hall⟩ := hchk
  have hc_eq : ((lookupComp5 c).i, (lookupComp5 c).j) = c := Prod.ext hi hj
  simp only [stepSet5, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hy
  rcases hy with ⟨hsy, hky⟩ | ⟨hsh, hsx, hmx⟩
  · have hy_lt : y < 32 := lt_32_of_testBit hkeep_lt hky
    have hm := allLt_sound hall y hy_lt
    simp only [Bool.and_eq_true, beq_iff_eq, hc_eq] at hm
    have hmy : (lookupComp5 c).move.testBit y = false := by
      have := hm.1.1
      rw [hky] at this
      cases hb : (lookupComp5 c).move.testBit y
      · rfl
      · rw [hb] at this; cases this
    have happ := hm.1.2
    rw [hmy] at happ
    exact ⟨hy_lt, y, hy_lt, hsy, happ⟩
  · have hx_lt : y - (lookupComp5 c).sh < 32 := lt_32_of_testBit hmove_lt hmx
    have hm := allLt_sound hall (y - (lookupComp5 c).sh) hx_lt
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, hc_eq,
      hmx, Bool.not_true, Bool.false_or, ite_true] at hm
    have hsum : y - (lookupComp5 c).sh + (lookupComp5 c).sh = y := by omega
    exact ⟨by omega, y - (lookupComp5 c).sh, hx_lt, hsx, by rw [hm.1.2, hsum]⟩

private theorem runSet5_sound {net : List (Nat × Nat)}
    (hnet : ∀ c ∈ net, c.1 < c.2 ∧ c.2 < 5) :
    ∀ {S y : Nat}, (∀ x, S.testBit x = true → x < 32) →
      (runSet5 net S).testBit y = true →
      y < 32 ∧ ∃ x < 32, S.testBit x = true ∧ runBits net x = y := by
  induction net with
  | nil =>
    intro S y hS hy
    exact ⟨hS y hy, y, hS y hy, hy, rfl⟩
  | cons c cs ih =>
    intro S y _ hy
    have hc := hnet c (by simp)
    have hcs : ∀ d ∈ cs, d.1 < d.2 ∧ d.2 < 5 := fun d hd => hnet d (by simp [hd])
    simp only [runSet5, List.foldl_cons] at hy
    have hS' : ∀ z, (stepSet5 (lookupComp5 c) S).testBit z = true → z < 32 :=
      fun z hz => (stepSet5_preimage hc.1 hc.2 hz).1
    let ⟨hy_lt, z, _, hz, hrun⟩ := ih hcs hS' hy
    let ⟨_, x, hx_lt, hx, happ⟩ := stepSet5_preimage hc.1 hc.2 hz
    refine ⟨hy_lt, x, hx_lt, hx, ?_⟩
    simp only [runBits, List.foldl_cons, happ]
    exact hrun

private def checkFwd5 (xs ys : List Nat) : Bool :=
  xs.all fun S => comps5.all fun k =>
    let T := stepSet5 k S
    ys.any fun U => sub5 U T

private def checkUnsorted5 (xs : List Nat) : Bool :=
  xs.all fun U => !sub5 U sorted5

private theorem checkFwd5_step {xs ys : List Nat} (hf : checkFwd5 xs ys = true)
    {S : Nat} (hS : ∃ U ∈ xs, sub5 U S = true)
    {c : Nat × Nat} (h1 : c.1 < c.2) (h2 : c.2 < 5) :
    ∃ V ∈ ys, sub5 V (stepSet5 (lookupComp5 c) S) = true := by
  let ⟨U, hU, hUS⟩ := hS
  have hmem := (lookupComp5_props h1 h2).1
  have h1' := List.all_eq_true.mp hf U hU
  have h2' := List.all_eq_true.mp h1' (lookupComp5 c) hmem
  let ⟨V, hV, hVT⟩ := List.any_eq_true.mp h2'
  exact ⟨V, hV, sub5_trans hVT (stepSet5_mono (lookupComp5 c) hUS)⟩

private def layer5_0 : List Nat :=
  [0xd5d5d5d5, 0xf1f1f1f1, 0xdd0ddd0d]

private def layer5_1 : List Nat :=
  [0xd1d1d1d1, 0xd545d545, 0xdd05dd05, 0xf131f131, 0xd5d500d5, 0xd5d55555, 0xdd0d0d0d,
   0xdd0d5505, 0xf151f151, 0xf1f100f1, 0xf1f13131, 0xf1f15151, 0xdf01df01, 0xdddd000d,
   0xdddd0505, 0xf511f511, 0xf5f51111, 0xff0f1101, 0xffff0101]

private def layer5_2 : List Nat :=
  [0xd501d501, 0xf111f111, 0xf1f11111, 0xd1d15151, 0xd1d100d1, 0xdd0d0505, 0xd151d151,
   0xd5d50045, 0xd5dd0005, 0xdd5d0005, 0xf1313031, 0xf1f10031, 0xd5454545, 0xd5455505,
   0xdd050d05, 0xdd055505, 0xdddd0101, 0xdf0f0101, 0xf1315111, 0xf1515051, 0xf1f10051,
   0xf5f50101, 0xd5d50505, 0xd5d51111, 0xdd0d000d, 0xdd0d1101, 0xf1513111, 0xd5f50011,
   0xdddf0001, 0xdf010f01, 0xdf015501, 0xf5551101, 0xff051101, 0xd5554055, 0xdd450505,
   0xdd550405, 0xf1ff0001, 0xf3f30101, 0xf5113111, 0xf5115511, 0xff1f0001, 0xff330101,
   0xff550101, 0xf5311111, 0xff031101, 0xf301f301, 0xff011301, 0xff110501, 0xf3331101,
   0xff110301]

private def layer5_3 : List Nat :=
  [0xd5d50001, 0xdd010501, 0xf5011101, 0xd5550101, 0xd5550005, 0xd5015501, 0xdd550001,
   0xdd050405, 0xd101d101, 0xf7110101, 0xd1514051, 0xd1f10011, 0xdf110101, 0xf3330001,
   0xdf011101, 0xf1113011, 0xf1115011, 0xf1311011, 0xf1311101, 0xf5550001, 0xd1dd0001,
   0xd5450505, 0xdd1d0001, 0xdd0d0101, 0xd5550011, 0xf1511011, 0xf1710011, 0xd1d10051,
   0xdd0f0001, 0xdf010301, 0xdf050101, 0xd5054505, 0xd5451101, 0xdd051101, 0xdd0d0005,
   0xdd450101, 0xf1511101, 0xd1d11111, 0xd5450045, 0xdd450005, 0xdf030101, 0xf1f10101,
   0xf5310101, 0xd1515111, 0xff130001, 0xf1f30001, 0xf3011301, 0xff150001, 0xf1310031,
   0xf1f50001, 0xf3510101, 0xf5110501, 0xf1510051, 0xf3031101, 0xd5115111, 0xf3015101,
   0xf3111101, 0xf5310011, 0xd5511111, 0xf3110301]

private def layer5_4 : List Nat :=
  [0xdd050001, 0xd1510011, 0xf1310001, 0xdd010101, 0xf1510001, 0xf1011101, 0xd5011101,
   0xd5050101, 0xd1d10001, 0xf3110001, 0xd5110101, 0xd1510101, 0xf5110001, 0xd5550001,
   0xd5050005, 0xd5010501, 0xd1015101, 0xdd110001, 0xf5010101, 0xf1111011, 0xd5110011,
   0xf3030001, 0xd1115011, 0xf5050001, 0xdf030001, 0xf3010301]

private def layer5_5 : List Nat :=
  [0xd5010101, 0xf1110001, 0xd5110001, 0xd1510001, 0xd5050001, 0xd1110011,
   0xdd010001, 0xd1011101, 0xf1010101, 0xf3010001, 0xf5010001, 0xd1110101]

private def layer5_6 : List Nat :=
  [0xd1110001, 0xd5010001, 0xd1010101, 0xf1010001]

private theorem fwd5_01 : checkFwd5 layer5_0 layer5_1 = true := by decide
private theorem fwd5_12 : checkFwd5 layer5_1 layer5_2 = true := by decide
private theorem fwd5_23 : checkFwd5 layer5_2 layer5_3 = true := by decide
private theorem fwd5_34 : checkFwd5 layer5_3 layer5_4 = true := by decide
private theorem fwd5_45 : checkFwd5 layer5_4 layer5_5 = true := by decide
private theorem fwd5_56 : checkFwd5 layer5_5 layer5_6 = true := by decide

private theorem uns5_0 : checkUnsorted5 layer5_0 = true := by decide
private theorem uns5_1 : checkUnsorted5 layer5_1 = true := by decide
private theorem uns5_2 : checkUnsorted5 layer5_2 = true := by decide
private theorem uns5_3 : checkUnsorted5 layer5_3 = true := by decide
private theorem uns5_4 : checkUnsorted5 layer5_4 = true := by decide
private theorem uns5_5 : checkUnsorted5 layer5_5 = true := by decide
private theorem uns5_6 : checkUnsorted5 layer5_6 = true := by decide

private theorem layer5_not_sorted {xs : List Nat} (hu : checkUnsorted5 xs = true)
    {S : Nat} (hS : ∃ U ∈ xs, sub5 U S = true) : ∃ y, S.testBit y = true ∧ sorted5.testBit y = false := by
  let ⟨U, hU, hUS⟩ := hS
  have h1 := List.all_eq_true.mp hu U hU
  simp only [Bool.not_eq_true'] at h1
  let ⟨y, hyU, hyS⟩ := not_sub5_exists h1
  exact ⟨y, (sub5_iff U S).mp hUS y hyU, hyS⟩

private theorem chain5_0 {rest : List (Nat × Nat)} (hlen : rest.length = 0)
    {S : Nat} (hS : ∃ U ∈ layer5_6, sub5 U S = true) :
    ∃ y, (runSet5 rest S).testBit y = true ∧ sorted5.testBit y = false := by
  cases rest with
  | nil => exact layer5_not_sorted uns5_6 hS
  | cons _ _ => simp at hlen

private theorem chain5_step {xs ys : List Nat} {k : Nat}
    (hu : checkUnsorted5 xs = true) (hf : checkFwd5 xs ys = true)
    (ih : ∀ {r : List (Nat × Nat)}, (∀ c ∈ r, c.1 < c.2 ∧ c.2 < 5) → r.length ≤ k →
      ∀ {T : Nat}, (∃ V ∈ ys, sub5 V T = true) →
      ∃ y, (runSet5 r T).testBit y = true ∧ sorted5.testBit y = false)
    {rest : List (Nat × Nat)} (hnet : ∀ c ∈ rest, c.1 < c.2 ∧ c.2 < 5)
    (hlen : rest.length ≤ k + 1)
    {S : Nat} (hS : ∃ U ∈ xs, sub5 U S = true) :
    ∃ y, (runSet5 rest S).testBit y = true ∧ sorted5.testBit y = false := by
  cases rest with
  | nil => exact layer5_not_sorted hu hS
  | cons c cs =>
    have hc := hnet c (by simp)
    have hcs : ∀ d ∈ cs, d.1 < d.2 ∧ d.2 < 5 := fun d hd => hnet d (by simp [hd])
    simp only [List.length_cons] at hlen
    exact ih hcs (by omega) (checkFwd5_step hf hS hc.1 hc.2)

/-- Exact lower bound `S(5) ≥ 9` (ruling out all sorting networks of size `≤ 8` on 5 wires). -/
theorem size_lower_5_exact : SizeLowerBound 5 9 := by
  intro net hn hs
  by_cases hge : 9 ≤ net.length
  · exact hge
  · exfalso
    let ⟨c₂, rest, hc₂, hn', hs', hle', hstd', _⟩ :=
      canonical_first_two_comparators (by omega) hn hs
    have hrest_len : rest.length ≤ 6 := by simp only [List.length_cons] at hle'; omega
    have hfull_std : ∀ c ∈ (0, 1) :: c₂ :: rest, c.1 < c.2 ∧ c.2 < 5 := fun c hc =>
      ⟨hstd' c hc, (hn' c hc).2.1⟩
    have hrest_std : ∀ c ∈ rest, c.1 < c.2 ∧ c.2 < 5 := fun c hc =>
      hfull_std c (by simp [hc])
    let S0 := stepSet5 (lookupComp5 c₂) (stepSet5 (lookupComp5 (0, 1)) all5)
    have hS0 : ∃ U ∈ layer5_0, sub5 U S0 = true := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc₂
      rcases hc₂ with rfl | rfl | rfl
      · exact ⟨0xd5d5d5d5, by decide, by decide⟩
      · exact ⟨0xf1f1f1f1, by decide, by decide⟩
      · exact ⟨0xdd0ddd0d, by decide, by decide⟩
    have h6 : ∀ {r : List (Nat × Nat)}, (∀ c ∈ r, c.1 < c.2 ∧ c.2 < 5) → r.length ≤ 0 →
        ∀ {T : Nat}, (∃ V ∈ layer5_6, sub5 V T = true) →
        ∃ y, (runSet5 r T).testBit y = true ∧ sorted5.testBit y = false :=
      fun {_} _ hl {_} hT => chain5_0 (by omega) hT
    have ⟨y, hy_in, hy_uns⟩ :=
      chain5_step uns5_0 fwd5_01
        (chain5_step uns5_1 fwd5_12
          (chain5_step uns5_2 fwd5_23
            (chain5_step uns5_3 fwd5_34
              (chain5_step uns5_4 fwd5_45
                (chain5_step uns5_5 fwd5_56 h6)))))
        hrest_std hrest_len hS0
    have hy_full : (runSet5 ((0, 1) :: c₂ :: rest) all5).testBit y = true := hy_in
    have hall5 : ∀ x, all5.testBit x = true → x < 32 :=
      fun _ hx => lt_32_of_testBit (by decide) hx
    let ⟨hy_lt, x, hx_lt, _, hrun⟩ := runSet5_sound hfull_std hall5 hy_full
    have hsorted := (sorts_iff_runBits hn').mp hs' x (by omega)
    rw [hrun] at hsorted
    have hcmp := allLt_sound sorted5_ok y hy_lt
    simp only [beq_iff_eq] at hcmp
    rw [hsorted] at hcmp
    rw [hcmp] at hy_uns
    cases hy_uns

/-! ### 6. Exact `D(5) = 5`, `D(6) = 5`, `S(6) = 12`, and unconditional lifting -/

/-- Exact depth lower bound `D(5) ≥ 5` (from `S(5) ≥ 9` and `(5 / 2) * 4 = 8 < 9`). -/
theorem depth_lower_5_exact : DepthLowerBound 5 5 :=
  depth_lower_of_size_lower size_lower_5_exact (d := 4) (by omega)

/-- Exact depth lower bound `D(6) ≥ 5` (by monotonicity from `D(5) ≥ 5`). -/
theorem depth_lower_6_exact : DepthLowerBound 6 5 :=
  depth_lower_mono (by omega) depth_lower_5_exact

/-- Exact size lower bound `S(6) ≥ 12` (from `S(5) ≥ 9` + `⌈log₂ 6⌉ = 3`). -/
theorem size_lower_6_exact_12 : SizeLowerBound 6 12 :=
  size_lower_step size_lower_5_exact (k := 2) (by decide)

theorem exact_bounds_5_6 :
    (SizeLowerBound 5 9 ∧ SizeUpperBound 5 9) ∧
    (DepthLowerBound 5 5 ∧ DepthUpperBound 5 5) ∧
    (SizeLowerBound 6 12 ∧ SizeUpperBound 6 12) ∧
    (DepthLowerBound 6 5 ∧ DepthUpperBound 6 5) :=
  ⟨⟨size_lower_5_exact, size_upper_5⟩,
   ⟨depth_lower_5_exact, depth_upper_5⟩,
   ⟨size_lower_6_exact_12, size_upper_6⟩,
   ⟨depth_lower_6_exact, depth_upper_6⟩⟩

theorem size_lower_7_15 : SizeLowerBound 7 15 :=
  size_lower_step size_lower_6_exact_12 (k := 2) (by decide)

theorem size_lower_8_18 : SizeLowerBound 8 18 :=
  size_lower_step size_lower_7_15 (k := 2) (by decide)

theorem size_lower_9_22 : SizeLowerBound 9 22 :=
  size_lower_step size_lower_8_18 (k := 3) (by decide)

theorem size_lower_10_26 : SizeLowerBound 10 26 :=
  size_lower_step size_lower_9_22 (k := 3) (by decide)

theorem size_lower_11_30 : SizeLowerBound 11 30 :=
  size_lower_step size_lower_10_26 (k := 3) (by decide)

theorem size_lower_12_34 : SizeLowerBound 12 34 :=
  size_lower_step size_lower_11_30 (k := 3) (by decide)

theorem size_lower_13_38 : SizeLowerBound 13 38 :=
  size_lower_step size_lower_12_34 (k := 3) (by decide)

theorem size_lower_14_42 : SizeLowerBound 14 42 :=
  size_lower_step size_lower_13_38 (k := 3) (by decide)

theorem size_lower_15_46 : SizeLowerBound 15 46 :=
  size_lower_step size_lower_14_42 (k := 3) (by decide)

theorem size_lower_16_50 : SizeLowerBound 16 50 :=
  size_lower_step size_lower_15_46 (k := 3) (by decide)

theorem size_lower_ge_8_uncond {m : Nat} (hm : 8 ≤ m) :
    SizeLowerBound m (18 + 4 * (m - 8)) :=
  size_lower_lift_const size_lower_8_18 (k := 3) (by decide) hm

theorem size_lower_ge_16_uncond {m : Nat} (hm : 16 ≤ m) :
    SizeLowerBound m (50 + 5 * (m - 16)) :=
  size_lower_lift_const size_lower_16_50 (k := 4) (by decide) hm

theorem depth_lower_7_5 : DepthLowerBound 7 5 :=
  depth_lower_mono (by omega) depth_lower_6_exact

theorem depth_lower_8_5 : DepthLowerBound 8 5 :=
  depth_lower_mono (by omega) depth_lower_7_5

theorem depth_lower_9_6 : DepthLowerBound 9 6 :=
  depth_lower_of_size_lower size_lower_9_22 (d := 5) (by omega)

theorem depth_lower_10_6 : DepthLowerBound 10 6 :=
  depth_lower_mono (by omega) depth_lower_9_6

theorem depth_lower_11_6 : DepthLowerBound 11 6 :=
  depth_lower_mono (by omega) depth_lower_10_6

theorem depth_lower_12_6 : DepthLowerBound 12 6 :=
  depth_lower_mono (by omega) depth_lower_11_6

theorem depth_lower_13_7 : DepthLowerBound 13 7 :=
  depth_lower_of_size_lower size_lower_13_38 (d := 6) (by omega)

theorem depth_lower_14_7 : DepthLowerBound 14 7 :=
  depth_lower_mono (by omega) depth_lower_13_7

theorem depth_lower_15_7 : DepthLowerBound 15 7 :=
  depth_lower_mono (by omega) depth_lower_14_7

theorem depth_lower_16_7 : DepthLowerBound 16 7 :=
  depth_lower_mono (by omega) depth_lower_15_7

/-! ### 7. Simultaneous 2-value (`+∞` and `-∞`) trace-deletion (`pruneMinMax`) -/

private theorem dprunePerm_left_inv_aux (g : List (Nat × Nat)) (w k : Nat) :
    dprunePermInv g w (dprunePerm g w k) = k := by
  induction g generalizing w k with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dprunePerm, dprunePermInv]
    split
    · rw [swapNat_involutive, ih]
    · exact ih w k

private theorem dprunePerm_right_inv_aux (g : List (Nat × Nat)) (w k : Nat) :
    dprunePerm g w (dprunePermInv g w k) = k := by
  induction g generalizing w k with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dprunePerm, dprunePermInv]
    split
    · rw [ih, swapNat_involutive]
    · exact ih w k

private theorem dprunePerm_traceEnd_aux (g : List (Nat × Nat)) (w : Nat) :
    dprunePerm g w (dtraceEnd g w) = w := by
  induction g generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dtraceEnd, dprunePerm]
    split
    · next h =>
      rw [ih]
      simp [swapNat, h]
    · exact ih w

private theorem dtraceEnd_lt_aux {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    {w : Nat} (hw : w < n) : dtraceEnd g w < n := by
  induction g generalizing w with
  | nil => exact hw
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨_, hb, _⟩, hcs⟩ := isNetwork_cons.mp hg
    simp only [dtraceEnd]
    split
    · exact ih hcs hb
    · exact ih hcs hw

private theorem dprunePerm_lt_aux {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    (w : Nat) {k : Nat} (hk : k < n) : dprunePerm g w k < n := by
  induction g generalizing w k with
  | nil => exact hk
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨ha, hb, _⟩, hcs⟩ := isNetwork_cons.mp hg
    simp only [dprunePerm]
    split
    · exact swapNat_lt ha hb (ih hcs b hk)
    · exact ih hcs w hk

private theorem dprunePermInv_lt_aux {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    (w : Nat) {k : Nat} (hk : k < n) : dprunePermInv g w k < n := by
  induction g generalizing w k with
  | nil => exact hk
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨ha, hb, _⟩, hcs⟩ := isNetwork_cons.mp hg
    simp only [dprunePermInv]
    split
    · exact ih hcs b (swapNat_lt ha hb hk)
    · exact ih hcs w hk

private theorem dpruneMax_isNetwork_aux {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    (w : Nat) : IsNetwork n (dpruneMax g w) := by
  induction g generalizing w with
  | nil => exact isNetwork_nil n
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨ha, hb, hne⟩, hcs⟩ := isNetwork_cons.mp hg
    simp only [dpruneMax]
    split
    · exact isNetwork_mapNet_swap ha hb (ih hcs b)
    · split
      · exact ih hcs b
      · exact isNetwork_cons.mpr ⟨⟨ha, hb, hne⟩, ih hcs w⟩

private theorem dpruneMax_avoids_aux {g : List (Nat × Nat)} (hne : ∀ c ∈ g, c.1 ≠ c.2) (w : Nat) :
    ∀ c ∈ dpruneMax g w, c.1 ≠ w ∧ c.2 ≠ w := by
  induction g generalizing w with
  | nil => intro _ hc; simp [dpruneMax] at hc
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have hab : a ≠ b := hne (a, b) (by simp)
    have hcs : ∀ d ∈ cs, d.1 ≠ d.2 := fun d hd => hne d (by simp [hd])
    simp only [dpruneMax]
    split
    · next hwa =>
      subst hwa
      intro d hd
      simp only [mapNet, List.mem_map] at hd
      let ⟨e, he, hed⟩ := hd
      subst hed
      have ⟨h1, h2⟩ := ih hcs b e he
      refine ⟨?_, ?_⟩
      · simp only [swapNat, h1, ite_false]
        split
        · exact hab.symm
        · assumption
      · simp only [swapNat, h2, ite_false]
        split
        · exact hab.symm
        · assumption
    · split
      · next hwb =>
        subst hwb
        exact ih hcs w
      · next hwa hwb =>
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ⟨Ne.symm hwa, Ne.symm hwb⟩
        · exact ih hcs w d hd

/-- The wire in `pruneMax net w₁` corresponding to input wire `w₂ ≠ w₁` of `net`. -/
def pruneMaxWire (net : List (Nat × Nat)) (w₁ w₂ : Nat) : Nat :=
  let g := orientNet net
  shiftDown (dtraceEnd g w₁) (dprunePermInv g w₁ w₂)

theorem pruneMaxWire_lt {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    pruneMaxWire net w₁ w₂ < n - 1 := by
  have hg := orientNet_isNetwork hn
  have hpe : dprunePermInv (orientNet net) w₁ w₂ ≠ dtraceEnd (orientNet net) w₁ := by
    intro heq
    have := congrArg (dprunePerm (orientNet net) w₁) heq
    rw [dprunePerm_right_inv_aux, dprunePerm_traceEnd_aux] at this
    exact hne this.symm
  exact shiftDown_lt (dtraceEnd_lt_aux hg hw₁) (dprunePermInv_lt_aux hg w₁ hw₂) hpe

/-- Simultaneously prune wire `w₁` (fixed to `+∞`) and wire `w₂` (fixed to `-∞`)
from an `n`-wire network by composing `pruneMin` after `pruneMax`. -/
def pruneMinMax (n : Nat) (net : List (Nat × Nat)) (w₁ w₂ : Nat) : List (Nat × Nat) :=
  pruneMin (n - 1) (pruneMax net w₁) (pruneMaxWire net w₁ w₂)

/-- Total number of comparators deleted by `pruneMinMax n net w₁ w₂`. -/
def pruneMinMaxRemoved (net : List (Nat × Nat)) (w₁ w₂ : Nat) : Nat :=
  traceMaxLen net w₁ + traceMinLen (pruneMax net w₁) (pruneMaxWire net w₁ w₂)

/-- Directed `-∞` trace length starting at wire `w`. -/
def dtraceMinLen : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: cs, w =>
    if w = b then dtraceMinLen cs a + 1
    else if w = a then dtraceMinLen cs a + 1
    else dtraceMinLen cs w

/-- Number of comparators in directed network `g` touched simultaneously by the
`+∞` trace from `w₁` and the `-∞` trace from `w₂`. -/
def dtraceSharedLen : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (a, b) :: cs, w₁, w₂ =>
    let w₁' := if w₁ = a then b else w₁
    let w₂' := if w₂ = b then a else w₂
    let hit := if (w₁ = a ∧ w₂ = b) ∨ (w₁ = b ∧ w₂ = a) then 1 else 0
    dtraceSharedLen cs w₁' w₂' + hit

/-- Number of comparators in `net` shared by the `+∞` trace from `w₁` and the
`-∞` trace from `w₂`. -/
def traceSharedLen (net : List (Nat × Nat)) (w₁ w₂ : Nat) : Nat :=
  dtraceSharedLen (orientNet net) w₁ w₂

private theorem dtraceMinLen_orient (net : List (Nat × Nat)) (w : Nat) :
    dtraceMinLen (orientNet net) w = traceMinLen net w := by
  induction net generalizing w with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, dtraceMinLen, traceMinLen]
    split
    · exact congrArg (· + 1) (ih (min c.1 c.2))
    · split
      · exact congrArg (· + 1) (ih (min c.1 c.2))
      · exact ih w

private theorem dtraceMinLen_eq_of_std {g : List (Nat × Nat)} (hstd : ∀ c ∈ g, c.1 ≤ c.2)
    (w : Nat) : dtraceMinLen g w = traceMinLen g w := by
  induction g generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have hab : a ≤ b := hstd (a, b) (by simp)
    have hcs : ∀ d ∈ cs, d.1 ≤ d.2 := fun d hd => hstd d (by simp [hd])
    simp only [dtraceMinLen, traceMinLen, Nat.min_eq_left hab, Nat.max_eq_right hab]
    split
    · exact congrArg (· + 1) (ih hcs a)
    · split
      · exact congrArg (· + 1) (ih hcs a)
      · exact ih hcs w

private theorem dtraceMinLen_mapNet {P : Nat → Prop} {f : Nat → Nat}
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    {g : List (Nat × Nat)} (hg : ∀ c ∈ g, P c.1 ∧ P c.2) :
    ∀ w, P w → dtraceMinLen (mapNet f g) (f w) = dtraceMinLen g w := by
  induction g with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨ha, hb⟩ := hg (a, b) (by simp)
    have hcs : ∀ d ∈ cs, P d.1 ∧ P d.2 := fun d hd => hg d (by simp [hd])
    intro w hw
    simp only [mapNet_cons, dtraceMinLen]
    have hwb : f w = f b ↔ w = b := ⟨hinj w b hw hb, fun h => h ▸ rfl⟩
    have hwa : f w = f a ↔ w = a := ⟨hinj w a hw ha, fun h => h ▸ rfl⟩
    by_cases h1 : w = b
    · simp only [h1, ite_true]; exact congrArg (· + 1) (ih hcs a ha)
    · have h1' : f w ≠ f b := fun h => h1 (hwb.mp h)
      by_cases h2 : w = a
      · simp only [h1', h1, ite_false]
        simp only [h2, ite_true]
        exact congrArg (· + 1) (ih hcs a ha)
      · have h2' : f w ≠ f a := fun h => h2 (hwa.mp h)
        simp only [h1, h1', h2, h2', ite_false]; exact ih hcs w hw

private theorem dtraceMinLen_standardize (g : List (Nat × Nat)) (w : Nat) :
    dtraceMinLen (standardize g) w = dtraceMinLen g w := by
  match g with
  | [] => simp [standardize]
  | (a, b) :: rest =>
    rw [standardize]
    split
    · simp only [dtraceMinLen]
      split
      · exact congrArg (· + 1) (dtraceMinLen_standardize rest a)
      · split
        · exact congrArg (· + 1) (dtraceMinLen_standardize rest a)
        · exact dtraceMinLen_standardize rest w
    · simp only [dtraceMinLen]
      have hswap : ∀ u, dtraceMinLen (mapNet (swapNat a b) rest) u =
          dtraceMinLen rest (swapNat a b u) := by
        intro u
        have h := dtraceMinLen_mapNet (P := fun _ => True) (f := swapNat a b) (g := rest)
          (fun x y _ _ heq => by
            have := congrArg (swapNat a b) heq
            rwa [swapNat_involutive, swapNat_involutive] at this)
          (fun _ _ => ⟨trivial, trivial⟩) (swapNat a b u) trivial
        rwa [swapNat_involutive] at h
      have hsb : swapNat a b b = a := by simp [swapNat]
      by_cases hwa : w = a
      · subst hwa
        by_cases hab : w = b
        · subst hab; omega
        · simp only [ite_true, hab, ite_false,
            dtraceMinLen_standardize (mapNet (swapNat w b) rest), hswap, hsb]
      · by_cases hwb : w = b
        · subst hwb
          simp only [hwa, ite_false, ite_true,
            dtraceMinLen_standardize (mapNet (swapNat a w) rest), hswap, hsb]
        · have hsw : swapNat a b w = w := by simp [swapNat, hwa, hwb]
          simp only [hwa, hwb, ite_false,
            dtraceMinLen_standardize (mapNet (swapNat a b) rest), hswap, hsw]
termination_by g.length

private theorem dtraceMinLen_dpruneMax {g : List (Nat × Nat)} (hne : ∀ c ∈ g, c.1 ≠ c.2) :
    ∀ {w₁ w₂ : Nat}, w₁ ≠ w₂ →
      dtraceMinLen (dpruneMax g w₁) w₂ + dtraceSharedLen g w₁ w₂ = dtraceMinLen g w₂ := by
  induction g with
  | nil => intro _ _ _; rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have hab : a ≠ b := hne (a, b) (by simp)
    have hcs : ∀ d ∈ cs, d.1 ≠ d.2 := fun d hd => hne d (by simp [hd])
    intro w₁ w₂ h12
    have hswap : ∀ u, dtraceMinLen (mapNet (swapNat a b) (dpruneMax cs b)) u =
        dtraceMinLen (dpruneMax cs b) (swapNat a b u) := by
      intro u
      have h := dtraceMinLen_mapNet (P := fun _ => True) (f := swapNat a b) (g := dpruneMax cs b)
        (fun x y _ _ heq => by
          have := congrArg (swapNat a b) heq
          rwa [swapNat_involutive, swapNat_involutive] at this)
        (fun _ _ => ⟨trivial, trivial⟩) (swapNat a b u) trivial
      rwa [swapNat_involutive] at h
    by_cases h1a : w₁ = a
    · subst h1a
      simp only [dpruneMax, dtraceSharedLen, ite_true, dtraceMinLen]
      by_cases h2b : w₂ = b
      · subst h2b
        have hsb : swapNat w₁ w₂ w₂ = w₁ := by simp [swapNat, hab.symm]
        simp only [ite_true, true_and, true_or, hswap, hsb]
        have := ih hcs (w₁ := w₂) (w₂ := w₁) hab.symm
        omega
      · have hsw : swapNat w₁ b w₂ = w₂ := by simp [swapNat, h12.symm, h2b]
        simp only [h2b, h12.symm, ite_false, and_false, or_self, hswap, hsw]
        have := ih hcs (w₁ := b) (w₂ := w₂) (Ne.symm h2b)
        omega
    · by_cases h1b : w₁ = b
      · subst h1b
        simp only [dpruneMax, dtraceSharedLen, h1a, ite_false, ite_true, dtraceMinLen]
        by_cases h2a : w₂ = a
        · subst h2a
          simp only [hab, ite_false, ite_true, true_and, or_true]
          have := ih hcs (w₁ := w₁) (w₂ := w₂) h12
          omega
        · simp only [h12.symm, h2a, ite_false, and_false, or_self]
          have := ih hcs (w₁ := w₁) (w₂ := w₂) h12
          omega
      · simp only [dpruneMax, dtraceSharedLen, h1a, h1b, ite_false, false_and, or_self,
          dtraceMinLen]
        by_cases h2b : w₂ = b
        · simp only [h2b, ite_true]
          have := ih hcs (w₁ := w₁) (w₂ := a) h1a
          omega
        · by_cases h2a : w₂ = a
          · subst h2a
            simp only [hab, ite_false, ite_true]
            have := ih hcs (w₁ := w₁) (w₂ := w₂) h1a
            omega
          · simp only [h2b, h2a, ite_false]
            have := ih hcs (w₁ := w₁) (w₂ := w₂) h12
            omega

/-- Exact `-∞` trace length inside `pruneMax net w₁`, accounting for shared comparators. -/
theorem traceMinLen_pruneMax {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    traceMinLen (pruneMax net w₁) (pruneMaxWire net w₁ w₂) + traceSharedLen net w₁ w₂ =
      traceMinLen net w₂ := by
  let g := orientNet net
  let e := dtraceEnd g w₁
  let f : Nat → Nat := fun y => shiftDown e (dprunePermInv g w₁ y)
  have hg : IsNetwork n g := orientNet_isNetwork hn
  have hpm := dpruneMax_isNetwork_aux hg w₁
  have hav := dpruneMax_avoids_aux (fun c hc => (hg c hc).2.2) w₁
  have hinj : ∀ x y, (x < n ∧ x ≠ w₁) → (y < n ∧ y ≠ w₁) → f x = f y → x = y := by
    intro x y ⟨_, hxw⟩ ⟨_, hyw⟩ heq
    have hxn : dprunePermInv g w₁ x ≠ e := by
      intro h; have := congrArg (dprunePerm g w₁) h
      rw [dprunePerm_right_inv_aux, dprunePerm_traceEnd_aux] at this; exact hxw this
    have hyn : dprunePermInv g w₁ y ≠ e := by
      intro h; have := congrArg (dprunePerm g w₁) h
      rw [dprunePerm_right_inv_aux, dprunePerm_traceEnd_aux] at this; exact hyw this
    have hi := shiftDown_inj hxn hyn heq
    have := congrArg (dprunePerm g w₁) hi
    rwa [dprunePerm_right_inv_aux, dprunePerm_right_inv_aux] at this
  have hP : ∀ c ∈ dpruneMax g w₁, (c.1 < n ∧ c.1 ≠ w₁) ∧ (c.2 < n ∧ c.2 ≠ w₁) := fun c hc =>
    ⟨⟨(hpm c hc).1, (hav c hc).1⟩, ⟨(hpm c hc).2.1, (hav c hc).2⟩⟩
  change traceMinLen (standardize (mapNet f (dpruneMax g w₁))) (f w₂) + dtraceSharedLen g w₁ w₂ =
    traceMinLen net w₂
  rw [← dtraceMinLen_eq_of_std (standardize_std _), dtraceMinLen_standardize,
    dtraceMinLen_mapNet hinj hP w₂ ⟨hw₂, hne.symm⟩,
    dtraceMinLen_dpruneMax (fun c hc => (hg c hc).2.2) hne, dtraceMinLen_orient]

theorem pruneMinMax_isNetwork {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    IsNetwork (n - 2) (pruneMinMax n net w₁ w₂) := by
  have heq : n - 1 - 1 = n - 2 := by omega
  rw [← heq]
  exact pruneMin_isNetwork (pruneMax_isNetwork hn hw₁) (pruneMaxWire_lt hn hw₁ hw₂ hne)

theorem pruneMinMax_sorts {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    Sorts (n - 2) (pruneMinMax n net w₁ w₂) := by
  have heq : n - 1 - 1 = n - 2 := by omega
  rw [← heq]
  exact pruneMin_sorts (pruneMax_isNetwork hn hw₁) (pruneMax_sorts hn hs hw₁)
    (pruneMaxWire_lt hn hw₁ hw₂ hne)

theorem pruneMinMax_length {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    (pruneMinMax n net w₁ w₂).length + pruneMinMaxRemoved net w₁ w₂ = net.length := by
  have h1 := pruneMax_length net w₁
  have h2 := pruneMin_length (pruneMax_isNetwork hn hw₁) (pruneMaxWire_lt hn hw₁ hw₂ hne)
  simp only [pruneMinMax, pruneMinMaxRemoved]
  omega

/-- Exact inclusion-exclusion length identity for `pruneMinMax`. -/
theorem pruneMinMax_length_exact {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    (pruneMinMax n net w₁ w₂).length + traceMaxLen net w₁ + traceMinLen net w₂ =
      net.length + traceSharedLen net w₁ w₂ := by
  have h1 := pruneMinMax_length hn hw₁ hw₂ hne
  have h2 := traceMinLen_pruneMax hn hw₂ hne
  simp only [pruneMinMaxRemoved] at h1
  omega

theorem pruneMinMax_depth_le {n w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    depth (n - 2) (pruneMinMax n net w₁ w₂) ≤ depth n net := by
  have heq : n - 1 - 1 = n - 2 := by omega
  rw [← heq]
  exact Nat.le_trans
    (pruneMin_depth_le (pruneMax_isNetwork hn hw₁) (pruneMaxWire_lt hn hw₁ hw₂ hne))
    (pruneMax_depth_le hn hw₁)

/-- Symmetric Kraft corollary for `-∞` traces: some wire has `n ≤ 2 ^ traceMinLen net w`. -/
theorem exists_traceMinLen_pow_ge {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hpos : 1 ≤ n) :
    ∃ w < n, n ≤ 2 ^ traceMinLen net w := by
  let ⟨u, hu, hpow⟩ := exists_traceMaxLen_pow_ge (reflectNet_isNetwork hn)
    (reflectNet_sorts hn hs) hpos
  refine ⟨n - 1 - u, by omega, ?_⟩
  have hrew : n - 1 - (n - 1 - u) = u := by omega
  have htr := traceMaxLen_reflect hn (w := n - 1 - u) (by omega)
  rw [hrew] at htr
  rwa [htr] at hpow

/-- 2-value trace-deletion step: `S(n) ≥ S(n - 2) + (k₁ + 1) + (k₂ + 1)` whenever
`n ≥ 2`, `2 ^ k₁ < n`, and `2 ^ k₂ < n - 1`, proved via `pruneMinMax`. -/
theorem size_lower_step2 {n L k₁ k₂ : Nat} (hn2 : 2 ≤ n) (h : SizeLowerBound (n - 2) L)
    (hk₁ : 2 ^ k₁ < n) (hk₂ : 2 ^ k₂ < n - 1) :
    SizeLowerBound n (L + k₁ + k₂ + 2) := by
  intro net hn hs
  let ⟨w₁, hw₁, hp₁⟩ := exists_traceMaxLen_pow_ge hn hs (by omega)
  have ht₁ : k₁ < traceMaxLen net w₁ := by
    by_cases hle : traceMaxLen net w₁ ≤ k₁
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hle; omega
    · omega
  let net₁ := pruneMax net w₁
  have hn₁ := pruneMax_isNetwork hn hw₁
  have hs₁ := pruneMax_sorts hn hs hw₁
  let ⟨u, hu, hp₂⟩ := exists_traceMinLen_pow_ge hn₁ hs₁ (by omega)
  change n - 1 ≤ 2 ^ traceMinLen net₁ u at hp₂
  have ht₂ : k₂ < traceMinLen net₁ u := by
    by_cases hle : traceMinLen net₁ u ≤ k₂
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hle; omega
    · omega
  let g := orientNet net
  have hg := orientNet_isNetwork hn
  have he : dtraceEnd g w₁ = n - 1 := by
    rw [dtraceEnd_orient]; exact traceMaxEnd_eq_last hn hs hw₁
  let w₂ := dprunePerm g w₁ u
  have hw₂ : w₂ < n := dprunePerm_lt_aux hg w₁ (by omega)
  have hne : w₁ ≠ w₂ := by
    intro heq
    have := congrArg (dprunePermInv g w₁) heq
    rw [dprunePerm_left_inv_aux] at this
    have hinv : dprunePermInv g w₁ w₁ = n - 1 := by
      rw [← he]
      exact (congrArg (dprunePermInv g w₁) (dprunePerm_traceEnd_aux g w₁).symm).trans
        (dprunePerm_left_inv_aux g w₁ _)
    omega
  have hwire : pruneMaxWire net w₁ w₂ = u := by
    simp only [pruneMaxWire, w₂, g, dprunePerm_left_inv_aux, he, shiftDown, hu, ite_true]
  have hp := h (pruneMinMax n net w₁ w₂)
    (pruneMinMax_isNetwork hn hw₁ hw₂ hne)
    (pruneMinMax_sorts hn hs hw₁ hw₂ hne)
  have hlen := pruneMinMax_length hn hw₁ hw₂ hne
  simp only [pruneMinMaxRemoved, hwire] at hlen
  change (pruneMinMax n net w₁ w₂).length + (traceMaxLen net w₁ + traceMinLen net₁ u) =
    net.length at hlen
  omega

/-- Successor form of the 2-value trace-deletion step. -/
theorem size_lower_step2_succ {n L k₁ k₂ : Nat} (h : SizeLowerBound n L)
    (hk₁ : 2 ^ k₁ < n + 1) (hk₂ : 2 ^ k₂ < n + 2) :
    SizeLowerBound (n + 2) (L + k₁ + k₂ + 2) := by
  have h' := size_lower_step2 (n := n + 2) (by omega) (by simpa using h) hk₂ (by simpa using hk₁)
  intro net hn hs
  have := h' net hn hs
  omega

/-- Uniform 2-value step: `S(n) ≥ S(n - 2) + 2 * (k + 1)` whenever `2 ^ k < n - 1`. -/
theorem size_lower_step2_uniform {n L k : Nat} (hn2 : 2 ≤ n) (h : SizeLowerBound (n - 2) L)
    (hk : 2 ^ k < n - 1) :
    SizeLowerBound n (L + 2 * (k + 1)) := by
  have h' := size_lower_step2 hn2 h (k₁ := k) (k₂ := k) (by omega) hk
  intro net hn hs
  have := h' net hn hs
  omega

/-- Explicit shared-comparator 2-value lower bound on an individual sorting network. -/
theorem size_ge_of_pruneMinMax_shared {n L w₁ w₂ : Nat} {net : List (Nat × Nat)}
    (h : SizeLowerBound (n - 2) L) (hn : IsNetwork n net) (hs : Sorts n net)
    (hw₁ : w₁ < n) (hw₂ : w₂ < n) (hne : w₁ ≠ w₂) :
    L + traceMaxLen net w₁ + traceMinLen net w₂ ≤ net.length + traceSharedLen net w₁ w₂ := by
  have hp := h (pruneMinMax n net w₁ w₂)
    (pruneMinMax_isNetwork hn hw₁ hw₂ hne)
    (pruneMinMax_sorts hn hs hw₁ hw₂ hne)
  have hlen := pruneMinMax_length_exact hn hw₁ hw₂ hne
  omega

/-! ### 8. Conditional depth and size lifting table (`leaps-in-bounds`) -/

theorem depth_lower_of_9_ge_7 (h : DepthLowerBound 9 7) {n : Nat} (hn : 9 ≤ n) :
    DepthLowerBound n 7 :=
  depth_lower_mono hn h

theorem depth_lower_of_11_ge_8 (h : DepthLowerBound 11 8) {n : Nat} (hn : 11 ≤ n) :
    DepthLowerBound n 8 :=
  depth_lower_mono hn h

theorem depth_lower_of_13_ge_9 (h : DepthLowerBound 13 9) {n : Nat} (hn : 13 ≤ n) :
    DepthLowerBound n 9 :=
  depth_lower_mono hn h

theorem depth_lower_of_17_ge_10 (h : DepthLowerBound 17 10) {n : Nat} (hn : 17 ≤ n) :
    DepthLowerBound n 10 :=
  depth_lower_mono hn h

theorem depth_lower_7_of_size_16 (h : SizeLowerBound 7 16) : DepthLowerBound 7 6 :=
  depth_lower_of_size_lower h (d := 5) (by omega)

theorem depth_lower_9_of_size_25 (h : SizeLowerBound 9 25) : DepthLowerBound 9 7 :=
  depth_lower_of_size_lower h (d := 6) (by omega)

theorem depth_lower_11_of_size_36 (h : SizeLowerBound 11 36) : DepthLowerBound 11 8 :=
  depth_lower_of_size_lower h (d := 7) (by omega)

theorem depth_lower_13_of_size_49 (h : SizeLowerBound 13 49) : DepthLowerBound 13 9 :=
  depth_lower_of_size_lower h (d := 8) (by omega)

theorem depth_lower_15_of_size_57 (h : SizeLowerBound 15 57) : DepthLowerBound 15 9 :=
  depth_lower_of_size_lower h (d := 8) (by omega)

theorem depth_lower_17_of_size_73 (h : SizeLowerBound 17 73) : DepthLowerBound 17 10 :=
  depth_lower_of_size_lower h (d := 9) (by omega)

theorem size_lower_of_11_ge_35 (h11 : SizeLowerBound 11 35) {m : Nat} (hm : 11 ≤ m) :
    SizeLowerBound m (35 + 4 * (m - 11)) :=
  size_lower_lift_const h11 (k := 3) (by decide) hm

theorem size_lower_of_13_ge_45 (h13 : SizeLowerBound 13 45) {m : Nat} (hm : 13 ≤ m) :
    SizeLowerBound m (45 + 4 * (m - 13)) :=
  size_lower_lift_const h13 (k := 3) (by decide) hm

theorem size_lower_of_14_ge_51 (h14 : SizeLowerBound 14 51) {m : Nat} (hm : 14 ≤ m) :
    SizeLowerBound m (51 + 4 * (m - 14)) :=
  size_lower_lift_const h14 (k := 3) (by decide) hm

theorem size_lower_of_15_ge_56 (h15 : SizeLowerBound 15 56) {m : Nat} (hm : 15 ≤ m) :
    SizeLowerBound m (56 + 4 * (m - 15)) :=
  size_lower_lift_const h15 (k := 3) (by decide) hm

theorem size_lower_of_17_ge_71 (h17 : SizeLowerBound 17 71) {m : Nat} (hm : 17 ≤ m) :
    SizeLowerBound m (71 + 5 * (m - 17)) :=
  size_lower_lift_const h17 (k := 4) (by decide) hm

end LeapsInBounds.SortingNetwork
