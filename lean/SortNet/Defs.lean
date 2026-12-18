/-!
# Sorting network definitions

Core definitions matching `LeapsInBounds.SortingNetwork` in pure Lean 4 Core
(using `Nat` directly, with no external library imports), together with
`SortsBool` and basic helper lemmas on `applyComparator`, `run`, `steps`, and
`depth`.
-/

namespace LeapsInBounds.SortingNetwork

/-- Apply the comparator `c` to the values `v` on the wires. -/
def applyComparator (v : Nat → Nat) (c : Nat × Nat) : Nat → Nat :=
  let i := min c.1 c.2
  let j := max c.1 c.2
  fun k => if k = i then min (v i) (v j) else if k = j then max (v i) (v j) else v k

/-- The values on the wires after applying the comparators of `net` in order. -/
def run (net : List (Nat × Nat)) (v : Nat → Nat) : Nat → Nat :=
  net.foldl applyComparator v

/-- Each comparator of `net` joins two different wires among `0, …, n - 1`. -/
def IsNetwork (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ c ∈ net, c.1 < n ∧ c.2 < n ∧ c.1 ≠ c.2

/-- `net` sorts every input on `n` wires. -/
def Sorts (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ v : Nat → Nat, ∀ i j, i ≤ j → j < n → run net v i ≤ run net v j

/-- The step at which each wire is last used by a comparator of `net`, or `0`
if it isn't. -/
def steps (net : List (Nat × Nat)) : Nat → Nat :=
  net.foldl (fun t c => let s := max (t c.1) (t c.2) + 1
    fun k => if k = c.1 ∨ k = c.2 then s else t k) (fun _ => 0)

/-- The depth of `net` on `n` wires: the last step at which any of its wires is
used. -/
def depth (n : Nat) (net : List (Nat × Nat)) : Nat :=
  ((List.range n).map (steps net)).foldr max 0

/-- `S(n) ≥ L`: every sorting network on `n` inputs has at least `L`
comparators. -/
def SizeLowerBound (n L : Nat) : Prop :=
  ∀ net : List (Nat × Nat), IsNetwork n net → Sorts n net → L ≤ net.length

/-- `S(n) ≤ L`: some sorting network on `n` inputs has at most `L`
comparators. -/
def SizeUpperBound (n L : Nat) : Prop :=
  ∃ net : List (Nat × Nat), IsNetwork n net ∧ Sorts n net ∧ net.length ≤ L

/-- `D(n) ≥ L`: every sorting network on `n` inputs has depth at least `L`. -/
def DepthLowerBound (n L : Nat) : Prop :=
  ∀ net : List (Nat × Nat), IsNetwork n net → Sorts n net → L ≤ depth n net

/-- `D(n) ≤ L`: some sorting network on `n` inputs has depth at most `L`. -/
def DepthUpperBound (n L : Nat) : Prop :=
  ∃ net : List (Nat × Nat), IsNetwork n net ∧ Sorts n net ∧ depth n net ≤ L

/-- Embed a Boolean wire assignment into `{0, 1} ⊆ Nat`. -/
def boolToNatVec (b : Nat → Bool) : Nat → Nat :=
  fun k => if b k then 1 else 0

/-- `net` sorts every `{0, 1}` input on `n` wires. -/
def SortsBool (n : Nat) (net : List (Nat × Nat)) : Prop :=
  ∀ b : Nat → Bool, ∀ i j, i ≤ j → j < n →
    run net (boolToNatVec b) i ≤ run net (boolToNatVec b) j

/-- Sanity check on the definitions: a lower bound on size never exceeds an
upper bound. -/
theorem SizeLowerBound.le_of_upperBound {n m L : Nat} (hl : SizeLowerBound n m)
    (hu : SizeUpperBound n L) : m ≤ L := by
  let ⟨net, hn, hs, hle⟩ := hu
  have := hl net hn hs
  omega

/-- Sanity check on the definitions: a lower bound on depth never exceeds an
upper bound. -/
theorem DepthLowerBound.le_of_upperBound {n m L : Nat} (hl : DepthLowerBound n m)
    (hu : DepthUpperBound n L) : m ≤ L := by
  let ⟨net, hn, hs, hle⟩ := hu
  have := hl net hn hs
  omega

/-! ### Basic lemmas on `applyComparator`, `run`, and `IsNetwork` -/

@[simp] theorem run_nil (v : Nat → Nat) : run [] v = v := rfl

@[simp] theorem run_cons (c : Nat × Nat) (cs : List (Nat × Nat)) (v : Nat → Nat) :
    run (c :: cs) v = run cs (applyComparator v c) := rfl

theorem run_append (net₁ net₂ : List (Nat × Nat)) (v : Nat → Nat) :
    run (net₁ ++ net₂) v = run net₂ (run net₁ v) := by
  simp [run, List.foldl_append]

theorem applyComparator_swap (v : Nat → Nat) (a b : Nat) :
    applyComparator v (b, a) = applyComparator v (a, b) := by
  funext k
  simp [applyComparator, Nat.min_comm, Nat.max_comm]

theorem applyComparator_eq_of_eq (v : Nat → Nat) {c : Nat × Nat} (h : c.1 = c.2) :
    applyComparator v c = v := by
  funext k
  simp only [applyComparator, h, Nat.min_self, Nat.max_self]
  split
  · subst_vars; rfl
  · rfl

theorem applyComparator_congr_lt {n : Nat} {u v : Nat → Nat} {c : Nat × Nat}
    (hc1 : c.1 < n) (hc2 : c.2 < n) (huv : ∀ k < n, u k = v k) :
    ∀ k < n, applyComparator u c k = applyComparator v c k := by
  intro k hk
  simp only [applyComparator]
  have hmin : min c.1 c.2 < n := by omega
  have hmax : max c.1 c.2 < n := by omega
  rw [huv _ hmin, huv _ hmax, huv _ hk]

theorem run_congr_lt {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {u v : Nat → Nat} (huv : ∀ k < n, u k = v k) :
    ∀ k < n, run net u k = run net v k := by
  induction net generalizing u v with
  | nil => exact huv
  | cons c cs ih =>
    have hc := hn c (by simp)
    have hcs : IsNetwork n cs := fun d hd => hn d (by simp [hd])
    exact ih hcs (applyComparator_congr_lt hc.1 hc.2.1 huv)

theorem applyComparator_other (v : Nat → Nat) (c : Nat × Nat) {k : Nat}
    (h1 : k ≠ c.1) (h2 : k ≠ c.2) : applyComparator v c k = v k := by
  simp only [applyComparator]
  have hm1 : k ≠ min c.1 c.2 := by omega
  have hm2 : k ≠ max c.1 c.2 := by omega
  simp [hm1, hm2]

theorem applyComparator_ordered (v : Nat → Nat) (c : Nat × Nat) :
    applyComparator v c (min c.1 c.2) ≤ applyComparator v c (max c.1 c.2) := by
  simp only [applyComparator]
  by_cases h : min c.1 c.2 = max c.1 c.2
  · simp [h]
  · have h' : max c.1 c.2 ≠ min c.1 c.2 := fun heq => h heq.symm
    simp [h']
    omega

theorem applyComparator_id_of_le (v : Nat → Nat) (c : Nat × Nat)
    (h : v (min c.1 c.2) ≤ v (max c.1 c.2)) : applyComparator v c = v := by
  funext k
  simp only [applyComparator]
  split
  · next heq => subst heq; omega
  · split
    · next heq => subst heq; omega
    · rfl

theorem applyComparator_idempotent (v : Nat → Nat) (c : Nat × Nat) :
    applyComparator (applyComparator v c) c = applyComparator v c :=
  applyComparator_id_of_le _ c (applyComparator_ordered v c)

theorem isNetwork_nil (n : Nat) : IsNetwork n [] := by
  intro c hc; simp at hc

theorem isNetwork_cons {n : Nat} {c : Nat × Nat} {cs : List (Nat × Nat)} :
    IsNetwork n (c :: cs) ↔ (c.1 < n ∧ c.2 < n ∧ c.1 ≠ c.2) ∧ IsNetwork n cs := by
  constructor
  · intro h
    exact ⟨h c (by simp), fun d hd => h d (by simp [hd])⟩
  · rintro ⟨hc, hcs⟩ d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact hc
    · exact hcs d hd

theorem isNetwork_append {n : Nat} {net₁ net₂ : List (Nat × Nat)} :
    IsNetwork n (net₁ ++ net₂) ↔ IsNetwork n net₁ ∧ IsNetwork n net₂ := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
           fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨h1, h2⟩ c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1 c hc
    · exact h2 c hc

theorem applyComparator_le_bound {v : Nat → Nat} {B : Nat} (hv : ∀ k, v k ≤ B)
    (c : Nat × Nat) : ∀ k, applyComparator v c k ≤ B := by
  intro k
  simp only [applyComparator]
  have h1 := hv (min c.1 c.2)
  have h2 := hv (max c.1 c.2)
  have h3 := hv k
  split
  · omega
  · split <;> omega

theorem run_le_bound (net : List (Nat × Nat)) {v : Nat → Nat} {B : Nat}
    (hv : ∀ k, v k ≤ B) : ∀ k, run net v k ≤ B := by
  induction net generalizing v with
  | nil => exact hv
  | cons c cs ih => exact ih (applyComparator_le_bound hv c)

theorem applyComparator_bool_closed {v : Nat → Nat} (hv : ∀ k, v k ≤ 1)
    (c : Nat × Nat) : ∃ b : Nat → Bool, applyComparator v c = boolToNatVec b := by
  refine ⟨fun k => decide (applyComparator v c k = 1), ?_⟩
  funext k
  have hk := applyComparator_le_bound hv c k
  simp only [boolToNatVec, decide_eq_true_eq]
  split <;> omega

theorem run_bool_closed (net : List (Nat × Nat)) (b : Nat → Bool) :
    ∃ b' : Nat → Bool, run net (boolToNatVec b) = boolToNatVec b' := by
  refine ⟨fun k => decide (run net (boolToNatVec b) k = 1), ?_⟩
  funext k
  have hb : ∀ j, boolToNatVec b j ≤ 1 := fun j => by simp only [boolToNatVec]; split <;> omega
  have hk := run_le_bound net hb k
  simp only [boolToNatVec, decide_eq_true_eq]
  split <;> omega

theorem sorts_iff_adj (n : Nat) (net : List (Nat × Nat)) :
    Sorts n net ↔ ∀ v : Nat → Nat, ∀ i, i + 1 < n → run net v i ≤ run net v (i + 1) := by
  constructor
  · intro hs v i hi
    exact hs v i (i + 1) (Nat.le_succ i) hi
  · intro hadj v i j hij hj
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi; exact Nat.le_refl _
    | succ j ih =>
      by_cases h : i ≤ j
      · exact Nat.le_trans (ih h (by omega)) (hadj v j hj)
      · have hi : i = j + 1 := by omega
        subst hi; exact Nat.le_refl _

theorem sortsBool_iff_adj (n : Nat) (net : List (Nat × Nat)) :
    SortsBool n net ↔
      ∀ b : Nat → Bool, ∀ i, i + 1 < n →
        run net (boolToNatVec b) i ≤ run net (boolToNatVec b) (i + 1) := by
  constructor
  · intro hs b i hi
    exact hs b i (i + 1) (Nat.le_succ i) hi
  · intro hadj b i j hij hj
    induction j with
    | zero =>
      have hi : i = 0 := by omega
      subst hi; exact Nat.le_refl _
    | succ j ih =>
      by_cases h : i ≤ j
      · exact Nat.le_trans (ih h (by omega)) (hadj b j hj)
      · have hi : i = j + 1 := by omega
        subst hi; exact Nat.le_refl _

/-! ### Basic lemmas on `steps` and `depth` -/

/-- Single step update for comparator depth tracking. -/
def stepOne (t : Nat → Nat) (c : Nat × Nat) : Nat → Nat :=
  let s := max (t c.1) (t c.2) + 1
  fun k => if k = c.1 ∨ k = c.2 then s else t k

/-- Generalized `steps` starting from an arbitrary initial wire-time map `t`. -/
def stepsFrom (t : Nat → Nat) (net : List (Nat × Nat)) : Nat → Nat :=
  net.foldl stepOne t

theorem steps_eq_stepsFrom (net : List (Nat × Nat)) :
    steps net = stepsFrom (fun _ => 0) net := rfl

@[simp] theorem stepsFrom_nil (t : Nat → Nat) : stepsFrom t [] = t := rfl

@[simp] theorem stepsFrom_cons (t : Nat → Nat) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    stepsFrom t (c :: cs) = stepsFrom (stepOne t c) cs := rfl

theorem stepsFrom_append (t : Nat → Nat) (net₁ net₂ : List (Nat × Nat)) :
    stepsFrom t (net₁ ++ net₂) = stepsFrom (stepsFrom t net₁) net₂ := by
  simp [stepsFrom, List.foldl_append]

theorem stepOne_mono {t₁ t₂ : Nat → Nat} (h : ∀ k, t₁ k ≤ t₂ k) (c : Nat × Nat) :
    ∀ k, stepOne t₁ c k ≤ stepOne t₂ c k := by
  intro k
  simp only [stepOne]
  have h1 := h c.1; have h2 := h c.2; have hk := h k
  split <;> omega

theorem stepsFrom_mono {t₁ t₂ : Nat → Nat} (h : ∀ k, t₁ k ≤ t₂ k)
    (net : List (Nat × Nat)) : ∀ k, stepsFrom t₁ net k ≤ stepsFrom t₂ net k := by
  induction net generalizing t₁ t₂ with
  | nil => exact h
  | cons c cs ih => exact ih (stepOne_mono h c)

theorem le_stepOne (t : Nat → Nat) (c : Nat × Nat) (k : Nat) :
    t k ≤ stepOne t c k := by
  simp only [stepOne]
  split
  · next hc => rcases hc with rfl | rfl <;> omega
  · exact Nat.le_refl _

theorem le_stepsFrom (t : Nat → Nat) (net : List (Nat × Nat)) (k : Nat) :
    t k ≤ stepsFrom t net k := by
  induction net generalizing t with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.le_trans (le_stepOne t c k) (ih (stepOne t c))

theorem stepOne_swap (t : Nat → Nat) (a b : Nat) :
    stepOne t (b, a) = stepOne t (a, b) := by
  funext k
  simp only [stepOne, Nat.max_comm]
  by_cases h1 : k = a <;> by_cases h2 : k = b <;> simp [h1, h2]

theorem foldr_max_le_iff (xs : List Nat) (d : Nat) :
    xs.foldr max 0 ≤ d ↔ ∀ x ∈ xs, x ≤ d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mem_cons]
    constructor
    · intro h y hy
      rcases hy with rfl | hy
      · omega
      · exact (ih.mp (by omega)) y hy
    · intro h
      have hx := h x (Or.inl rfl)
      have hxs := ih.mpr (fun y hy => h y (Or.inr hy))
      omega

theorem depth_le_iff (n : Nat) (net : List (Nat × Nat)) (d : Nat) :
    depth n net ≤ d ↔ ∀ k < n, steps net k ≤ d := by
  simp only [depth, foldr_max_le_iff, List.mem_map, List.mem_range]
  constructor
  · intro h k hk
    exact h (steps net k) ⟨k, hk, rfl⟩
  · rintro h _ ⟨k, hk, rfl⟩
    exact h k hk

theorem steps_le_depth {n k : Nat} (net : List (Nat × Nat)) (hk : k < n) :
    steps net k ≤ depth n net :=
  (depth_le_iff n net (depth n net)).mp (Nat.le_refl _) k hk

theorem depth_le_of_steps_le {n m : Nat} {net₁ net₂ : List (Nat × Nat)}
    (h : ∀ k < n, ∃ j < m, steps net₁ k ≤ steps net₂ j) :
    depth n net₁ ≤ depth m net₂ := by
  rw [depth_le_iff]
  intro k hk
  let ⟨j, hj, hle⟩ := h k hk
  exact Nat.le_trans hle (steps_le_depth net₂ hj)

end LeapsInBounds.SortingNetwork
