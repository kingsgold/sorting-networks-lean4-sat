import SortNet.ZeroOne

/-!
# Sorting network lower bounds

Proves:
- Directed comparator networks and Knuth's standardization theorem (TAOCP Vol. 3,
  Ex. 5.3.4.16): every directed sorting network converts into a standard sorting
  network of identical length and depth.
- Exact `+∞` trace-deletion (`pruneMax`) and `-∞` trace-deletion (`pruneMin` via
  reflection symmetry), preserving `IsNetwork` and `Sorts`, deleting `traceMaxLen`
  (resp. `traceMinLen`) comparators, and never increasing `depth`.
- Monotonicity of `SizeLowerBound` and `DepthLowerBound`.
- Van Voorhis / Knuth 1-value inequality via an integer Kraft-weight invariant:
  `S(n + 1) ≥ S(n) + ⌈log₂(n + 1)⌉` (`size_lower_step`), plus `D(n) ≥ ⌈log₂ n⌉`.
- Sharp layer-capacity inequality: `net.length ≤ (n / 2) * depth n net` and
  `2 * net.length ≤ n * depth n net`, giving `depth_lower_of_size_lower`.
- Exact small optimal bounds `S(1)=0, S(2)=1, S(3)=3, S(4)=5` and
  `D(1)=0, D(2)=1, D(3)=3, D(4)=3`.
- Conditional lifting theorems from `SizeLowerBound 12 39` (up to `S(32) ≥ 135`)
  and from `SizeLowerBound 16 60` (up to `S(32) ≥ 140`).
-/

namespace LeapsInBounds.SortingNetwork

/-! ### Finite sums, maxima, and index utilities -/

/-- Sum of `f 0 + f 1 + … + f (n - 1)`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumRange k f + f k

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k < n, f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumRange_le_sumRange {n : Nat} {f g : Nat → Nat} (h : ∀ k < n, f k ≤ g k) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (by omega)
    omega

theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Nat.succ_mul]

theorem sumRange_ite_eq (n a c : Nat) :
    sumRange n (fun k => if k = a then c else 0) = if a < n then c else 0 := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    by_cases hka : k = a
    · subst hka; simp
    · by_cases ha : a < k <;> simp [hka, ha] <;> omega

theorem sumRange_stepVec (n t : Nat) :
    sumRange n (fun k => if t ≤ k then 1 else 0) = n - t := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    by_cases h : t ≤ k <;> simp [h] <;> omega

theorem sumRange_extract_two {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (f : Nat → Nat) :
    sumRange n f = f a + f b + sumRange n (fun k => if k = a ∨ k = b then 0 else f k) := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hka : k = a
    · subst hka
      have hbk : b < k := by omega
      have h1 : ∀ m, b < m → sumRange m f = f b + sumRange m (fun x => if x = b then 0 else f x) := by
        intro m
        induction m with
        | zero => omega
        | succ r ihr =>
          intro hbr
          simp only [sumRange]
          by_cases hrb : r = b
          · subst hrb
            have hc : sumRange r (fun x => if x = r then 0 else f x) = sumRange r f :=
              sumRange_congr (fun x hx => by simp [show x ≠ r by omega])
            rw [hc]; simp; omega
          · have := ihr (by omega)
            simp [hrb]; omega
      have hc : sumRange k (fun x => if x = k ∨ x = b then 0 else f x) =
          sumRange k (fun x => if x = b then 0 else f x) :=
        sumRange_congr (fun x hx => by simp [show x ≠ k by omega])
      rw [hc, h1 k hbk]; simp; omega
    · by_cases hkb : k = b
      · subst hkb
        have hak : a < k := by omega
        have h1 : ∀ m, a < m → sumRange m f = f a + sumRange m (fun x => if x = a then 0 else f x) := by
          intro m
          induction m with
          | zero => omega
          | succ r ihr =>
            intro har
            simp only [sumRange]
            by_cases hra : r = a
            · subst hra
              have hc : sumRange r (fun x => if x = r then 0 else f x) = sumRange r f :=
                sumRange_congr (fun x hx => by simp [show x ≠ r by omega])
              rw [hc]; simp; omega
            · have := ihr (by omega)
              simp [hra]; omega
        have hc : sumRange k (fun x => if x = a ∨ x = k then 0 else f x) =
            sumRange k (fun x => if x = a then 0 else f x) :=
          sumRange_congr (fun x hx => by simp [show x ≠ k by omega])
        rw [hc, h1 k hak]; simp; omega
      · have := ih (by omega) (by omega)
        simp [hka, hkb]; omega

theorem sumRange_le_of_update_two {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    {f g : Nat → Nat} (hother : ∀ k < n, k ≠ a → k ≠ b → f k = g k)
    (htwo : f a + f b ≤ g a + g b) :
    sumRange n f ≤ sumRange n g := by
  rw [sumRange_extract_two ha hb hab f, sumRange_extract_two ha hb hab g]
  have hc : sumRange n (fun k => if k = a ∨ k = b then 0 else f k) =
      sumRange n (fun k => if k = a ∨ k = b then 0 else g k) := by
    apply sumRange_congr
    intro k hk
    by_cases h : k = a ∨ k = b
    · simp [h]
    · simp [h, hother k hk (fun h1 => h (Or.inl h1)) (fun h2 => h (Or.inr h2))]
  omega

theorem sumRange_eq_of_update_two {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b)
    {f g : Nat → Nat} (hother : ∀ k < n, k ≠ a → k ≠ b → f k = g k)
    (htwo : f a + f b = g a + g b) :
    sumRange n f = sumRange n g :=
  Nat.le_antisymm
    (sumRange_le_of_update_two ha hb hab hother (by omega))
    (sumRange_le_of_update_two ha hb hab (fun k hk h1 h2 => (hother k hk h1 h2).symm) (by omega))

/-- Maximum of `f 0, …, f (n - 1)`, or `0` when `n = 0`. -/
def maxRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => max (maxRange k f) (f k)

theorem le_maxRange {n k : Nat} (f : Nat → Nat) (hk : k < n) : f k ≤ maxRange n f := by
  induction n with
  | zero => omega
  | succ r ih =>
    simp only [maxRange]
    by_cases h : k = r
    · subst h; omega
    · have := ih (by omega); omega

theorem exists_eq_maxRange {n : Nat} (hn : 1 ≤ n) (f : Nat → Nat) :
    ∃ k < n, f k = maxRange n f := by
  induction n with
  | zero => omega
  | succ r ih =>
    cases r with
    | zero => exact ⟨0, by omega, by simp [maxRange]⟩
    | succ r' =>
      let ⟨k, hk, heq⟩ := ih (by omega)
      simp only [maxRange]
      have heq' : f k = max (maxRange r' f) (f r') := heq
      by_cases hle : max (maxRange r' f) (f r') ≤ f (r' + 1)
      · exact ⟨r' + 1, by omega, by omega⟩
      · exact ⟨k, by omega, by omega⟩

theorem sorted_bool_unique {m t : Nat} (ht : t ≤ m) {f : Nat → Nat}
    (hb : ∀ k < m, f k ≤ 1)
    (hsort : ∀ i j, i ≤ j → j < m → f i ≤ f j)
    (hsum : sumRange m f = m - t) :
    ∀ k < m, f k = if t ≤ k then 1 else 0 := by
  intro k hk
  by_cases htk : t ≤ k
  · simp only [htk, ite_true]
    by_cases hfk : f k = 1
    · exact hfk
    · have hfk0 : f k = 0 := by have := hb k hk; omega
      have hle : sumRange m f ≤ sumRange m (fun r => if k + 1 ≤ r then 1 else 0) := by
        apply sumRange_le_sumRange
        intro r hr
        by_cases hrk : k + 1 ≤ r
        · simp [hrk, hb r hr]
        · have := hsort r k (by omega) hk
          simp [hrk]; omega
      rw [sumRange_stepVec, hsum] at hle
      omega
  · simp only [htk, ite_false]
    by_cases hfk : f k = 0
    · exact hfk
    · have hfk1 : f k = 1 := by have := hb k hk; omega
      have hge : sumRange m (fun r => if k ≤ r then 1 else 0) ≤ sumRange m f := by
        apply sumRange_le_sumRange
        intro r hr
        by_cases hrk : k ≤ r
        · have := hsort k r hrk hr
          simp [hrk]; omega
        · simp [hrk]
      rw [sumRange_stepVec, hsum] at hge
      omega

/-- Swap `a` and `b`, fixing all other natural numbers. -/
def swapNat (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

theorem swapNat_involutive (a b x : Nat) : swapNat a b (swapNat a b x) = x := by
  simp only [swapNat]
  by_cases h1 : x = a
  · simp [h1]
  · by_cases h2 : x = b
    · subst h2; simp
    · simp [h1, h2]

theorem swapNat_lt {n a b x : Nat} (ha : a < n) (hb : b < n) (hx : x < n) :
    swapNat a b x < n := by
  simp only [swapNat]
  split
  · exact hb
  · split
    · exact ha
    · exact hx

theorem swapNat_ne {a b x y : Nat} (h : x ≠ y) : swapNat a b x ≠ swapNat a b y := by
  intro heq
  apply h
  have := congrArg (swapNat a b) heq
  rwa [swapNat_involutive, swapNat_involutive] at this

/-- Delete index `w` from `0, …, n - 1` by shifting elements `> w` down by `1`. -/
def shiftDown (w x : Nat) : Nat :=
  if x < w then x else x - 1

theorem shiftDown_lt {n w x : Nat} (hw : w < n) (hx : x < n) (hne : x ≠ w) :
    shiftDown w x < n - 1 := by
  simp only [shiftDown]; split <;> omega

theorem shiftDown_inj {w x y : Nat} (hx : x ≠ w) (hy : y ≠ w)
    (heq : shiftDown w x = shiftDown w y) : x = y := by
  simp only [shiftDown] at heq
  split at heq <;> split at heq <;> omega

/-- Relabel every wire of a network by `f`. -/
def mapNet (f : Nat → Nat) (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun c => (f c.1, f c.2)

@[simp] theorem mapNet_length (f : Nat → Nat) (net : List (Nat × Nat)) :
    (mapNet f net).length = net.length := by
  simp [mapNet]

@[simp] theorem mapNet_nil (f : Nat → Nat) : mapNet f [] = [] := rfl

@[simp] theorem mapNet_cons (f : Nat → Nat) (c : Nat × Nat) (cs : List (Nat × Nat)) :
    mapNet f (c :: cs) = (f c.1, f c.2) :: mapNet f cs := rfl

/-- Orient every comparator `(a, b)` into `(min a b, max a b)`. -/
def orientNet (net : List (Nat × Nat)) : List (Nat × Nat) :=
  net.map fun c => (min c.1 c.2, max c.1 c.2)

@[simp] theorem orientNet_length (net : List (Nat × Nat)) :
    (orientNet net).length = net.length := by
  simp [orientNet]

theorem orientNet_isNetwork {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    IsNetwork n (orientNet net) := by
  intro c hc
  simp only [orientNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hn d hd
  dsimp only; omega

theorem stepsFrom_mapNet {P : Nat → Prop} {f : Nat → Nat}
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    {net : List (Nat × Nat)} (hnet : ∀ c ∈ net, P c.1 ∧ P c.2)
    (t : Nat → Nat) :
    ∀ k, P k → stepsFrom t (mapNet f net) (f k) = stepsFrom (fun x => t (f x)) net k := by
  induction net generalizing t with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    have hc := hnet c (by simp)
    have hcs : ∀ d ∈ cs, P d.1 ∧ P d.2 := fun d hd => hnet d (by simp [hd])
    intro k hk
    simp only [mapNet_cons, stepsFrom_cons]
    rw [ih hcs (stepOne t (f c.1, f c.2)) k hk]
    have hcongr : ∀ (t₁ t₂ : Nat → Nat) (g : List (Nat × Nat)),
        (∀ d ∈ g, P d.1 ∧ P d.2) → (∀ x, P x → t₁ x = t₂ x) →
        ∀ x, P x → stepsFrom t₁ g x = stepsFrom t₂ g x := by
      intro t₁ t₂ g
      induction g generalizing t₁ t₂ with
      | nil => intro _ heq x hx; exact heq x hx
      | cons d ds ihg =>
        intro hg heq x hx
        have hd := hg d (by simp)
        apply ihg (stepOne t₁ d) (stepOne t₂ d) (fun e' he' => hg e' (by simp [he'])) _ x hx
        intro y hy
        simp only [stepOne, heq d.1 hd.1, heq d.2 hd.2, heq y hy]
    apply hcongr _ _ cs hcs _ k hk
    intro x hx
    simp only [stepOne]
    have h1 : f x = f c.1 ↔ x = c.1 := ⟨hinj x c.1 hx hc.1, fun h => h ▸ rfl⟩
    have h2 : f x = f c.2 ↔ x = c.2 := ⟨hinj x c.2 hx hc.2, fun h => h ▸ rfl⟩
    simp [h1, h2]

theorem stepsFrom_mapNet_swap (a b : Nat) (net : List (Nat × Nat)) (t : Nat → Nat) (x : Nat) :
    stepsFrom t (mapNet (swapNat a b) net) x =
      stepsFrom (fun k => t (swapNat a b k)) net (swapNat a b x) := by
  have h := stepsFrom_mapNet (P := fun _ => True) (f := swapNat a b)
    (net := net)
    (fun u v _ _ heq => by
      have := congrArg (swapNat a b) heq
      rwa [swapNat_involutive, swapNat_involutive] at this)
    (fun _ _ => ⟨trivial, trivial⟩) t (swapNat a b x) trivial
  rwa [swapNat_involutive] at h

theorem orientNet_stepsFrom (t : Nat → Nat) (net : List (Nat × Nat)) :
    stepsFrom t (orientNet net) = stepsFrom t net := by
  induction net generalizing t with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, stepsFrom_cons]
    have hs : stepOne t (min c.1 c.2, max c.1 c.2) = stepOne t c := by
      rcases Nat.le_total c.1 c.2 with h | h
      · simp [Nat.min_eq_left h, Nat.max_eq_right h]
      · simp [Nat.min_eq_right h, Nat.max_eq_left h, stepOne_swap]
    rw [hs]
    exact ih (stepOne t c)

theorem orientNet_depth (n : Nat) (net : List (Nat × Nat)) :
    depth n (orientNet net) = depth n net := by
  apply Nat.le_antisymm <;> rw [depth_le_iff] <;> intro k hk
  · rw [steps_eq_stepsFrom, orientNet_stepsFrom]; exact steps_le_depth net hk
  · have h := steps_le_depth (orientNet net) hk
    rwa [steps_eq_stepsFrom, orientNet_stepsFrom] at h

/-! ### Directed comparator networks and Knuth's standardization theorem -/

/-- Apply directed comparator `c = (a, b)`: place `min` on `a` and `max` on `b`. -/
def dapply (v : Nat → Nat) (c : Nat × Nat) : Nat → Nat :=
  fun k => if k = c.1 then min (v c.1) (v c.2) else if k = c.2 then max (v c.1) (v c.2) else v k

/-- Run a directed comparator network on wire values `v`. -/
def drun (g : List (Nat × Nat)) (v : Nat → Nat) : Nat → Nat :=
  g.foldl dapply v

/-- A directed network sorts `m` wires into ascending order. -/
def DSorts (m : Nat) (g : List (Nat × Nat)) : Prop :=
  ∀ v : Nat → Nat, ∀ i j, i ≤ j → j < m → drun g v i ≤ drun g v j

@[simp] theorem drun_nil (v : Nat → Nat) : drun [] v = v := rfl

@[simp] theorem drun_cons (c : Nat × Nat) (cs : List (Nat × Nat)) (v : Nat → Nat) :
    drun (c :: cs) v = drun cs (dapply v c) := rfl

theorem dapply_eq_applyComparator_of_le (v : Nat → Nat) {c : Nat × Nat} (h : c.1 ≤ c.2) :
    dapply v c = applyComparator v c := by
  funext k
  simp [dapply, applyComparator, Nat.min_eq_left h, Nat.max_eq_right h]

theorem drun_orientNet (net : List (Nat × Nat)) (v : Nat → Nat) :
    drun (orientNet net) v = run net v := by
  induction net generalizing v with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, drun_cons, run_cons]
    have hd : dapply v (min c.1 c.2, max c.1 c.2) = applyComparator v c := rfl
    rw [hd]
    exact ih (applyComparator v c)

theorem drun_eq_run_of_std {g : List (Nat × Nat)} (hstd : ∀ c ∈ g, c.1 ≤ c.2)
    (v : Nat → Nat) : drun g v = run g v := by
  induction g generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [drun_cons, run_cons, dapply_eq_applyComparator_of_le v (hstd c (by simp))]
    exact ih (fun d hd => hstd d (by simp [hd])) _

theorem dapply_congr {P : Nat → Prop} {c : Nat × Nat} (hc : P c.1 ∧ P c.2)
    {u v : Nat → Nat} (huv : ∀ k, P k → u k = v k) :
    ∀ k, P k → dapply u c k = dapply v c k := by
  intro k hk
  simp only [dapply, huv c.1 hc.1, huv c.2 hc.2, huv k hk]

theorem drun_congr {P : Nat → Prop} {g : List (Nat × Nat)}
    (hg : ∀ c ∈ g, P c.1 ∧ P c.2) {u v : Nat → Nat} (huv : ∀ k, P k → u k = v k) :
    ∀ k, P k → drun g u k = drun g v k := by
  induction g generalizing u v with
  | nil => exact huv
  | cons c cs ih =>
    exact ih (fun d hd => hg d (by simp [hd])) (dapply_congr (hg c (by simp)) huv)

theorem dapply_other (v : Nat → Nat) (c : Nat × Nat) {k : Nat}
    (h1 : k ≠ c.1) (h2 : k ≠ c.2) : dapply v c k = v k := by
  simp [dapply, h1, h2]

theorem drun_other {g : List (Nat × Nat)} {k : Nat}
    (hk : ∀ c ∈ g, k ≠ c.1 ∧ k ≠ c.2) (v : Nat → Nat) : drun g v k = v k := by
  induction g generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have hc := hk c (by simp)
    rw [drun_cons, ih (fun d hd => hk d (by simp [hd])), dapply_other v c hc.1 hc.2]

theorem drun_mapNet {P : Nat → Prop} {f : Nat → Nat}
    (hinj : ∀ x y, P x → P y → f x = f y → x = y)
    {g : List (Nat × Nat)} (hg : ∀ c ∈ g, P c.1 ∧ P c.2) (u : Nat → Nat) :
    ∀ k, P k → drun (mapNet f g) u (f k) = drun g (fun x => u (f x)) k := by
  induction g generalizing u with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    have hc := hg c (by simp)
    have hcs : ∀ d ∈ cs, P d.1 ∧ P d.2 := fun d hd => hg d (by simp [hd])
    intro k hk
    simp only [mapNet_cons, drun_cons]
    rw [ih hcs (dapply u (f c.1, f c.2)) k hk]
    apply drun_congr hcs _ k hk
    intro x hx
    simp only [dapply]
    have h1 : f x = f c.1 ↔ x = c.1 := ⟨hinj x c.1 hx hc.1, fun h => h ▸ rfl⟩
    have h2 : f x = f c.2 ↔ x = c.2 := ⟨hinj x c.2 hx hc.2, fun h => h ▸ rfl⟩
    simp [h1, h2]

theorem drun_mapNet_swap (a b : Nat) (g : List (Nat × Nat)) (u : Nat → Nat) (x : Nat) :
    drun (mapNet (swapNat a b) g) (fun k => u (swapNat a b k)) x = drun g u (swapNat a b x) := by
  have h := drun_mapNet (P := fun _ => True) (f := swapNat a b) (g := g)
    (fun p q _ _ heq => by
      have := congrArg (swapNat a b) heq
      rwa [swapNat_involutive, swapNat_involutive] at this)
    (fun _ _ => ⟨trivial, trivial⟩) (fun k => u (swapNat a b k)) (swapNat a b x) trivial
  rw [swapNat_involutive] at h
  have hu : (fun y => u (swapNat a b (swapNat a b y))) = u := by
    funext y; rw [swapNat_involutive]
  rwa [hu] at h

theorem dapply_comp_mono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (v : Nat → Nat) (c : Nat × Nat) :
    dapply (fun k => f (v k)) c = fun k => f (dapply v c k) := by
  funext k
  simp only [dapply]
  rcases Nat.le_total (v c.1) (v c.2) with h | h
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

theorem drun_comp_mono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    (g : List (Nat × Nat)) (v : Nat → Nat) :
    drun g (fun k => f (v k)) = fun k => f (drun g v k) := by
  induction g generalizing v with
  | nil => rfl
  | cons c cs ih =>
    rw [drun_cons, drun_cons, dapply_comp_mono hf v c]
    exact ih (dapply v c)

theorem drun_sumRange {m : Nat} {g : List (Nat × Nat)} (hg : IsNetwork m g) (v : Nat → Nat) :
    sumRange m (drun g v) = sumRange m v := by
  induction g generalizing v with
  | nil => rfl
  | cons c cs ih =>
    have ⟨⟨h1, h2, hne⟩, hcs⟩ := isNetwork_cons.mp hg
    rw [drun_cons, ih hcs (dapply v c)]
    apply sumRange_eq_of_update_two h1 h2 hne
    · intro k _ hk1 hk2; exact dapply_other v c hk1 hk2
    · simp only [dapply, ite_true, hne.symm, ite_false]; omega

theorem drun_le_one {m : Nat} {g : List (Nat × Nat)} (hg : IsNetwork m g)
    {v : Nat → Nat} (hv : ∀ k < m, v k ≤ 1) : ∀ k < m, drun g v k ≤ 1 := by
  induction g generalizing v with
  | nil => exact hv
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hg
    apply ih hcs
    intro k hk
    simp only [dapply]
    have hv1 := hv c.1 h1; have hv2 := hv c.2 h2; have hvk := hv k hk
    split
    · omega
    · split <;> omega

theorem drun_stepVec_of_dsorts {m t : Nat} (ht : t ≤ m) {g : List (Nat × Nat)}
    (hg : IsNetwork m g) (hs : DSorts m g) :
    ∀ k < m, drun g (fun r => if t ≤ r then 1 else 0) k = if t ≤ k then 1 else 0 := by
  apply sorted_bool_unique ht
  · exact drun_le_one hg (fun r _ => by split <;> omega)
  · exact hs _
  · rw [drun_sumRange hg, sumRange_stepVec]

theorem drun_id_of_dsorts {m : Nat} {g : List (Nat × Nat)}
    (hg : IsNetwork m g) (hs : DSorts m g) : ∀ k < m, drun g id k = k := by
  intro k hk
  have h1 : (if k ≤ drun g id k then 1 else 0) = if k ≤ k then 1 else 0 := by
    have hm := congrFun (drun_comp_mono (threshold_mono k) g id) k
    rw [← hm]
    exact drun_stepVec_of_dsorts (by omega) hg hs k hk
  have h2 : (if k + 1 ≤ drun g id k then 1 else 0) = if k + 1 ≤ k then 1 else 0 := by
    have hm := congrFun (drun_comp_mono (threshold_mono (k + 1)) g id) k
    rw [← hm]
    exact drun_stepVec_of_dsorts (by omega) hg hs k hk
  by_cases ha : k ≤ drun g id k
  · by_cases hb : k + 1 ≤ drun g id k
    · simp [hb] at h2
    · omega
  · simp [ha] at h1

theorem drun_std_id {g : List (Nat × Nat)} (hstd : ∀ c ∈ g, c.1 ≤ c.2) :
    drun g id = id := by
  induction g with
  | nil => rfl
  | cons c cs ih =>
    have hc := hstd c (by simp)
    have hstep : dapply id c = id := by
      funext k
      simp only [dapply, id_eq]
      split
      · next h => subst h; omega
      · split
        · next h => subst h; omega
        · rfl
    rw [drun_cons, hstep]
    exact ih (fun d hd => hstd d (by simp [hd]))

/-- Knuth's standardization: convert any directed comparator network into a
standard one (`a ≤ b` for every comparator). -/
def standardize : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (a, b) :: rest =>
    if a ≤ b then (a, b) :: standardize rest
    else (b, a) :: standardize (mapNet (swapNat a b) rest)
termination_by g => g.length

/-- Companion output permutation tracking `standardize`. -/
def stdPerm : List (Nat × Nat) → Nat → Nat
  | [] => id
  | (a, b) :: rest =>
    if a ≤ b then stdPerm rest
    else fun k => swapNat a b (stdPerm (mapNet (swapNat a b) rest) k)
termination_by g => g.length

theorem isNetwork_mapNet_swap {m a b : Nat} (ha : a < m) (hb : b < m)
    {g : List (Nat × Nat)} (hg : IsNetwork m g) :
    IsNetwork m (mapNet (swapNat a b) g) := by
  intro c hc
  simp only [mapNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hg d hd
  exact ⟨swapNat_lt ha hb h1, swapNat_lt ha hb h2, swapNat_ne hne⟩

theorem standardize_length (g : List (Nat × Nat)) : (standardize g).length = g.length := by
  match g with
  | [] => simp [standardize]
  | (a, b) :: rest =>
    rw [standardize]
    split
    · simp only [List.length_cons, standardize_length rest]
    · simp only [List.length_cons, standardize_length (mapNet (swapNat a b) rest), mapNet_length]
termination_by g.length

theorem standardize_std (g : List (Nat × Nat)) : ∀ c ∈ standardize g, c.1 ≤ c.2 := by
  match g with
  | [] => intro c hc; simp [standardize] at hc
  | (a, b) :: rest =>
    rw [standardize]
    split
    · next hle =>
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact hle
      · exact standardize_std rest c hc
    · next hgt =>
      intro c hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · dsimp only; omega
      · exact standardize_std (mapNet (swapNat a b) rest) c hc
termination_by g.length

theorem standardize_isNetwork {m : Nat} {g : List (Nat × Nat)} (hg : IsNetwork m g) :
    IsNetwork m (standardize g) := by
  match g with
  | [] => simp [standardize, isNetwork_nil]
  | (a, b) :: rest =>
    have ⟨⟨ha, hb, hne⟩, hrest⟩ := isNetwork_cons.mp hg
    rw [standardize]
    split
    · exact isNetwork_cons.mpr ⟨⟨ha, hb, hne⟩, standardize_isNetwork hrest⟩
    · exact isNetwork_cons.mpr
        ⟨⟨hb, ha, hne.symm⟩, standardize_isNetwork (isNetwork_mapNet_swap ha hb hrest)⟩
termination_by g.length

theorem stdPerm_lt {m : Nat} {g : List (Nat × Nat)} (hg : IsNetwork m g) {k : Nat}
    (hk : k < m) : stdPerm g k < m := by
  match g with
  | [] => simpa [stdPerm] using hk
  | (a, b) :: rest =>
    have ⟨⟨ha, hb, _⟩, hrest⟩ := isNetwork_cons.mp hg
    rw [stdPerm]
    split
    · exact stdPerm_lt hrest hk
    · exact swapNat_lt ha hb (stdPerm_lt (isNetwork_mapNet_swap ha hb hrest) hk)
termination_by g.length

theorem standardize_drun (g : List (Nat × Nat)) (v : Nat → Nat) (k : Nat) :
    drun (standardize g) v k = drun g v (stdPerm g k) := by
  match g with
  | [] => simp [standardize, stdPerm]
  | (a, b) :: rest =>
    rw [standardize, stdPerm]
    split
    · simp only [drun_cons]
      exact standardize_drun rest (dapply v (a, b)) k
    · next hgt =>
      simp only [drun_cons]
      have hflip : dapply v (b, a) = fun x => dapply v (a, b) (swapNat a b x) := by
        funext x
        simp only [dapply, swapNat]
        by_cases h1 : x = a
        · have hne : a ≠ b := by omega
          rw [h1]; simp [hne, hne.symm, Nat.max_comm]
        · by_cases h2 : x = b
          · subst h2; simp [Nat.min_comm]
          · simp [h1, h2]
      rw [standardize_drun (mapNet (swapNat a b) rest) (dapply v (b, a)) k, hflip,
        drun_mapNet_swap]
termination_by g.length

theorem standardize_stepsFrom (g : List (Nat × Nat)) (t : Nat → Nat) (k : Nat) :
    stepsFrom t (standardize g) k = stepsFrom t g (stdPerm g k) := by
  match g with
  | [] => simp [standardize, stdPerm]
  | (a, b) :: rest =>
    rw [standardize, stdPerm]
    split
    · simp only [stepsFrom_cons]
      exact standardize_stepsFrom rest (stepOne t (a, b)) k
    · simp only [stepsFrom_cons]
      rw [standardize_stepsFrom (mapNet (swapNat a b) rest) (stepOne t (b, a)) k,
        stepsFrom_mapNet_swap, stepOne_swap]
      have ht : (fun x => stepOne t (a, b) (swapNat a b x)) = stepOne t (a, b) := by
        funext x
        simp only [stepOne, swapNat]
        by_cases h1 : x = a
        · subst h1; simp
        · by_cases h2 : x = b
          · subst h2; simp
          · simp [h1, h2]
      rw [ht]
termination_by g.length

theorem standardize_depth_le {m : Nat} {g : List (Nat × Nat)} (hg : IsNetwork m g) :
    depth m (standardize g) ≤ depth m g := by
  apply depth_le_of_steps_le
  intro k hk
  refine ⟨stdPerm g k, stdPerm_lt hg hk, ?_⟩
  rw [steps_eq_stepsFrom, steps_eq_stepsFrom, standardize_stepsFrom]
  exact Nat.le_refl _

/-- Knuth's standardization theorem: if a directed network `g` sorts `m` wires,
then `standardize g` is a standard sorting network on `m` wires. -/
theorem standardize_sorts {m : Nat} {g : List (Nat × Nat)}
    (hg : IsNetwork m g) (hs : DSorts m g) : Sorts m (standardize g) := by
  have hstd := standardize_std g
  have hperm : ∀ k < m, stdPerm g k = k := by
    intro k hk
    have h1 := standardize_drun g id k
    rw [drun_std_id hstd, drun_id_of_dsorts hg hs (stdPerm g k) (stdPerm_lt hg hk)] at h1
    exact h1.symm
  intro v i j hij hj
  rw [← drun_eq_run_of_std hstd, standardize_drun, standardize_drun,
    hperm i (by omega), hperm j hj]
  exact hs v i j hij hj

/-! ### Exact `+∞` trace-deletion (`pruneMax`) and `-∞` trace-deletion (`pruneMin`) -/

/-- Comparators touched by the `+∞` trajectory starting at wire `w`. -/
def traceMax : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | c :: cs, w =>
    let i := min c.1 c.2
    let j := max c.1 c.2
    if w = i then c :: traceMax cs j
    else if w = j then c :: traceMax cs j
    else traceMax cs w

/-- Number of comparators touched by the `+∞` trajectory starting at wire `w`. -/
def traceMaxLen (net : List (Nat × Nat)) (w : Nat) : Nat :=
  (traceMax net w).length

/-- Terminal wire reached by the `+∞` trajectory starting at wire `w`. -/
def traceMaxEnd : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | c :: cs, w =>
    let i := min c.1 c.2
    let j := max c.1 c.2
    if w = i then traceMaxEnd cs j else traceMaxEnd cs w

/-- Directed terminal wire reached by `+∞` starting at wire `w`. -/
def dtraceEnd : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (a, b) :: cs, w =>
    if w = a then dtraceEnd cs b else dtraceEnd cs w

/-- Directed count of comparators touched by `+∞` starting at wire `w`. -/
def dtraceLen : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: cs, w =>
    if w = a then dtraceLen cs b + 1
    else if w = b then dtraceLen cs b + 1
    else dtraceLen cs w

/-- Delete comparators along the `+∞` trajectory in a directed network `g`,
keeping `w` fixed via transpositions. -/
def dpruneMax : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | (a, b) :: cs, w =>
    if w = a then mapNet (swapNat a b) (dpruneMax cs b)
    else if w = b then dpruneMax cs b
    else (a, b) :: dpruneMax cs w

/-- Output bijection relating `drun g` to `drun (dpruneMax g w)`. -/
def dprunePerm : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, k => k
  | (a, b) :: cs, w, k =>
    if w = a then swapNat a b (dprunePerm cs b k)
    else dprunePerm cs w k

/-- Explicit inverse of `dprunePerm`. -/
def dprunePermInv : List (Nat × Nat) → Nat → Nat → Nat
  | [], _, k => k
  | (a, b) :: cs, w, k =>
    if w = a then dprunePermInv cs b (swapNat a b k)
    else dprunePermInv cs w k

/-- Prune wire `w` by fixing it to `+∞`, deleting all comparators on its
trajectory, and standardizing the resulting `(n - 1)`-wire network. -/
def pruneMax (net : List (Nat × Nat)) (w : Nat) : List (Nat × Nat) :=
  let g := orientNet net
  let e := dtraceEnd g w
  standardize (mapNet (fun y => shiftDown e (dprunePermInv g w y)) (dpruneMax g w))

theorem dtraceEnd_orient (net : List (Nat × Nat)) (w : Nat) :
    dtraceEnd (orientNet net) w = traceMaxEnd net w := by
  induction net generalizing w with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, dtraceEnd, traceMaxEnd]
    split
    · exact ih (max c.1 c.2)
    · exact ih w

theorem dtraceLen_orient (net : List (Nat × Nat)) (w : Nat) :
    dtraceLen (orientNet net) w = traceMaxLen net w := by
  induction net generalizing w with
  | nil => rfl
  | cons c cs ih =>
    simp only [orientNet, List.map_cons, dtraceLen, traceMaxLen, traceMax]
    split
    · simp only [List.length_cons]; exact congrArg (· + 1) (ih (max c.1 c.2))
    · split
      · simp only [List.length_cons]; exact congrArg (· + 1) (ih (max c.1 c.2))
      · exact ih w

private theorem dpruneMax_length (g : List (Nat × Nat)) (w : Nat) :
    (dpruneMax g w).length + dtraceLen g w = g.length := by
  induction g generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dpruneMax, dtraceLen, List.length_cons]
    split
    · rw [mapNet_length]; have := ih b; omega
    · split
      · have := ih b; omega
      · simp only [List.length_cons]; have := ih w; omega

private theorem dpruneMax_isNetwork {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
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

private theorem dpruneMax_avoids {g : List (Nat × Nat)} (hne : ∀ c ∈ g, c.1 ≠ c.2)
    (w : Nat) : ∀ c ∈ dpruneMax g w, c.1 ≠ w ∧ c.2 ≠ w := by
  induction g generalizing w with
  | nil => intro c hc; simp [dpruneMax] at hc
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
      simp only [swapNat]
      refine ⟨?_, ?_⟩
      · by_cases ha : e.1 = w
        · simp [ha, hab.symm]
        · simp [ha, h1]
      · by_cases ha : e.2 = w
        · simp [ha, hab.symm]
        · simp [ha, h2]
    · next hwa =>
      split
      · next hwb =>
        rw [hwb]; exact ih hcs b
      · next hwb =>
        intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ⟨Ne.symm hwa, Ne.symm hwb⟩
        · exact ih hcs w d hd

private theorem dprunePerm_left_inv (g : List (Nat × Nat)) (w k : Nat) :
    dprunePermInv g w (dprunePerm g w k) = k := by
  induction g generalizing w k with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dprunePerm, dprunePermInv]
    split
    · rw [swapNat_involutive]; exact ih b k
    · exact ih w k

private theorem dprunePerm_right_inv (g : List (Nat × Nat)) (w k : Nat) :
    dprunePerm g w (dprunePermInv g w k) = k := by
  induction g generalizing w k with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dprunePerm, dprunePermInv]
    split
    · rw [ih b (swapNat a b k), swapNat_involutive]
    · exact ih w k

private theorem dprunePerm_lt {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    (w k : Nat) (hk : k < n) : dprunePerm g w k < n := by
  induction g generalizing w k with
  | nil => exact hk
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨ha, hb, _⟩, hcs⟩ := isNetwork_cons.mp hg
    simp only [dprunePerm]
    split
    · exact swapNat_lt ha hb (ih hcs b k hk)
    · exact ih hcs w k hk

private theorem dprunePermInv_lt {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    (w k : Nat) (hk : k < n) : dprunePermInv g w k < n := by
  induction g generalizing w k with
  | nil => exact hk
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨ha, hb, _⟩, hcs⟩ := isNetwork_cons.mp hg
    simp only [dprunePermInv]
    split
    · exact ih hcs b (swapNat a b k) (swapNat_lt ha hb hk)
    · exact ih hcs w k hk

private theorem dprunePerm_traceEnd (g : List (Nat × Nat)) (w : Nat) :
    dprunePerm g w (dtraceEnd g w) = w := by
  induction g generalizing w with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    simp only [dprunePerm, dtraceEnd]
    split
    · next hwa =>
      subst hwa
      rw [ih b]
      simp [swapNat]
    · exact ih w

private theorem dtraceEnd_lt {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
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

private theorem dpruneMax_drun {n : Nat} {g : List (Nat × Nat)} (hg : IsNetwork n g)
    {w : Nat} (hw : w < n) {v : Nat → Nat} (hmax : ∀ k < n, v k ≤ v w) :
    ∀ k < n, drun g v k = drun (dpruneMax g w) v (dprunePerm g w k) := by
  induction g generalizing w v with
  | nil => intro _ _; rfl
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    have ⟨⟨ha, hb, hab⟩, hcs⟩ := isNetwork_cons.mp hg
    intro k hk
    simp only [drun_cons, dpruneMax, dprunePerm]
    split
    · next hwa =>
      have hvb : v b ≤ v a := by rw [← hwa]; exact hmax b hb
      have happ : dapply v (a, b) = fun x => v (swapNat a b x) := by
        funext x
        simp only [dapply, swapNat]
        by_cases h1 : x = a
        · rw [h1]; simp; omega
        · by_cases h2 : x = b
          · have hba : b ≠ a := by rw [← h2]; exact h1
            rw [h2]; simp [hba]; omega
          · simp [h1, h2]
      have hmax' : ∀ x < n, (fun y => v (swapNat a b y)) x ≤ (fun y => v (swapNat a b y)) b := by
        intro x hx
        have hsb : swapNat a b b = a := by simp [swapNat, hab.symm]
        dsimp only
        rw [hsb, ← hwa]
        exact hmax (swapNat w b x) (swapNat_lt hw hb hx)
      rw [happ, ih hcs hb hmax' k hk]
      have hsw := drun_mapNet (P := fun _ => True) (f := swapNat a b) (g := dpruneMax cs b)
        (fun p q _ _ heq => by
          have := congrArg (swapNat a b) heq
          rwa [swapNat_involutive, swapNat_involutive] at this)
        (fun _ _ => ⟨trivial, trivial⟩) v (dprunePerm cs b k) trivial
      exact hsw.symm
    · next hwa =>
      split
      · next hwb =>
        have hva : v a ≤ v b := by rw [← hwb]; exact hmax a ha
        have happ : dapply v (a, b) = v := by
          funext x
          simp only [dapply]
          by_cases h1 : x = a
          · rw [h1]; simp; omega
          · by_cases h2 : x = b
            · have hba : b ≠ a := by rw [← h2]; exact h1
              rw [h2]; simp [hba]; omega
            · simp [h1, h2]
        rw [happ, hwb]
        exact ih hcs hb (by rw [← hwb]; exact hmax) k hk
      · next hwb =>
        have hmax' : ∀ x < n, dapply v (a, b) x ≤ dapply v (a, b) w := by
          intro x hx
          rw [dapply_other v (a, b) hwa hwb]
          simp only [dapply]
          have h1 := hmax a ha; have h2 := hmax b hb; have h3 := hmax x hx
          split
          · omega
          · split <;> omega
        rw [drun_cons]
        exact ih hcs hw hmax' k hk

private theorem dpruneMax_stepsFrom_le (g : List (Nat × Nat)) (w : Nat) (t : Nat → Nat) :
    ∀ k, stepsFrom t (dpruneMax g w) (dprunePerm g w k) ≤ stepsFrom t g k := by
  induction g generalizing w t with
  | nil => intro k; exact Nat.le_refl _
  | cons c cs ih =>
    rcases c with ⟨a, b⟩
    intro k
    simp only [dpruneMax, dprunePerm, stepsFrom_cons]
    split
    · rw [stepsFrom_mapNet_swap, swapNat_involutive]
      have hle : ∀ x, t (swapNat a b x) ≤ stepOne t (a, b) x := by
        intro x
        simp only [swapNat, stepOne]
        by_cases h1 : x = a
        · rw [h1]; simp; omega
        · by_cases h2 : x = b
          · have hba : b ≠ a := by rw [← h2]; exact h1
            rw [h2]; simp [hba]; omega
          · simp [h1, h2]
      exact Nat.le_trans (stepsFrom_mono hle _ _) (ih b (stepOne t (a, b)) k)
    · split
      · next hwb =>
        rw [hwb]
        exact Nat.le_trans (stepsFrom_mono (le_stepOne t (a, b)) _ _)
          (ih b (stepOne t (a, b)) k)
      · rw [stepsFrom_cons]
        exact ih w (stepOne t (a, b)) k

private theorem dtraceEnd_eq_last {n : Nat} {g : List (Nat × Nat)}
    (hg : IsNetwork n g) (hs : DSorts n g) {w : Nat} (hw : w < n) :
    dtraceEnd g w = n - 1 := by
  let v : Nat → Nat := fun k => if k = w then 1 else 0
  have hmax : ∀ k < n, v k ≤ v w := fun k _ => by simp only [v, ite_true]; split <;> omega
  have he_lt : dtraceEnd g w < n := dtraceEnd_lt hg hw
  have hrun := dpruneMax_drun hg hw hmax (dtraceEnd g w) he_lt
  rw [dprunePerm_traceEnd] at hrun
  have hav := dpruneMax_avoids (fun c hc => (hg c hc).2.2) w
  rw [drun_other (fun c hc => ⟨(hav c hc).1.symm, (hav c hc).2.symm⟩)] at hrun
  simp only [v, ite_true] at hrun
  have huniq : ∀ k < n, drun g v k = if n - 1 ≤ k then 1 else 0 := by
    apply sorted_bool_unique (by omega)
    · exact drun_le_one hg (fun k _ => by simp only [v]; split <;> omega)
    · exact hs v
    · rw [drun_sumRange hg, sumRange_ite_eq]; simp [hw]; omega
  have hu := huniq (dtraceEnd g w) he_lt
  rw [hrun] at hu
  by_cases hge : n - 1 ≤ dtraceEnd g w
  · omega
  · simp [hge] at hu

/-- Every `+∞` trace in an `n`-wire sorting network exits at wire `n - 1`. -/
theorem traceMaxEnd_eq_last {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) {w : Nat} (hw : w < n) :
    traceMaxEnd net w = n - 1 := by
  rw [← dtraceEnd_orient]
  apply dtraceEnd_eq_last (orientNet_isNetwork hn) _ hw
  intro v i j hij hj
  rw [drun_orientNet]
  exact hs v i j hij hj

theorem pruneMax_isNetwork {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {w : Nat} (hw : w < n) : IsNetwork (n - 1) (pruneMax net w) := by
  simp only [pruneMax]
  apply standardize_isNetwork
  let g := orientNet net
  have hg : IsNetwork n g := orientNet_isNetwork hn
  have he : dtraceEnd g w < n := dtraceEnd_lt hg hw
  have hpm : IsNetwork n (dpruneMax g w) := dpruneMax_isNetwork hg w
  have hav := dpruneMax_avoids (fun c hc => (hg c hc).2.2) w
  intro c hc
  simp only [mapNet, List.mem_map] at hc
  let ⟨d, hd, hcd⟩ := hc
  subst hcd
  have ⟨h1, h2, hne⟩ := hpm d hd
  have ⟨ha1, ha2⟩ := hav d hd
  have hp1_lt := dprunePermInv_lt hg w d.1 h1
  have hp2_lt := dprunePermInv_lt hg w d.2 h2
  have hp1_ne : dprunePermInv g w d.1 ≠ dtraceEnd g w := by
    intro heq
    have := congrArg (dprunePerm g w) heq
    rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this
    exact ha1 this
  have hp2_ne : dprunePermInv g w d.2 ≠ dtraceEnd g w := by
    intro heq
    have := congrArg (dprunePerm g w) heq
    rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this
    exact ha2 this
  refine ⟨shiftDown_lt he hp1_lt hp1_ne, shiftDown_lt he hp2_lt hp2_ne, ?_⟩
  intro heq
  have hi := shiftDown_inj hp1_ne hp2_ne heq
  have := congrArg (dprunePerm g w) hi
  rw [dprunePerm_right_inv, dprunePerm_right_inv] at this
  exact hne this

theorem pruneMax_length (net : List (Nat × Nat)) (w : Nat) :
    (pruneMax net w).length + traceMaxLen net w = net.length := by
  simp only [pruneMax, standardize_length, mapNet_length, ← dtraceLen_orient,
    dpruneMax_length, orientNet_length]

theorem pruneMax_sorts {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) {w : Nat} (hw : w < n) :
    Sorts (n - 1) (pruneMax net w) := by
  simp only [pruneMax]
  let g := orientNet net
  have hg : IsNetwork n g := orientNet_isNetwork hn
  have hds : DSorts n g := fun v i j hij hj => by rw [drun_orientNet]; exact hs v i j hij hj
  have he : dtraceEnd g w = n - 1 := dtraceEnd_eq_last hg hds hw
  have hpm_net : IsNetwork n (dpruneMax g w) := dpruneMax_isNetwork hg w
  have hav := dpruneMax_avoids (fun c hc => (hg c hc).2.2) w
  let f : Nat → Nat := fun y => shiftDown (dtraceEnd g w) (dprunePermInv g w y)
  have hmid_net : IsNetwork (n - 1) (mapNet f (dpruneMax g w)) := by
    have he_lt : dtraceEnd g w < n := by omega
    intro c hc
    simp only [mapNet, List.mem_map] at hc
    let ⟨d, hd, hcd⟩ := hc
    subst hcd
    have ⟨h1, h2, hne⟩ := hpm_net d hd
    have ⟨ha1, ha2⟩ := hav d hd
    have hp1_ne : dprunePermInv g w d.1 ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact ha1 this
    have hp2_ne : dprunePermInv g w d.2 ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact ha2 this
    refine ⟨shiftDown_lt he_lt (dprunePermInv_lt hg w d.1 h1) hp1_ne,
            shiftDown_lt he_lt (dprunePermInv_lt hg w d.2 h2) hp2_ne, ?_⟩
    intro heq
    have hi := shiftDown_inj hp1_ne hp2_ne heq
    have := congrArg (dprunePerm g w) hi
    rw [dprunePerm_right_inv, dprunePerm_right_inv] at this
    exact hne this
  apply standardize_sorts hmid_net
  intro u i j hij hj
  let M := maxRange (n - 1) u
  let v : Nat → Nat := fun y => if y = w then M else u (f y)
  have hmax : ∀ k < n, v k ≤ v w := by
    intro k hk
    simp only [v, ite_true]
    by_cases hkw : k = w
    · simp [hkw]
    · simp only [hkw, ite_false]
      have hne : dprunePermInv g w k ≠ dtraceEnd g w := by
        intro h; have := congrArg (dprunePerm g w) h
        rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact hkw this
      have hflt : f k < n - 1 := shiftDown_lt (by omega) (dprunePermInv_lt hg w k hk) hne
      exact le_maxRange u hflt
  have hfk : ∀ k < n - 1, f (dprunePerm g w k) = k := by
    intro k hk
    simp only [f, dprunePerm_left_inv, he, shiftDown, hk, ite_true]
  have hpw_ne : ∀ k < n - 1, dprunePerm g w k ≠ w := by
    intro k hk h
    have := congrArg (dprunePermInv g w) h
    rw [dprunePerm_left_inv] at this
    have h2 : dprunePermInv g w w = n - 1 := by
      rw [← he]
      have hpt := dprunePerm_traceEnd g w
      exact (congrArg (dprunePermInv g w) hpt.symm).trans (dprunePerm_left_inv g w _)
    omega
  have hinj : ∀ x y, (x < n ∧ x ≠ w) → (y < n ∧ y ≠ w) → f x = f y → x = y := by
    intro x y ⟨_, hxw⟩ ⟨_, hyw⟩ heq
    have hxn : dprunePermInv g w x ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact hxw this
    have hyn : dprunePermInv g w y ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact hyw this
    have hi := shiftDown_inj hxn hyn heq
    have := congrArg (dprunePerm g w) hi
    rwa [dprunePerm_right_inv, dprunePerm_right_inv] at this
  have hP : ∀ c ∈ dpruneMax g w, (c.1 < n ∧ c.1 ≠ w) ∧ (c.2 < n ∧ c.2 ≠ w) := fun c hc =>
    ⟨⟨(hpm_net c hc).1, (hav c hc).1⟩, ⟨(hpm_net c hc).2.1, (hav c hc).2⟩⟩
  have hsim : ∀ k < n - 1, drun (mapNet f (dpruneMax g w)) u k = drun g v k := by
    intro k hk
    have h1 := drun_mapNet hinj hP u (dprunePerm g w k)
      ⟨dprunePerm_lt hg w k (by omega), hpw_ne k hk⟩
    rw [hfk k hk] at h1
    rw [h1]
    have h2 := drun_congr (P := fun x => x < n ∧ x ≠ w) hP (u := fun x => u (f x)) (v := v)
      (fun x ⟨_, hxw⟩ => by simp [v, hxw]) (dprunePerm g w k)
      ⟨dprunePerm_lt hg w k (by omega), hpw_ne k hk⟩
    rw [h2, dpruneMax_drun hg hw hmax k (by omega)]
  rw [hsim i (by omega), hsim j hj]
  exact hds v i j hij (by omega)

theorem pruneMax_depth_le {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {w : Nat} (hw : w < n) : depth (n - 1) (pruneMax net w) ≤ depth n net := by
  simp only [pruneMax]
  let g := orientNet net
  have hg : IsNetwork n g := orientNet_isNetwork hn
  have he_lt : dtraceEnd g w < n := dtraceEnd_lt hg hw
  have hpm_net : IsNetwork n (dpruneMax g w) := dpruneMax_isNetwork hg w
  have hav := dpruneMax_avoids (fun c hc => (hg c hc).2.2) w
  let f : Nat → Nat := fun y => shiftDown (dtraceEnd g w) (dprunePermInv g w y)
  have hmid_net : IsNetwork (n - 1) (mapNet f (dpruneMax g w)) := by
    intro c hc
    simp only [mapNet, List.mem_map] at hc
    let ⟨d, hd, hcd⟩ := hc
    subst hcd
    have ⟨h1, h2, hne⟩ := hpm_net d hd
    have ⟨ha1, ha2⟩ := hav d hd
    have hp1_ne : dprunePermInv g w d.1 ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact ha1 this
    have hp2_ne : dprunePermInv g w d.2 ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact ha2 this
    refine ⟨shiftDown_lt he_lt (dprunePermInv_lt hg w d.1 h1) hp1_ne,
            shiftDown_lt he_lt (dprunePermInv_lt hg w d.2 h2) hp2_ne, ?_⟩
    intro heq
    have hi := shiftDown_inj hp1_ne hp2_ne heq
    have := congrArg (dprunePerm g w) hi
    rw [dprunePerm_right_inv, dprunePerm_right_inv] at this
    exact hne this
  refine Nat.le_trans (standardize_depth_le hmid_net) ?_
  rw [← orientNet_depth n net]
  apply depth_le_of_steps_le
  intro k hk
  let r := if k < dtraceEnd g w then k else k + 1
  have hr_lt : r < n := by simp only [r]; split <;> omega
  have hr_ne : r ≠ dtraceEnd g w := by simp only [r]; split <;> omega
  have hsr : shiftDown (dtraceEnd g w) r = k := by
    simp only [r, shiftDown]
    by_cases hlt : k < dtraceEnd g w
    · simp only [hlt, ite_true]
    · simp only [hlt, ite_false]
      have hnot : ¬(k + 1 < dtraceEnd g w) := by omega
      simp only [hnot, ite_false]; omega
  have hpr_ne : dprunePerm g w r ≠ w := by
    intro h
    have := congrArg (dprunePermInv g w) h
    rw [dprunePerm_left_inv] at this
    have h2 : dprunePermInv g w w = dtraceEnd g w :=
      (congrArg (dprunePermInv g w) (dprunePerm_traceEnd g w).symm).trans
        (dprunePerm_left_inv g w _)
    exact hr_ne (this.trans h2)
  have hfr : f (dprunePerm g w r) = k := by
    simp only [f, dprunePerm_left_inv, hsr]
  have hinj : ∀ x y, (x < n ∧ x ≠ w) → (y < n ∧ y ≠ w) → f x = f y → x = y := by
    intro x y ⟨_, hxw⟩ ⟨_, hyw⟩ heq
    have hxn : dprunePermInv g w x ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact hxw this
    have hyn : dprunePermInv g w y ≠ dtraceEnd g w := by
      intro h; have := congrArg (dprunePerm g w) h
      rw [dprunePerm_right_inv, dprunePerm_traceEnd] at this; exact hyw this
    have hi := shiftDown_inj hxn hyn heq
    have := congrArg (dprunePerm g w) hi
    rwa [dprunePerm_right_inv, dprunePerm_right_inv] at this
  have hP : ∀ c ∈ dpruneMax g w, (c.1 < n ∧ c.1 ≠ w) ∧ (c.2 < n ∧ c.2 ≠ w) := fun c hc =>
    ⟨⟨(hpm_net c hc).1, (hav c hc).1⟩, ⟨(hpm_net c hc).2.1, (hav c hc).2⟩⟩
  refine ⟨r, hr_lt, ?_⟩
  rw [steps_eq_stepsFrom, steps_eq_stepsFrom, ← hfr]
  rw [stepsFrom_mapNet hinj hP (fun _ => 0) (dprunePerm g w r)
    ⟨dprunePerm_lt hg w r hr_lt, hpr_ne⟩]
  exact dpruneMax_stepsFrom_le g w (fun _ => 0) r

/-- Number of comparators touched by the `-∞` trajectory starting at wire `w`. -/
def traceMinLen : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | c :: cs, w =>
    let i := min c.1 c.2
    let j := max c.1 c.2
    if w = j then traceMinLen cs i + 1
    else if w = i then traceMinLen cs i + 1
    else traceMinLen cs w

/-- Prune wire `w` by fixing it to `-∞`, defined via reflection symmetry. -/
def pruneMin (n : Nat) (net : List (Nat × Nat)) (w : Nat) : List (Nat × Nat) :=
  reflectNet (n - 1) (pruneMax (reflectNet n net) (n - 1 - w))

theorem traceMaxLen_reflect {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {w : Nat} (hw : w < n) :
    traceMaxLen (reflectNet n net) (n - 1 - w) = traceMinLen net w := by
  induction net generalizing w with
  | nil => rfl
  | cons c cs ih =>
    have ⟨⟨h1, h2, _⟩, hcs⟩ := isNetwork_cons.mp hn
    simp only [reflectNet, List.map_cons, traceMaxLen, traceMax, reflectComp, traceMinLen]
    have hrmin : min (n - 1 - c.2) (n - 1 - c.1) = n - 1 - max c.1 c.2 := by omega
    have hrmax : max (n - 1 - c.2) (n - 1 - c.1) = n - 1 - min c.1 c.2 := by omega
    rw [hrmin, hrmax]
    by_cases hj : w = max c.1 c.2
    · have h1' : n - 1 - w = n - 1 - max c.1 c.2 := by omega
      rw [h1', hj]
      simp only [ite_true, List.length_cons]
      exact congrArg (· + 1) (ih hcs (by omega))
    · have h1' : n - 1 - w ≠ n - 1 - max c.1 c.2 := by omega
      by_cases hi : w = min c.1 c.2
      · have h2' : n - 1 - w = n - 1 - min c.1 c.2 := by omega
        simp only [h1', hj, ite_false]
        rw [h2', hi]
        simp only [ite_true, List.length_cons]
        exact congrArg (· + 1) (ih hcs (by omega))
      · have h2' : n - 1 - w ≠ n - 1 - min c.1 c.2 := by omega
        simp only [hj, hi, h1', h2', ite_false]
        exact ih hcs hw

theorem pruneMin_isNetwork {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {w : Nat} (hw : w < n) : IsNetwork (n - 1) (pruneMin n net w) :=
  reflectNet_isNetwork (pruneMax_isNetwork (reflectNet_isNetwork hn) (by omega))

theorem pruneMin_sorts {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) {w : Nat} (hw : w < n) :
    Sorts (n - 1) (pruneMin n net w) :=
  reflectNet_sorts (pruneMax_isNetwork (reflectNet_isNetwork hn) (by omega))
    (pruneMax_sorts (reflectNet_isNetwork hn) (reflectNet_sorts hn hs) (by omega))

theorem pruneMin_length {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {w : Nat} (hw : w < n) :
    (pruneMin n net w).length + traceMinLen net w = net.length := by
  rw [pruneMin, reflectNet_length, ← traceMaxLen_reflect hn hw,
    pruneMax_length, reflectNet_length]

theorem pruneMin_depth_le {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net)
    {w : Nat} (hw : w < n) :
    depth (n - 1) (pruneMin n net w) ≤ depth n net := by
  rw [pruneMin, reflectNet_depth (pruneMax_isNetwork (reflectNet_isNetwork hn) (by omega)),
    ← reflectNet_depth hn]
  exact pruneMax_depth_le (reflectNet_isNetwork hn) (by omega)

/-! ### Monotonicity of `SizeLowerBound` and `DepthLowerBound` -/

theorem size_lower_mono_succ {n L : Nat} (h : SizeLowerBound n L) :
    SizeLowerBound (n + 1) L := by
  intro net hn hs
  have hp := h (pruneMax net 0) (pruneMax_isNetwork hn (by omega))
    (pruneMax_sorts hn hs (by omega))
  have hl := pruneMax_length net 0
  omega

theorem size_lower_mono_pred {n L : Nat} (hn : 1 ≤ n) (h : SizeLowerBound (n - 1) L) :
    SizeLowerBound n L := by
  have heq : n = (n - 1) + 1 := by omega
  rw [heq]; exact size_lower_mono_succ h

theorem size_lower_mono {n m L : Nat} (hnm : n ≤ m) (h : SizeLowerBound n L) :
    SizeLowerBound m L := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; exact h
  | succ k ih =>
    by_cases hnk : n ≤ k
    · exact size_lower_mono_succ (ih hnk)
    · have hn : n = k + 1 := by omega
      subst hn; exact h

theorem depth_lower_mono_succ {n L : Nat} (h : DepthLowerBound n L) :
    DepthLowerBound (n + 1) L := by
  intro net hn hs
  have hp := h (pruneMax net 0) (pruneMax_isNetwork hn (by omega))
    (pruneMax_sorts hn hs (by omega))
  have hd := pruneMax_depth_le hn (w := 0) (by omega)
  exact Nat.le_trans hp hd

theorem depth_lower_mono_pred {n L : Nat} (hn : 1 ≤ n) (h : DepthLowerBound (n - 1) L) :
    DepthLowerBound n L := by
  have heq : n = (n - 1) + 1 := by omega
  rw [heq]; exact depth_lower_mono_succ h

theorem depth_lower_mono {n m L : Nat} (hnm : n ≤ m) (h : DepthLowerBound n L) :
    DepthLowerBound m L := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; exact h
  | succ k ih =>
    by_cases hnk : n ≤ k
    · exact depth_lower_mono_succ (ih hnk)
    · have hn : n = k + 1 := by omega
      subst hn; exact h

/-! ### Van Voorhis / Knuth 1-value inequality via Kraft weights -/

/-- Scaled integer Kraft weight of wire `w` relative to target exit `target`. -/
def kraftWeight (d target : Nat) (net : List (Nat × Nat)) (w : Nat) : Nat :=
  if traceMaxEnd net w = target then 2 ^ (d - traceMaxLen net w) else 0

theorem traceMaxLen_le_length (net : List (Nat × Nat)) (w : Nat) :
    traceMaxLen net w ≤ net.length := by
  have := pruneMax_length net w; omega

/-- Integer Kraft invariant: `∑_{w < n} kraftWeight d target net w ≤ 2 ^ d`
whenever `net.length ≤ d`. -/
theorem kraft_sum_le {n target : Nat} (ht : target < n) :
    ∀ (net : List (Nat × Nat)), IsNetwork n net →
      ∀ d, net.length ≤ d → sumRange n (kraftWeight d target net) ≤ 2 ^ d := by
  intro net
  induction net with
  | nil =>
    intro _ d _
    have hc : sumRange n (kraftWeight d target []) =
        sumRange n (fun w => if w = target then 2 ^ d else 0) :=
      sumRange_congr (fun w _ => by rfl)
    rw [hc, sumRange_ite_eq]; simp [ht]
  | cons c cs ih =>
    intro hn d hd
    have ⟨⟨h1, h2, hne⟩, hcs⟩ := isNetwork_cons.mp hn
    simp only [List.length_cons] at hd
    let i := min c.1 c.2
    let j := max c.1 c.2
    have hi : i < n := by omega
    have hj : j < n := by omega
    have hij : i ≠ j := by omega
    have hstep : sumRange n (kraftWeight d target (c :: cs)) ≤
        sumRange n (kraftWeight d target cs) := by
      apply sumRange_le_of_update_two hi hj hij
      · intro w _ hwi hwj
        simp only [kraftWeight, traceMaxEnd, traceMaxLen, traceMax, i, j] at hwi hwj ⊢
        simp [hwi, hwj]
      · simp only [kraftWeight, traceMaxEnd, traceMaxLen, traceMax]
        have hji : j ≠ i := hij.symm
        simp only [show min c.1 c.2 = i from rfl, show max c.1 c.2 = j from rfl,
          ite_true, hji, ite_false, List.length_cons]
        by_cases hreach : traceMaxEnd cs j = target
        · simp only [hreach, ite_true]
          have hlen := traceMaxLen_le_length cs j
          change 2 ^ (d - (traceMaxLen cs j + 1)) + 2 ^ (d - (traceMaxLen cs j + 1)) ≤
            (if traceMaxEnd cs i = target then 2 ^ (d - traceMaxLen cs i) else 0) +
              2 ^ (d - traceMaxLen cs j)
          have hexp : d - traceMaxLen cs j = (d - (traceMaxLen cs j + 1)) + 1 := by omega
          rw [hexp, Nat.pow_succ]
          omega
        · simp [hreach]
    exact Nat.le_trans hstep (ih hcs d (by omega))

theorem le_two_pow_of_traceMaxLen_le {n k : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hpos : 1 ≤ n)
    (hk : ∀ w < n, traceMaxLen net w ≤ k) : n ≤ 2 ^ k := by
  let D := max net.length k
  have hD_net : net.length ≤ D := Nat.le_max_left _ _
  have hD_k : k ≤ D := Nat.le_max_right _ _
  have hlow : n * 2 ^ (D - k) ≤ sumRange n (kraftWeight D (n - 1) net) := by
    rw [← sumRange_const]
    apply sumRange_le_sumRange
    intro w hw
    simp only [kraftWeight, traceMaxEnd_eq_last hn hs hw, ite_true]
    exact Nat.pow_le_pow_right (by omega) (by have := hk w hw; omega)
  have hhigh := kraft_sum_le (target := n - 1) (by omega) net hn D hD_net
  have hsplit : 2 ^ D = 2 ^ k * 2 ^ (D - k) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hD_k]
  have hmul : n * 2 ^ (D - k) ≤ 2 ^ k * 2 ^ (D - k) := by omega
  have hpow_pos : 0 < 2 ^ (D - k) := Nat.two_pow_pos (D - k)
  exact Nat.le_of_mul_le_mul_right hmul hpow_pos

theorem exists_traceMaxLen_pow_ge {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) (hs : Sorts n net) (hpos : 1 ≤ n) :
    ∃ w < n, n ≤ 2 ^ traceMaxLen net w := by
  let ⟨w, hw, heq⟩ := exists_eq_maxRange hpos (traceMaxLen net)
  refine ⟨w, hw, ?_⟩
  rw [heq]
  exact le_two_pow_of_traceMaxLen_le hn hs hpos (fun u hu => le_maxRange (traceMaxLen net) hu)

/-- Van Voorhis / Knuth 1-value step: `S(n + 1) ≥ S(n) + k + 1` whenever `2 ^ k < n + 1`
(i.e. `S(n + 1) ≥ S(n) + ⌈log₂(n + 1)⌉`). -/
theorem size_lower_step {n L k : Nat} (h : SizeLowerBound n L) (hk : 2 ^ k < n + 1) :
    SizeLowerBound (n + 1) (L + k + 1) := by
  intro net hn hs
  let ⟨w, hw, hpow⟩ := exists_traceMaxLen_pow_ge hn hs (by omega)
  have htgt : k < traceMaxLen net w := by
    by_cases hle : traceMaxLen net w ≤ k
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hle
      omega
    · omega
  have hp := h (pruneMax net w) (pruneMax_isNetwork hn hw) (pruneMax_sorts hn hs hw)
  have hl := pruneMax_length net w
  omega

private theorem traceMaxLen_le_stepsFrom (net : List (Nat × Nat)) (t : Nat → Nat) (w : Nat) :
    t w + traceMaxLen net w ≤ stepsFrom t net (traceMaxEnd net w) := by
  induction net generalizing t w with
  | nil => simp [traceMaxLen, traceMax, traceMaxEnd]
  | cons c cs ih =>
    simp only [traceMaxLen, traceMax, traceMaxEnd, stepsFrom_cons]
    let i := min c.1 c.2
    let j := max c.1 c.2
    have hsj_i : t i + 1 ≤ stepOne t c j := by
      simp only [stepOne, i, j]
      rcases Nat.le_total c.1 c.2 with h | h
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]; simp; omega
      · rw [Nat.min_eq_right h, Nat.max_eq_left h]; simp; omega
    have hsj_j : t j + 1 ≤ stepOne t c j := by
      simp only [stepOne, j]
      rcases Nat.le_total c.1 c.2 with h | h
      · rw [Nat.max_eq_right h]; simp; omega
      · rw [Nat.max_eq_left h]; simp; omega
    by_cases hwi : w = i
    · rw [hwi]
      simp only [show min c.1 c.2 = i from rfl, show max c.1 c.2 = j from rfl,
        ite_true, List.length_cons]
      have hih := ih (stepOne t c) j
      change t i + (traceMaxLen cs j + 1) ≤ _
      omega
    · by_cases hwj : w = j
      · have hne : j ≠ i := by rw [← hwj]; exact hwi
        rw [hwj]
        simp only [show min c.1 c.2 = i from rfl, show max c.1 c.2 = j from rfl,
          hne, ite_false, ite_true, List.length_cons]
        have hih := ih (stepOne t c) j
        change t j + (traceMaxLen cs j + 1) ≤ _
        omega
      · simp only [show min c.1 c.2 = i from rfl, show max c.1 c.2 = j from rfl,
          hwi, hwj, ite_false]
        have hih := ih (stepOne t c) w
        have hle := le_stepOne t c w
        change t w + traceMaxLen cs w ≤ _
        omega

/-- Information-theoretic depth bound: `D(n) ≥ k + 1` whenever `2 ^ k < n`
(i.e. `D(n) ≥ ⌈log₂ n⌉`). -/
theorem depth_lower_of_two_pow_lt {n k : Nat} (hk : 2 ^ k < n) :
    DepthLowerBound n (k + 1) := by
  intro net hn hs
  have hpos : 1 ≤ n := by have := Nat.two_pow_pos k; omega
  let ⟨w, hw, hpow⟩ := exists_traceMaxLen_pow_ge hn hs hpos
  have htgt : k < traceMaxLen net w := by
    by_cases hle : traceMaxLen net w ≤ k
    · have := Nat.pow_le_pow_right (n := 2) (by omega) hle; omega
    · omega
  have hst := traceMaxLen_le_stepsFrom net (fun _ => 0) w
  rw [traceMaxEnd_eq_last hn hs hw] at hst
  have hd := steps_le_depth (n := n) net (k := n - 1) (by omega)
  rw [steps_eq_stepsFrom] at hd
  omega

/-! ### Layer-capacity inequality -/

/-- Annotate each comparator in `net` with its execution step `s ≥ 1`. -/
def annotateSteps (t : Nat → Nat) : List (Nat × Nat) → List (Nat × Nat × Nat)
  | [] => []
  | c :: cs => (max (t c.1) (t c.2) + 1, c) :: annotateSteps (stepOne t c) cs

private theorem annotateSteps_length (t : Nat → Nat) (net : List (Nat × Nat)) :
    (annotateSteps t net).length = net.length := by
  induction net generalizing t with
  | nil => rfl
  | cons c cs ih => simp [annotateSteps, ih]

private theorem annotateSteps_bounds (t : Nat → Nat) (net : List (Nat × Nat)) :
    ∀ e ∈ annotateSteps t net,
      1 ≤ e.1 ∧ t e.2.1 < e.1 ∧ t e.2.2 < e.1 ∧
        e.1 ≤ stepsFrom t net e.2.1 ∧ e.1 ≤ stepsFrom t net e.2.2 := by
  induction net generalizing t with
  | nil => intro e he; simp [annotateSteps] at he
  | cons c cs ih =>
    intro e he
    simp only [annotateSteps, List.mem_cons] at he
    rcases he with rfl | he
    · dsimp only
      refine ⟨by omega, by omega, by omega, ?_, ?_⟩
      · have h1 : max (t c.1) (t c.2) + 1 = stepOne t c c.1 := by simp [stepOne]
        rw [stepsFrom_cons, h1]; exact le_stepsFrom _ _ _
      · have h2 : max (t c.1) (t c.2) + 1 = stepOne t c c.2 := by simp [stepOne]
        rw [stepsFrom_cons, h2]; exact le_stepsFrom _ _ _
    · have ⟨h1, h2, h3, h4, h5⟩ := ih (stepOne t c) e he
      have hl1 := le_stepOne t c e.2.1
      have hl2 := le_stepOne t c e.2.2
      exact ⟨h1, by omega, by omega, h4, h5⟩

private theorem annotateSteps_isNetwork {n : Nat} (t : Nat → Nat)
    {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    ∀ e ∈ annotateSteps t net, e.2.1 < n ∧ e.2.2 < n ∧ e.2.1 ≠ e.2.2 := by
  induction net generalizing t with
  | nil => intro e he; simp [annotateSteps] at he
  | cons c cs ih =>
    have ⟨hc, hcs⟩ := isNetwork_cons.mp hn
    intro e he
    simp only [annotateSteps, List.mem_cons] at he
    rcases he with rfl | he
    · exact hc
    · exact ih (stepOne t c) hcs e he

private theorem annotateSteps_layer_pairwise (s : Nat) (t : Nat → Nat)
    (net : List (Nat × Nat)) :
    PairwiseDisjoint (((annotateSteps t net).filter (fun e => e.1 == s)).map Prod.snd) := by
  induction net generalizing t with
  | nil => simp [annotateSteps, PairwiseDisjoint]
  | cons c cs ih =>
    simp only [annotateSteps, List.filter_cons]
    by_cases heq : max (t c.1) (t c.2) + 1 = s
    · simp only [heq, beq_self_eq_true, ite_true, List.map_cons]
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih (stepOne t c)⟩
      intro d hd
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hd
      let ⟨e, ⟨he_mem, he_s⟩, hed⟩ := hd
      subst hed
      have ⟨_, hlt1, hlt2, _, _⟩ := annotateSteps_bounds (stepOne t c) cs e he_mem
      have hs1 : stepOne t c c.1 = s := by simp [stepOne, heq]
      have hs2 : stepOne t c c.2 = s := by simp [stepOne, heq]
      rw [he_s] at hlt1 hlt2
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; rw [← h, hs1] at hlt1; omega
      · intro h; rw [← h, hs1] at hlt2; omega
      · intro h; rw [← h, hs2] at hlt1; omega
      · intro h; rw [← h, hs2] at hlt2; omega
    · have hbf : (max (t c.1) (t c.2) + 1 == s) = false := beq_false_of_ne heq
      simp only [hbf, Bool.false_eq_true, ite_false]
      exact ih (stepOne t c)

private theorem nodup_length_le_of_lt : ∀ (n : Nat) (xs : List Nat),
    xs.Nodup → (∀ x ∈ xs, x < n) → xs.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro xs _ hlt
    cases xs with
    | nil => exact Nat.le_refl 0
    | cons x _ => have := hlt x (by simp); omega
  | succ k ih =>
    intro xs hnd hlt
    have her : (xs.erase k).length ≤ k := by
      apply ih (xs.erase k) (hnd.erase k)
      intro x hx
      have hmem := List.mem_of_mem_erase hx
      have hne : x ≠ k := by
        intro heq; subst heq
        exact (List.Nodup.not_mem_erase hnd) hx
      have := hlt x hmem
      omega
    by_cases hk : k ∈ xs
    · have hlen := List.length_erase_of_mem hk
      omega
    · have hlen : xs.erase k = xs := List.erase_of_not_mem hk
      rw [hlen] at her; omega

private theorem pairwiseDisjoint_two_mul_le {n : Nat} {L : List (Nat × Nat)}
    (hn : IsNetwork n L) (hd : PairwiseDisjoint L) : 2 * L.length ≤ n := by
  let wires := L.flatMap fun c => [c.1, c.2]
  have hlen : wires.length = 2 * L.length := by
    simp only [wires]
    induction L with
    | nil => simp
    | cons c cs ih =>
      have hflat : ∀ (M : List (Nat × Nat)), (M.flatMap fun c => [c.1, c.2]).length = 2 * M.length := by
        intro M
        induction M with
        | nil => simp
        | cons _ cs ihm =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ihm ⊢
          omega
      exact hflat (c :: cs)
  have hnd : wires.Nodup := by
    simp only [wires]
    have hnd_gen : ∀ (M : List (Nat × Nat)), IsNetwork n M → PairwiseDisjoint M →
        (M.flatMap fun c => [c.1, c.2]).Nodup := by
      intro M
      induction M with
      | nil => intro _ _; simp
      | cons c cs ih =>
        intro hM hMd
        rcases List.pairwise_cons.mp hMd with ⟨hhead, htail⟩
        have ⟨hc, hcs⟩ := isNetwork_cons.mp hM
        simp only [List.flatMap_cons, List.cons_append, List.nil_append]
        apply List.nodup_cons.mpr
        refine ⟨?_, List.nodup_cons.mpr ⟨?_, ih hcs htail⟩⟩
        · simp only [List.mem_cons, List.mem_flatMap, not_or]
          refine ⟨hc.2.2, ?_⟩
          rintro ⟨d, hd_mem, hdm⟩
          have hcd := hhead d hd_mem
          simp only [List.not_mem_nil, or_false] at hdm
          rcases hdm with h | h
          · exact hcd.1 h
          · exact hcd.2.1 h
        · simp only [List.mem_flatMap]
          rintro ⟨d, hd_mem, hdm⟩
          have hcd := hhead d hd_mem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
          rcases hdm with h | h
          · exact hcd.2.2.1 h
          · exact hcd.2.2.2 h
    exact hnd_gen L hn hd
  have hlt : ∀ x ∈ wires, x < n := by
    intro x hx
    simp only [wires, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    let ⟨c, hc, hxc⟩ := hx
    have ⟨h1, h2, _⟩ := hn c hc
    rcases hxc with rfl | rfl <;> assumption
  have := nodup_length_le_of_lt n wires hnd hlt
  omega

private theorem length_le_sum_filter {α : Type} (key : α → Nat) :
    ∀ (d : Nat) (xs : List α), (∀ x ∈ xs, key x < d) →
      xs.length = sumRange d (fun s => (xs.filter (fun x => key x == s)).length) := by
  intro d
  induction d with
  | zero =>
    intro xs hlt
    cases xs with
    | nil => rfl
    | cons x _ => have := hlt x (by simp); omega
  | succ k ih =>
    intro xs hlt
    simp only [sumRange]
    let xs' := xs.filter (fun x => key x != k)
    have hlt' : ∀ x ∈ xs', key x < k := by
      intro x hx
      simp only [xs', List.mem_filter, bne_iff_ne] at hx
      have := hlt x hx.1; omega
    have hpart : xs.length = xs'.length + (xs.filter (fun x => key x == k)).length := by
      have hgen : ∀ (zs : List α),
          zs.length = (zs.filter (fun x => key x != k)).length +
            (zs.filter (fun x => key x == k)).length := by
        intro zs
        induction zs with
        | nil => simp
        | cons x zs ihl =>
          simp only [List.filter_cons, List.length_cons]
          by_cases h : key x = k <;> simp [h] <;> omega
      exact hgen xs
    have hfilt : ∀ s < k,
        xs'.filter (fun x => key x == s) = xs.filter (fun x => key x == s) := by
      intro s hs
      simp only [xs', List.filter_filter]
      congr 1; funext x
      by_cases h1 : key x = s
      · simp [h1, show s ≠ k by omega]
      · simp [h1]
    rw [hpart, ih xs' hlt']
    congr 1
    exact sumRange_congr (fun s hs => congrArg List.length (hfilt s hs))

/-- Sharp layer-capacity inequality: `net.length ≤ (n / 2) * depth n net`. -/
theorem size_le_div_two_mul_depth {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    net.length ≤ (n / 2) * depth n net := by
  let ann := annotateSteps (fun _ => 0) net
  let d := depth n net
  have hlen : net.length = ann.length := (annotateSteps_length _ _).symm
  have hlt : ∀ e ∈ ann, e.1 - 1 < d := by
    intro e he
    have ⟨hge, _, _, hs1, _⟩ := annotateSteps_bounds (fun _ => 0) net e he
    have ⟨he1, _, _⟩ := annotateSteps_isNetwork (fun _ => 0) hn e he
    have hd := steps_le_depth (n := n) net he1
    rw [steps_eq_stepsFrom] at hd
    omega
  rw [hlen, length_le_sum_filter (fun e => e.1 - 1) d ann hlt]
  rw [Nat.mul_comm, ← sumRange_const]
  apply sumRange_le_sumRange
  intro s _
  have hfilt : ann.filter (fun e => e.1 - 1 == s) = ann.filter (fun e => e.1 == s + 1) := by
    have hall : ∀ e ∈ ann, 1 ≤ e.1 := fun e he =>
      (annotateSteps_bounds (fun _ => 0) net e he).1
    have hfg : ∀ (zs : List (Nat × Nat × Nat)), (∀ e ∈ zs, 1 ≤ e.1) →
        zs.filter (fun e => e.1 - 1 == s) = zs.filter (fun e => e.1 == s + 1) := by
      intro zs
      induction zs with
      | nil => intro _; rfl
      | cons e es ih =>
        intro hz
        have he1 := hz e (by simp)
        have hres := ih (fun x hx => hz x (by simp [hx]))
        simp only [List.filter_cons]
        have hiff : (e.1 - 1 == s) = (e.1 == s + 1) := by
          by_cases h : e.1 = s + 1
          · simp [h]
          · have h' : e.1 - 1 ≠ s := by omega
            simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
        rw [hiff, hres]
    exact hfg ann hall
  rw [hfilt]
  let layer := (ann.filter (fun e => e.1 == s + 1)).map Prod.snd
  have hl_len : (ann.filter (fun e => e.1 == s + 1)).length = layer.length := by simp [layer]
  have hl_net : IsNetwork n layer := by
    intro c hc
    simp only [layer, List.mem_map, List.mem_filter] at hc
    let ⟨e, ⟨he, _⟩, hec⟩ := hc
    subst hec
    exact annotateSteps_isNetwork (fun _ => 0) hn e he
  have hl_disj : PairwiseDisjoint layer := annotateSteps_layer_pairwise (s + 1) (fun _ => 0) net
  have h2 := pairwiseDisjoint_two_mul_le hl_net hl_disj
  omega

/-- Layer-capacity inequality: `2 * net.length ≤ n * depth n net`. -/
theorem size_le_half_mul_depth {n : Nat} {net : List (Nat × Nat)} (hn : IsNetwork n net) :
    2 * net.length ≤ n * depth n net := by
  have h := size_le_div_two_mul_depth hn
  have h1 : 2 * net.length ≤ 2 * ((n / 2) * depth n net) := Nat.mul_le_mul_left 2 h
  have h2 : 2 * (n / 2) ≤ n := by omega
  have h3 : 2 * (n / 2) * depth n net ≤ n * depth n net := Nat.mul_le_mul_right _ h2
  rw [Nat.mul_assoc] at h3
  exact Nat.le_trans h1 h3

/-- Depth lower bound implied by a size lower bound via layer capacity. -/
theorem depth_lower_of_size_lower {n L d : Nat} (hs : SizeLowerBound n L)
    (hcap : (n / 2) * d < L) : DepthLowerBound n (d + 1) := by
  intro net hn hsort
  have h1 := hs net hn hsort
  have h2 := size_le_div_two_mul_depth hn
  by_cases hle : depth n net ≤ d
  · have h3 := Nat.mul_le_mul_left (n / 2) hle
    omega
  · omega

/-! ### Exact small optimal bounds (`n = 1, 2, 3, 4`) -/

theorem size_lower_1 : SizeLowerBound 1 0 := fun _ _ _ => Nat.zero_le _

theorem depth_lower_1 : DepthLowerBound 1 0 := fun _ _ _ => Nat.zero_le _

theorem size_lower_2 : SizeLowerBound 2 1 :=
  size_lower_step size_lower_1 (k := 0) (by decide)

theorem depth_lower_2 : DepthLowerBound 2 1 :=
  depth_lower_of_size_lower size_lower_2 (d := 0) (by omega)

theorem size_lower_3 : SizeLowerBound 3 3 :=
  size_lower_step size_lower_2 (k := 1) (by decide)

theorem depth_lower_3 : DepthLowerBound 3 3 :=
  depth_lower_of_size_lower size_lower_3 (d := 2) (by omega)

theorem size_lower_4 : SizeLowerBound 4 5 :=
  size_lower_step size_lower_3 (k := 1) (by decide)

theorem depth_lower_4 : DepthLowerBound 4 3 :=
  depth_lower_of_size_lower size_lower_4 (d := 2) (by omega)

theorem size_lower_5 : SizeLowerBound 5 8 :=
  size_lower_step size_lower_4 (k := 2) (by decide)

theorem depth_lower_5 : DepthLowerBound 5 4 :=
  depth_lower_of_size_lower size_lower_5 (d := 3) (by omega)

private theorem sorts_of_all_masks_le {n : Nat} {net : List (Nat × Nat)}
    (hn : IsNetwork n net) :
    ∀ (m : Nat), (∀ k, k < m → isSortedBits n (runBits net k) = true) →
      m = 2 ^ n → Sorts n net := by
  intro m hall hm
  rw [sorts_iff_runBits hn, ← hm]
  exact hall

/-- Small helper checking `0, …, k - 1` bitmasks (used here for `n ≤ 4`). -/
private def checkMasksSmall (n : Nat) (net : List (Nat × Nat)) : Nat → Bool
  | 0 => true
  | k + 1 => isSortedBits n (runBits net k) && checkMasksSmall n net k

private theorem checkMasksSmall_sound (n : Nat) (net : List (Nat × Nat)) :
    ∀ k, checkMasksSmall n net k = true → ∀ m, m < k → isSortedBits n (runBits net m) = true := by
  intro k
  induction k with
  | zero => intro _ _ hm; omega
  | succ r ih =>
    intro h m hm
    simp only [checkMasksSmall, Bool.and_eq_true] at h
    by_cases hmr : m = r
    · subst hmr; exact h.1
    · exact ih h.2 m (by omega)

theorem size_upper_1 : SizeUpperBound 1 0 :=
  ⟨[], isNetwork_nil 1,
    fun v i j hij hj => by
      have hi : i = j := by omega
      subst hi
      exact Nat.le_refl _,
    by decide⟩

theorem depth_upper_1 : DepthUpperBound 1 0 :=
  ⟨[], isNetwork_nil 1,
    fun v i j hij hj => by
      have hi : i = j := by omega
      subst hi
      exact Nat.le_refl _,
    by decide⟩

private theorem net2Opt_isNetwork : IsNetwork 2 [(0, 1)] := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc; omega

theorem size_upper_2 : SizeUpperBound 2 1 :=
  ⟨[(0, 1)], net2Opt_isNetwork,
    (sorts_iff_runBits net2Opt_isNetwork).mpr (checkMasksSmall_sound 2 [(0, 1)] 4 (by decide)),
    by decide⟩

theorem depth_upper_2 : DepthUpperBound 2 1 :=
  ⟨[(0, 1)], net2Opt_isNetwork,
    (sorts_iff_runBits net2Opt_isNetwork).mpr (checkMasksSmall_sound 2 [(0, 1)] 4 (by decide)),
    by decide⟩

private def net3Opt : List (Nat × Nat) := [(0, 1), (1, 2), (0, 1)]
private def net4Opt : List (Nat × Nat) := [(0, 2), (1, 3), (0, 1), (2, 3), (1, 2)]

private theorem net3Opt_isNetwork : IsNetwork 3 net3Opt := by
  intro c hc; simp only [net3Opt, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> omega

private theorem net4Opt_isNetwork : IsNetwork 4 net4Opt := by
  intro c hc; simp only [net4Opt, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> omega

theorem size_upper_3 : SizeUpperBound 3 3 :=
  ⟨net3Opt, net3Opt_isNetwork,
    (sorts_iff_runBits net3Opt_isNetwork).mpr (checkMasksSmall_sound 3 net3Opt 8 (by decide)),
    by decide⟩

theorem depth_upper_3 : DepthUpperBound 3 3 :=
  ⟨net3Opt, net3Opt_isNetwork,
    (sorts_iff_runBits net3Opt_isNetwork).mpr (checkMasksSmall_sound 3 net3Opt 8 (by decide)),
    by decide⟩

theorem size_upper_4 : SizeUpperBound 4 5 :=
  ⟨net4Opt, net4Opt_isNetwork,
    (sorts_iff_runBits net4Opt_isNetwork).mpr (checkMasksSmall_sound 4 net4Opt 16 (by decide)),
    by decide⟩

theorem depth_upper_4 : DepthUpperBound 4 3 :=
  ⟨net4Opt, net4Opt_isNetwork,
    (sorts_iff_runBits net4Opt_isNetwork).mpr (checkMasksSmall_sound 4 net4Opt 16 (by decide)),
    by decide⟩

/-- Combined exact optimality statements for `n = 1, 2, 3, 4`. -/
theorem exact_small_bounds :
    (SizeLowerBound 1 0 ∧ SizeUpperBound 1 0) ∧
    (SizeLowerBound 2 1 ∧ SizeUpperBound 2 1) ∧
    (SizeLowerBound 3 3 ∧ SizeUpperBound 3 3) ∧
    (SizeLowerBound 4 5 ∧ SizeUpperBound 4 5) ∧
    (DepthLowerBound 1 0 ∧ DepthUpperBound 1 0) ∧
    (DepthLowerBound 2 1 ∧ DepthUpperBound 2 1) ∧
    (DepthLowerBound 3 3 ∧ DepthUpperBound 3 3) ∧
    (DepthLowerBound 4 3 ∧ DepthUpperBound 4 3) :=
  ⟨⟨size_lower_1, size_upper_1⟩, ⟨size_lower_2, size_upper_2⟩,
   ⟨size_lower_3, size_upper_3⟩, ⟨size_lower_4, size_upper_4⟩,
   ⟨depth_lower_1, depth_upper_1⟩, ⟨depth_lower_2, depth_upper_2⟩,
   ⟨depth_lower_3, depth_upper_3⟩, ⟨depth_lower_4, depth_upper_4⟩⟩

/-! ### Transitive conditional lifting theorems -/

/-- Repeated Van Voorhis step when `2 ^ k < n + 1`:
`S(n) ≥ L → S(m) ≥ L + (k + 1) * (m - n)` for all `m ≥ n`. -/
theorem size_lower_lift_const {n L k : Nat} (h : SizeLowerBound n L)
    (hk : 2 ^ k < n + 1) : ∀ {m : Nat}, n ≤ m → SizeLowerBound m (L + (k + 1) * (m - n)) := by
  intro m hnm
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; simpa using h
  | succ r ih =>
    by_cases hnr : n ≤ r
    · have hstep := size_lower_step (ih hnr) (k := k) (by omega)
      have heq : L + (k + 1) * (r - n) + k + 1 = L + (k + 1) * (r + 1 - n) := by
        have hsub : r + 1 - n = (r - n) + 1 := by omega
        rw [hsub, Nat.mul_succ]; omega
      rwa [heq] at hstep
    · have hn : n = r + 1 := by omega
      subst hn; simpa using h

/-- Lifting from `S(12) ≥ 39` gives `S(m) ≥ 39 + 4 * (m - 12)` for all `m ≥ 12`. -/
theorem size_lower_of_12_ge (h12 : SizeLowerBound 12 39) {m : Nat} (hm : 12 ≤ m) :
    SizeLowerBound m (39 + 4 * (m - 12)) :=
  size_lower_lift_const h12 (k := 3) (by decide) hm

theorem size_lower_13_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 13 43 :=
  size_lower_of_12_ge h12 (m := 13) (by omega)

theorem size_lower_14_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 14 47 :=
  size_lower_of_12_ge h12 (m := 14) (by omega)

theorem size_lower_15_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 15 51 :=
  size_lower_of_12_ge h12 (m := 15) (by omega)

theorem size_lower_16_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 16 55 :=
  size_lower_of_12_ge h12 (m := 16) (by omega)

/-- Lifting from `S(12) ≥ 39` gives `S(m) ≥ 55 + 5 * (m - 16)` for all `m ≥ 16`. -/
theorem size_lower_of_12_ge_16 (h12 : SizeLowerBound 12 39) {m : Nat} (hm : 16 ≤ m) :
    SizeLowerBound m (55 + 5 * (m - 16)) :=
  size_lower_lift_const (size_lower_16_of_12 h12) (k := 4) (by decide) hm

theorem size_lower_17_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 17 60 :=
  size_lower_of_12_ge_16 h12 (m := 17) (by omega)

theorem size_lower_18_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 18 65 :=
  size_lower_of_12_ge_16 h12 (m := 18) (by omega)

theorem size_lower_19_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 19 70 :=
  size_lower_of_12_ge_16 h12 (m := 19) (by omega)

theorem size_lower_20_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 20 75 :=
  size_lower_of_12_ge_16 h12 (m := 20) (by omega)

theorem size_lower_21_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 21 80 :=
  size_lower_of_12_ge_16 h12 (m := 21) (by omega)

theorem size_lower_22_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 22 85 :=
  size_lower_of_12_ge_16 h12 (m := 22) (by omega)

theorem size_lower_23_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 23 90 :=
  size_lower_of_12_ge_16 h12 (m := 23) (by omega)

theorem size_lower_24_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 24 95 :=
  size_lower_of_12_ge_16 h12 (m := 24) (by omega)

theorem size_lower_25_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 25 100 :=
  size_lower_of_12_ge_16 h12 (m := 25) (by omega)

theorem size_lower_26_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 26 105 :=
  size_lower_of_12_ge_16 h12 (m := 26) (by omega)

theorem size_lower_27_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 27 110 :=
  size_lower_of_12_ge_16 h12 (m := 27) (by omega)

theorem size_lower_28_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 28 115 :=
  size_lower_of_12_ge_16 h12 (m := 28) (by omega)

theorem size_lower_29_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 29 120 :=
  size_lower_of_12_ge_16 h12 (m := 29) (by omega)

theorem size_lower_30_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 30 125 :=
  size_lower_of_12_ge_16 h12 (m := 30) (by omega)

theorem size_lower_31_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 31 130 :=
  size_lower_of_12_ge_16 h12 (m := 31) (by omega)

theorem size_lower_32_of_12 (h12 : SizeLowerBound 12 39) : SizeLowerBound 32 135 :=
  size_lower_of_12_ge_16 h12 (m := 32) (by omega)

/-- Lifting from `S(16) ≥ 60` gives `S(m) ≥ 60 + 5 * (m - 16)` for all `m ≥ 16`. -/
theorem size_lower_of_16_ge (h16 : SizeLowerBound 16 60) {m : Nat} (hm : 16 ≤ m) :
    SizeLowerBound m (60 + 5 * (m - 16)) :=
  size_lower_lift_const h16 (k := 4) (by decide) hm

theorem size_lower_17_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 17 65 :=
  size_lower_of_16_ge h16 (m := 17) (by omega)

theorem size_lower_18_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 18 70 :=
  size_lower_of_16_ge h16 (m := 18) (by omega)

theorem size_lower_19_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 19 75 :=
  size_lower_of_16_ge h16 (m := 19) (by omega)

theorem size_lower_20_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 20 80 :=
  size_lower_of_16_ge h16 (m := 20) (by omega)

theorem size_lower_21_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 21 85 :=
  size_lower_of_16_ge h16 (m := 21) (by omega)

theorem size_lower_22_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 22 90 :=
  size_lower_of_16_ge h16 (m := 22) (by omega)

theorem size_lower_23_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 23 95 :=
  size_lower_of_16_ge h16 (m := 23) (by omega)

theorem size_lower_24_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 24 100 :=
  size_lower_of_16_ge h16 (m := 24) (by omega)

theorem size_lower_25_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 25 105 :=
  size_lower_of_16_ge h16 (m := 25) (by omega)

theorem size_lower_26_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 26 110 :=
  size_lower_of_16_ge h16 (m := 26) (by omega)

theorem size_lower_27_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 27 115 :=
  size_lower_of_16_ge h16 (m := 27) (by omega)

theorem size_lower_28_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 28 120 :=
  size_lower_of_16_ge h16 (m := 28) (by omega)

theorem size_lower_29_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 29 125 :=
  size_lower_of_16_ge h16 (m := 29) (by omega)

theorem size_lower_30_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 30 130 :=
  size_lower_of_16_ge h16 (m := 30) (by omega)

theorem size_lower_31_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 31 135 :=
  size_lower_of_16_ge h16 (m := 31) (by omega)

theorem size_lower_32_of_16 (h16 : SizeLowerBound 16 60) : SizeLowerBound 32 140 :=
  size_lower_of_16_ge h16 (m := 32) (by omega)

end LeapsInBounds.SortingNetwork
