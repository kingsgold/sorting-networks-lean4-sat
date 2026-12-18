import SortNet.CodishSoundness

/-!
# Round 7: Interleaved Symmetric Stacking & Soft-Depth-Tunneling Soundness

Pure Lean 4 Core formalization (zero Mathlib, zero extra axioms) certifying:
1. **Interleaved reflection-symmetric stacking (`interleavedSym m A`)**: embeds `A` on even
   wires `2k` and `reflectNet m A` on odd wires `2k + 1` in `2m` wires. Unlike Wang (2025)'s
   outer/inner even+even stacking, this works for ANY `m` (including odd `m = 13, 15`, giving
   `13+13 = 26` and `15+15 = 30` fully reflection-symmetric prefixes with `|O| = |O(A)|^2`).
2. **Soft-depth-tunneling Pareto energy & early-abort pruning soundness** (certifying
   `sn_engine_r07.cu` Mode B with `neutral_i < 0`, scaled by `2` in `Nat`:
   `8192 * miss + 20 * uns + 3 * adj + 28 * dex`).
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 1. Interleaved reflection-symmetric stacking -/

/-- Embed a comparator onto even wires `2i, 2j`. -/
def evenComp (c : Nat × Nat) : Nat × Nat :=
  (2 * c.1, 2 * c.2)

/-- Embed a comparator onto odd wires `2i + 1, 2j + 1`. -/
def oddComp (c : Nat × Nat) : Nat × Nat :=
  (2 * c.1 + 1, 2 * c.2 + 1)

/-- Interleaved reflection-symmetric stack of `A` on `2m` wires:
`A` runs on even wires `{0, 2, …, 2m-2}` and `reflectNet m A` runs on odd wires `{1, 3, …, 2m-1}`. -/
def interleavedSym (m : Nat) (A : List (Nat × Nat)) : List (Nat × Nat) :=
  A.map evenComp ++ (reflectNet m A).map oddComp

@[simp] theorem interleavedSym_length (m : Nat) (A : List (Nat × Nat)) :
    (interleavedSym m A).length = 2 * A.length := by
  simp [interleavedSym, reflectNet]
  omega

theorem interleavedSym_isNetwork {m : Nat} {A : List (Nat × Nat)} (hA : IsNetwork m A) :
    IsNetwork (2 * m) (interleavedSym m A) := by
  intro c hc
  simp only [interleavedSym, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have ⟨h1, h2, hne⟩ := hA d hd
    simp only [evenComp]
    omega
  · have ⟨h1, h2, hne⟩ := reflectNet_isNetwork hA d hd
    simp only [oddComp]
    omega

theorem interleavedSym_isStandard {m : Nat} {A : List (Nat × Nat)}
    (hA : IsNetwork m A) (hs : IsStandard A) :
    IsStandard (interleavedSym m A) := by
  intro c hc
  simp only [interleavedSym, List.mem_append, List.mem_map] at hc
  rcases hc with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · have hlt := hs d hd
    simp only [evenComp]
    omega
  · simp only [reflectNet, List.mem_map] at hd
    rcases hd with ⟨e, he, rfl⟩
    have ⟨h1, h2, _⟩ := hA e he
    have hlt := hs e he
    simp only [oddComp, reflectComp]
    omega

theorem reflectComp_evenComp {m : Nat} {c : Nat × Nat} (h1 : c.1 < m) (h2 : c.2 < m) :
    reflectComp (2 * m) (evenComp c) = oddComp (reflectComp m c) := by
  rcases c with ⟨i, j⟩
  simp only [reflectComp, evenComp, oddComp] at h1 h2 ⊢
  congr 1 <;> omega

theorem reflectComp_oddComp {m : Nat} {c : Nat × Nat} (h1 : c.1 < m) (h2 : c.2 < m) :
    reflectComp (2 * m) (oddComp c) = evenComp (reflectComp m c) := by
  rcases c with ⟨i, j⟩
  simp only [reflectComp, evenComp, oddComp] at h1 h2 ⊢
  congr 1 <;> omega

/-- Exact reflection invariance of `interleavedSym m A`'s comparator set. -/
theorem mem_interleavedSym_reflect_iff {m : Nat} {A : List (Nat × Nat)}
    (hA : IsNetwork m A) {c : Nat × Nat} (hc : c.1 < 2 * m ∧ c.2 < 2 * m) :
    reflectComp (2 * m) c ∈ interleavedSym m A ↔ c ∈ interleavedSym m A := by
  have fwd : ∀ x ∈ interleavedSym m A, reflectComp (2 * m) x ∈ interleavedSym m A := by
    intro x hx
    simp only [interleavedSym, reflectNet, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with ⟨d, hd, rfl⟩ | ⟨y, ⟨d, hd, rfl⟩, rfl⟩
    · have ⟨h1, h2, _⟩ := hA d hd
      right
      refine ⟨reflectComp m d, ⟨d, hd, rfl⟩, (reflectComp_evenComp h1 h2).symm⟩
    · have ⟨h1, h2, _⟩ := hA d hd
      have hr : reflectComp (2 * m) (oddComp (reflectComp m d)) = evenComp d := by
        rcases d with ⟨i, j⟩
        simp only [reflectComp, oddComp, evenComp] at h1 h2 ⊢
        congr 1 <;> omega
      left
      exact ⟨d, hd, hr.symm⟩
  constructor
  · intro h
    have h2 := fwd _ h
    have hinv : reflectComp (2 * m) (reflectComp (2 * m) c) = c := by
      rcases c with ⟨i, j⟩
      simp only [reflectComp] at hc ⊢
      congr 1 <;> omega
    rwa [hinv] at h2
  · exact fwd c

private theorem if_t {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : p) : (if p then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem if_f {α : Sort _} {p : Prop} [Decidable p] {a b : α} (h : ¬ p) : (if p then a else b) = b := by
  split
  · contradiction
  · rfl

private theorem applyComparator_evenComp_even (v : Nat → Nat) (c : Nat × Nat) (t : Nat) :
    applyComparator v (evenComp c) (2 * t) = applyComparator (fun s => v (2 * s)) c t := by
  rcases c with ⟨a, b⟩
  dsimp only [applyComparator, evenComp]
  by_cases h1 : t = min a b
  · rw [if_t (by omega), if_t h1,
        show min (2 * a) (2 * b) = 2 * min a b by omega,
        show max (2 * a) (2 * b) = 2 * max a b by omega]
  · rw [if_f (by omega), if_f h1]
    by_cases h2 : t = max a b
    · rw [if_t (by omega), if_t h2,
          show min (2 * a) (2 * b) = 2 * min a b by omega,
          show max (2 * a) (2 * b) = 2 * max a b by omega]
    · rw [if_f (by omega), if_f h2]

private theorem applyComparator_evenComp_odd (v : Nat → Nat) (c : Nat × Nat) (t : Nat) :
    applyComparator v (evenComp c) (2 * t + 1) = v (2 * t + 1) := by
  rcases c with ⟨a, b⟩
  dsimp only [applyComparator, evenComp]
  rw [if_f (by omega), if_f (by omega)]

private theorem applyComparator_oddComp_even (v : Nat → Nat) (c : Nat × Nat) (t : Nat) :
    applyComparator v (oddComp c) (2 * t) = v (2 * t) := by
  rcases c with ⟨a, b⟩
  dsimp only [applyComparator, oddComp]
  rw [if_f (by omega), if_f (by omega)]

private theorem applyComparator_oddComp_odd (v : Nat → Nat) (c : Nat × Nat) (t : Nat) :
    applyComparator v (oddComp c) (2 * t + 1) = applyComparator (fun s => v (2 * s + 1)) c t := by
  rcases c with ⟨a, b⟩
  dsimp only [applyComparator, oddComp]
  by_cases h1 : t = min a b
  · rw [if_t (by omega), if_t h1,
        show min (2 * a + 1) (2 * b + 1) = 2 * min a b + 1 by omega,
        show max (2 * a + 1) (2 * b + 1) = 2 * max a b + 1 by omega]
  · rw [if_f (by omega), if_f h1]
    by_cases h2 : t = max a b
    · rw [if_t (by omega), if_t h2,
          show min (2 * a + 1) (2 * b + 1) = 2 * min a b + 1 by omega,
          show max (2 * a + 1) (2 * b + 1) = 2 * max a b + 1 by omega]
    · rw [if_f (by omega), if_f h2]

/-- Running `A.map evenComp` leaves all odd wires untouched and runs `A` on even wires. -/
theorem run_map_evenComp (A : List (Nat × Nat)) (v : Nat → Nat) :
    (∀ k, run (A.map evenComp) v (2 * k) = run A (fun t => v (2 * t)) k) ∧
    (∀ k, run (A.map evenComp) v (2 * k + 1) = v (2 * k + 1)) := by
  induction A generalizing v with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    have hstep := ih (applyComparator v (evenComp c))
    constructor
    · intro k
      simp only [List.map_cons, run_cons, hstep.1 k]
      exact congrArg (fun f => run cs f k) (funext (applyComparator_evenComp_even v c))
    · intro k
      simp only [List.map_cons, run_cons, hstep.2 k, applyComparator_evenComp_odd]

/-- Running `B.map oddComp` leaves all even wires untouched and runs `B` on odd wires. -/
theorem run_map_oddComp (B : List (Nat × Nat)) (v : Nat → Nat) :
    (∀ k, run (B.map oddComp) v (2 * k) = v (2 * k)) ∧
    (∀ k, run (B.map oddComp) v (2 * k + 1) = run B (fun t => v (2 * t + 1)) k) := by
  induction B generalizing v with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    have hstep := ih (applyComparator v (oddComp c))
    constructor
    · intro k
      simp only [List.map_cons, run_cons, hstep.1 k, applyComparator_oddComp_even]
    · intro k
      simp only [List.map_cons, run_cons, hstep.2 k]
      exact congrArg (fun f => run cs f k) (funext (applyComparator_oddComp_odd v c))

/-- Exact parity-decoupled evaluation of `interleavedSym m A` on even wires. -/
theorem run_interleavedSym_even (m : Nat) (A : List (Nat × Nat)) (v : Nat → Nat) (k : Nat) :
    run (interleavedSym m A) v (2 * k) = run A (fun t => v (2 * t)) k := by
  simp only [interleavedSym, run_append, (run_map_oddComp _ _).1 k, (run_map_evenComp _ _).1 k]

/-- Exact parity-decoupled evaluation of `interleavedSym m A` on odd wires. -/
theorem run_interleavedSym_odd (m : Nat) (A : List (Nat × Nat)) (v : Nat → Nat) (k : Nat) :
    run (interleavedSym m A) v (2 * k + 1) = run (reflectNet m A) (fun t => v (2 * t + 1)) k := by
  simp only [interleavedSym, run_append, (run_map_oddComp _ _).2 k]
  exact congrArg (fun f => run (reflectNet m A) f k) (funext (run_map_evenComp A v).2)

private theorem reflectNet_map_evenComp {m : Nat} {A : List (Nat × Nat)} (hA : IsNetwork m A) :
    reflectNet (2 * m) (A.map evenComp) = (reflectNet m A).map oddComp := by
  induction A with
  | nil => rfl
  | cons c cs ih =>
    have ⟨⟨hc1, hc2, _⟩, hcs⟩ := isNetwork_cons.mp hA
    simp only [reflectNet, List.map_cons, reflectComp_evenComp hc1 hc2]
    exact congrArg _ (ih hcs)

private theorem reflectNet_map_oddComp_reflect {m : Nat} {A : List (Nat × Nat)} (hA : IsNetwork m A) :
    reflectNet (2 * m) ((reflectNet m A).map oddComp) = A.map evenComp := by
  induction A with
  | nil => rfl
  | cons c cs ih =>
    have ⟨⟨hc1, hc2, _⟩, hcs⟩ := isNetwork_cons.mp hA
    simp only [reflectNet, List.map_cons]
    congr 1
    · rcases c with ⟨i, j⟩
      simp only [reflectComp, oddComp, evenComp] at hc1 hc2 ⊢
      congr 1 <;> omega
    · exact ih hcs

/-- Exact functional reflection symmetry: reflecting `interleavedSym m A` does not change
its action on any input vector `v`. -/
theorem run_reflectNet_interleavedSym_eq {m : Nat} {A : List (Nat × Nat)}
    (hA : IsNetwork m A) (v : Nat → Nat) (k : Nat) :
    run (reflectNet (2 * m) (interleavedSym m A)) v k = run (interleavedSym m A) v k := by
  have hrf : reflectNet (2 * m) (interleavedSym m A) =
      (reflectNet m A).map oddComp ++ A.map evenComp := by
    simp only [reflectNet, interleavedSym, List.map_append]
    have h1 := reflectNet_map_evenComp hA
    have h2 := reflectNet_map_oddComp_reflect hA
    simp only [reflectNet] at h1 h2
    rw [h1, h2]
  rw [hrf, interleavedSym, run_append, run_append]
  by_cases hmod : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    rw [hk, (run_map_evenComp _ _).1, (run_map_oddComp _ _).1, (run_map_evenComp _ _).1]
    exact congrArg (fun f => run A f (k / 2)) (funext (run_map_oddComp (reflectNet m A) v).1)
  · have hk : k = 2 * (k / 2) + 1 := by omega
    rw [hk, (run_map_evenComp _ _).2, (run_map_oddComp _ _).2, (run_map_oddComp _ _).2]
    exact congrArg (fun f => run (reflectNet m A) f (k / 2)) (funext fun s => ((run_map_evenComp A v).2 s).symm)

private def stepUpd (t : Nat → Nat) (c : Nat × Nat) : Nat → Nat :=
  let s := max (t c.1) (t c.2) + 1
  fun k => if k = c.1 ∨ k = c.2 then s else t k

private theorem foldl_stepUpd_map_even (A : List (Nat × Nat)) (t : Nat → Nat) :
    (∀ k, (A.map evenComp).foldl stepUpd t (2 * k) =
      A.foldl stepUpd (fun s => t (2 * s)) k) ∧
    (∀ k, (A.map evenComp).foldl stepUpd t (2 * k + 1) = t (2 * k + 1)) := by
  induction A generalizing t with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    have hev : ∀ s, stepUpd t (evenComp c) (2 * s) = stepUpd (fun r => t (2 * r)) c s := by
      intro s; rcases c with ⟨a, b⟩; dsimp only [stepUpd, evenComp]
      by_cases h : s = a ∨ s = b
      · rw [if_t (by omega), if_t h]
      · rw [if_f (by omega), if_f h]
    have hodd : ∀ s, stepUpd t (evenComp c) (2 * s + 1) = t (2 * s + 1) := by
      intro s; rcases c with ⟨a, b⟩; dsimp only [stepUpd, evenComp]
      rw [if_f (by omega)]
    have hs := ih (stepUpd t (evenComp c))
    constructor
    · intro k
      simp only [List.map_cons, List.foldl_cons, hs.1 k]
      exact congrArg (fun f => cs.foldl stepUpd f k) (funext hev)
    · intro k
      simp only [List.map_cons, List.foldl_cons, hs.2 k, hodd k]

private theorem foldl_stepUpd_map_odd (B : List (Nat × Nat)) (t : Nat → Nat) :
    (∀ k, (B.map oddComp).foldl stepUpd t (2 * k) = t (2 * k)) ∧
    (∀ k, (B.map oddComp).foldl stepUpd t (2 * k + 1) =
      B.foldl stepUpd (fun s => t (2 * s + 1)) k) := by
  induction B generalizing t with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons c cs ih =>
    have hev : ∀ s, stepUpd t (oddComp c) (2 * s) = t (2 * s) := by
      intro s; rcases c with ⟨a, b⟩; dsimp only [stepUpd, oddComp]
      rw [if_f (by omega)]
    have hodd : ∀ s, stepUpd t (oddComp c) (2 * s + 1) = stepUpd (fun r => t (2 * r + 1)) c s := by
      intro s; rcases c with ⟨a, b⟩; dsimp only [stepUpd, oddComp]
      by_cases h : s = a ∨ s = b
      · rw [if_t (by omega), if_t h]
      · rw [if_f (by omega), if_f h]
    have hs := ih (stepUpd t (oddComp c))
    constructor
    · intro k
      simp only [List.map_cons, List.foldl_cons, hs.1 k, hev k]
    · intro k
      simp only [List.map_cons, List.foldl_cons, hs.2 k]
      exact congrArg (fun f => cs.foldl stepUpd f k) (funext hodd)

/-- Wire step counts on even wires equal `steps A`. -/
theorem steps_interleavedSym_even (m : Nat) (A : List (Nat × Nat)) (k : Nat) :
    steps (interleavedSym m A) (2 * k) = steps A k := by
  change (A.map evenComp ++ (reflectNet m A).map oddComp).foldl stepUpd (fun _ => 0) (2 * k) = _
  rw [List.foldl_append, (foldl_stepUpd_map_odd _ _).1 k, (foldl_stepUpd_map_even _ _).1 k]
  rfl

/-- Wire step counts on odd wires equal `steps (reflectNet m A)`. -/
theorem steps_interleavedSym_odd (m : Nat) (A : List (Nat × Nat)) (k : Nat) :
    steps (interleavedSym m A) (2 * k + 1) = steps (reflectNet m A) k := by
  change (A.map evenComp ++ (reflectNet m A).map oddComp).foldl stepUpd (fun _ => 0) (2 * k + 1) = _
  rw [List.foldl_append, (foldl_stepUpd_map_odd _ _).2 k]
  have hz : (fun s => (A.map evenComp).foldl stepUpd (fun _ => 0) (2 * s + 1)) = (fun _ => 0) :=
    funext (foldl_stepUpd_map_even A (fun _ => 0)).2
  rw [hz]
  rfl

/-- Exact depth preservation: stacking `A` into `interleavedSym m A` adds zero extra layers. -/
theorem depth_interleavedSym_eq {m : Nat} {A : List (Nat × Nat)} (hA : IsNetwork m A) :
    depth (2 * m) (interleavedSym m A) = depth m A := by
  have foldr_max_le : ∀ (xs : List Nat) (b : Nat), xs.foldr max 0 ≤ b ↔ ∀ x ∈ xs, x ≤ b := by
    intro xs b
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons]
      constructor
      · rintro ⟨hx, hxs⟩ y (rfl | hy)
        · exact hx
        · exact hxs y hy
      · intro h
        exact ⟨h x (Or.inl rfl), fun y hy => h y (Or.inr hy)⟩
  have le_foldr_max : ∀ (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldr max 0 := by
    intro xs x hx
    exact (foldr_max_le xs _).mp (Nat.le_refl _) x hx
  have hrf_d : depth m (reflectNet m A) = depth m A := reflectNet_depth hA
  apply Nat.le_antisymm
  · rw [depth, foldr_max_le]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨k, hk, rfl⟩
    by_cases hmod : k % 2 = 0
    · rw [show k = 2 * (k / 2) by omega, steps_interleavedSym_even]
      exact le_foldr_max _ _ (List.mem_map.mpr ⟨k / 2, List.mem_range.mpr (by omega), rfl⟩)
    · rw [show k = 2 * (k / 2) + 1 by omega, steps_interleavedSym_odd, ← hrf_d]
      exact le_foldr_max _ _ (List.mem_map.mpr ⟨k / 2, List.mem_range.mpr (by omega), rfl⟩)
  · rw [depth, foldr_max_le]
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    rcases hx with ⟨t, ht, rfl⟩
    rw [← steps_interleavedSym_even m A t]
    exact le_foldr_max _ _ (List.mem_map.mpr ⟨2 * t, List.mem_range.mpr (by omega), rfl⟩)

/-! ### 2. Soft-depth-tunneling Pareto energy & early-abort pruning soundness -/

/-- Exact integer-scaled (`2×`) soft-depth-tunneling Pareto energy used by `sn_engine_r07.cu`
Mode B (`neutral_i < 0`): `4096*miss + 10*uns + 1.5*adj + 14*dex` doubled to `Nat`. -/
def softParetoEnergy (miss uns adj dex : Nat) : Nat :=
  8192 * miss + 20 * uns + 3 * adj + 28 * dex

/-- Zero energy characterizes a strictly valid, within-depth-budget, adjacent-complete witness. -/
theorem softParetoEnergy_eq_zero_iff (miss uns adj dex : Nat) :
    softParetoEnergy miss uns adj dex = 0 ↔
      miss = 0 ∧ uns = 0 ∧ adj = 0 ∧ dex = 0 := by
  simp only [softParetoEnergy]
  omega

/-- Lossless early-abort filter (`s_limit = ⌊rem / 11.5⌋ + 1` in `sn_engine_r07.cu`):
since every unsorted Boolean vector has at least one adjacent `10` inversion (`uns ≤ adj`),
no candidate with `softParetoEnergy ≤ maxE` can violate either the O(1) `base_e` cutoff or
the warp-level `23 * uns ≤ maxE - (8192 * miss + 28 * dex)` cutoff. -/
theorem softParetoEnergy_early_abort_sound {miss uns adj dex maxE : Nat}
    (hadj : uns ≤ adj) (hle : softParetoEnergy miss uns adj dex ≤ maxE) :
    8192 * miss + 28 * dex ≤ maxE ∧ 23 * uns ≤ maxE - (8192 * miss + 28 * dex) := by
  simp only [softParetoEnergy] at hle
  omega

/-- If a network sorts all `{0, 1}` inputs and stays within `(S, D)` (zero depth excess),
then it certifies the Pareto upper bound `(S, D)` over arbitrary totally ordered `Nat` inputs. -/
theorem pareto_witness_of_sortsBool {n S D : Nat} {net : List (Nat × Nat)}
    (hnet : IsNetwork n net) (hsb : SortsBool n net)
    (hlen : net.length ≤ S) (hdep : depth n net - D = 0) :
    Sorts n net ∧ SizeUpperBound n S ∧ DepthUpperBound n D := by
  have hs : Sorts n net := (sorts_iff_sortsBool n net).mpr hsb
  have hd : depth n net ≤ D := by omega
  exact ⟨hs, ⟨net, hnet, hs, hlen⟩, ⟨net, hnet, hs, hd⟩⟩

/-- Adjacent-inversion monotonicity helper: every Boolean vector that is NOT sorted on `n`
wires possesses an adjacent `1, 0` pair `(k, k + 1)` with `k + 1 < n` (justifying `uns ≤ adj`). -/
theorem exists_adj_inversion_of_not_sortedBool {n : Nat} {b : Nat → Bool}
    (hns : ¬ ∀ i j, i ≤ j → j < n → boolToNatVec b i ≤ boolToNatVec b j) :
    ∃ k, k + 1 < n ∧ b k = true ∧ b (k + 1) = false := by
  apply Classical.byContradiction
  intro hnone
  apply hns
  have hstep : ∀ k, k + 1 < n → boolToNatVec b k ≤ boolToNatVec b (k + 1) := by
    intro k hk
    cases h1 : b k <;> cases h2 : b (k + 1)
    · simp [boolToNatVec, h1, h2]
    · simp [boolToNatVec, h1, h2]
    · exfalso; exact hnone ⟨k, hk, h1, h2⟩
    · simp [boolToNatVec, h1, h2]
  have hchain : ∀ d i, i + d < n → boolToNatVec b i ≤ boolToNatVec b (i + d) := by
    intro d
    induction d with
    | zero => intro i _; exact Nat.le_refl _
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := hstep (i + d) (by omega)
      rw [show i + (d + 1) = (i + d) + 1 by omega]
      exact Nat.le_trans h1 h2
  intro i j hij hj
  have := hchain (j - i) i (by omega)
  rwa [show i + (j - i) = j by omega] at this

end LeapsInBounds.SortingNetwork
