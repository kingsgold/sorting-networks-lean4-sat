import SortNet.InterleavedSym

/-!
# Round 8: Exact Prefix-Wire-Step Depth & Tight-Tunneling Soundness

Pure Lean 4 Core formalization (zero Mathlib, zero extra axioms) certifying `sn_engine_r08.cu`:
1. **Exact prefix-wire-step depth (`total_depth_toks`)**: proves `steps_append_eq`
   (`steps (P ++ S) k = stepsFrom (steps P) S k`), `depth_append_eq_stepsFrom`, the
   tight 4-bit packing soundness (`pref_d ≤ 15 → steps P k ≤ 15 → steps P k % 16 = steps P k`),
   and an explicit witness showing strict inequality `depth n (P ++ S) < depth n P + depth n S`
   when a suffix comparator slides into an idle prefix wire (explaining the `r08` fix over `r07`).
2. **R08 sharp soft-depth-tunneling energy (`dex = 24`, doubled to `48` in `Nat`)**:
   `softParetoEnergyR08 miss uns adj dex = 8192 * miss + 20 * uns + 3 * adj + 48 * dex`.
   Proves zero characterization, lossless early-abort bound (`23 * uns ≤ maxE - (8192*miss + 48*dex)`),
   and the strict tunneling-barrier inequality showing `(uns=1, adj=1, dex=0)` and
   `(uns=2, adj=2, dex=0)` strictly beat `(uns=0, adj=0, dex=1)`, while `(uns=0, adj=0, dex=0)`
   remains the unique global minimum.
-/

namespace LeapsInBounds.SortingNetwork

/-! ### 1. Exact prefix-wire-step depth -/

private def stepFn (t : Nat → Nat) (c : Nat × Nat) : Nat → Nat :=
  let s := max (t c.1) (t c.2) + 1
  fun k => if k = c.1 ∨ k = c.2 then s else t k

/-- Exact incremental wire-step evolution starting from an arbitrary initial wire-step profile `t`. -/
def stepsInit (t : Nat → Nat) (net : List (Nat × Nat)) : Nat → Nat :=
  net.foldl stepFn t

/-- `steps (P ++ S)` equals running `stepsInit` on `S` initialized with `steps P`. -/
theorem steps_append_eq_stepsInit (P S : List (Nat × Nat)) :
    steps (P ++ S) = stepsInit (steps P) S := by
  change (P ++ S).foldl stepFn (fun _ => 0) = S.foldl stepFn (P.foldl stepFn (fun _ => 0))
  exact List.foldl_append

/-- Monotonicity of `stepsInit` in the initial wire-step profile `t`. -/
theorem stepsInit_mono {t₁ t₂ : Nat → Nat} (hle : ∀ k, t₁ k ≤ t₂ k)
    (S : List (Nat × Nat)) (k : Nat) :
    stepsInit t₁ S k ≤ stepsInit t₂ S k := by
  induction S generalizing t₁ t₂ with
  | nil => exact hle k
  | cons c cs ih =>
    apply ih
    intro w
    dsimp only [stepFn]
    have h1 := hle c.1
    have h2 := hle c.2
    have hw := hle w
    split <;> omega

/-- `stepsInit` is non-decreasing relative to the initial profile `t`. -/
theorem le_stepsInit (t : Nat → Nat) (S : List (Nat × Nat)) (k : Nat) :
    t k ≤ stepsInit t S k := by
  induction S generalizing t with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have h1 : t k ≤ stepFn t c k := by
      dsimp only [stepFn]
      split
      · next h => rcases h with rfl | rfl <;> omega
      · exact Nat.le_refl _
    exact Nat.le_trans h1 (ih (stepFn t c))

/-- Constant shift covariance: `stepsInit (fun k => d + t k) S k = d + stepsInit t S k`. -/
theorem stepsInit_add_const (d : Nat) (t : Nat → Nat) (S : List (Nat × Nat)) (k : Nat) :
    stepsInit (fun w => d + t w) S k = d + stepsInit t S k := by
  induction S generalizing t with
  | nil => rfl
  | cons c cs ih =>
    simp only [stepsInit, List.foldl_cons] at ih ⊢
    have heq : stepFn (fun w => d + t w) c = fun w => d + stepFn t c w := by
      funext w
      dsimp only [stepFn]
      split <;> omega
    rw [heq]
    exact ih (stepFn t c)

/-- Exact total-depth formula for `P ++ S` via `stepsInit (steps P) S`
(certifying `total_depth_toks` in `sn_engine_r08.cu`). -/
theorem depth_append_eq_stepsInit (n : Nat) (P S : List (Nat × Nat)) :
    depth n (P ++ S) = ((List.range n).map (stepsInit (steps P) S)).foldr max 0 := by
  rw [depth, steps_append_eq_stepsInit]

/-- Every wire's step after a uniform `steps P` is bounded by `depth n P + steps S k`
(so the naive `r07` estimate `depth n P + depth n S` is always a conservative upper bound). -/
theorem steps_append_le_add_uniform {n : Nat} {P : List (Nat × Nat)}
    (hP : ∀ k, steps P k ≤ depth n P) (S : List (Nat × Nat)) (k : Nat) :
    steps (P ++ S) k ≤ depth n P + steps S k := by
  rw [steps_append_eq_stepsInit]
  have h1 : stepsInit (steps P) S k ≤ stepsInit (fun _ => depth n P + 0) S k :=
    stepsInit_mono (fun w => by have := hP w; omega) S k
  rw [stepsInit_add_const] at h1
  exact h1

/-- 4-bit packing soundness (`pst0`/`pst1` in `sn_engine_r08.cu`): any wire step `v ≤ 15`
survives masking `(v % 16) = v` with zero truncation. -/
theorem nibble_pack_exact {v : Nat} (hv : v ≤ 15) : v % 16 = v :=
  Nat.mod_eq_of_lt (by omega)

/-- Concrete witness of strict slack recovery (`r08` vs `r07`): on `n = 3` wires,
`P = [(0, 1)]` (depth 1, wire 2 idle at step 0) and `S = [(1, 2)]` has depth `2`,
while `P = [(0, 1)]` on `n = 4` (wires 2, 3 idle) and `S = [(2, 3)]` (depth 1) has
`depth 4 (P ++ S) = 1 < 2 = depth 4 P + depth 4 S`. -/
theorem depth_append_strict_lt_witness :
    depth 4 ([(0, 1)] ++ [(2, 3)]) = 1 ∧
    depth 4 [(0, 1)] + depth 4 [(2, 3)] = 2 := by
  decide

/-! ### 2. Round 8 sharp soft-depth-tunneling Pareto energy (`dex = 24`) -/

/-- Exact integer-scaled (`2×`) Round 8 soft-depth-tunneling Pareto energy (`neutral_i < 0`):
`4096*miss + 10*uns + 1.5*adj + 24*dex` doubled to `Nat`. -/
def softParetoEnergyR08 (miss uns adj dex : Nat) : Nat :=
  8192 * miss + 20 * uns + 3 * adj + 48 * dex

/-- Zero energy uniquely characterizes a valid, within-depth, adjacent-complete witness. -/
theorem softParetoEnergyR08_eq_zero_iff (miss uns adj dex : Nat) :
    softParetoEnergyR08 miss uns adj dex = 0 ↔
      miss = 0 ∧ uns = 0 ∧ adj = 0 ∧ dex = 0 := by
  simp only [softParetoEnergyR08]
  omega

/-- Lossless early-abort bound for `sn_engine_r08.cu` (`base_e = 4096*tm + 24*td`,
`s_limit = ⌊rem / 11.5⌋ + 1`) whenever `uns ≤ adj`. -/
theorem softParetoEnergyR08_early_abort_sound {miss uns adj dex maxE : Nat}
    (hadj : uns ≤ adj) (hle : softParetoEnergyR08 miss uns adj dex ≤ maxE) :
    8192 * miss + 48 * dex ≤ maxE ∧ 23 * uns ≤ maxE - (8192 * miss + 48 * dex) := by
  simp only [softParetoEnergyR08] at hle
  omega

/-- Tunneling-drive property: with `dex = 24` (`48` doubled), both `(uns=1, adj=1, dex=0)`
and `(uns=2, adj=2, dex=0)` have strictly lower energy than `(uns=0, adj=0, dex=1)`,
while `(uns=0, adj=0, dex=0)` is strictly below both. -/
theorem softParetoEnergyR08_tunneling_order :
    softParetoEnergyR08 0 0 0 0 < softParetoEnergyR08 0 1 1 0 ∧
    softParetoEnergyR08 0 1 1 0 < softParetoEnergyR08 0 2 2 0 ∧
    softParetoEnergyR08 0 2 2 0 < softParetoEnergyR08 0 0 0 1 := by
  simp only [softParetoEnergyR08]
  omega

/-- Plus-CE depth-drop Pareto soundness (certifying `pd_*` tasks where `ex` extra comparators
are allowed in order to reduce depth from `D0` to `D0 - 1`). -/
theorem plusCE_depth_drop_sound {n S0 ex D0 : Nat} {net : List (Nat × Nat)}
    (hnet : IsNetwork n net) (hsb : SortsBool n net)
    (hlen : net.length ≤ S0 + ex) (hdep : depth n net ≤ D0 - 1) :
    Sorts n net ∧ SizeUpperBound n (S0 + ex) ∧ DepthUpperBound n (D0 - 1) := by
  have hs := (sorts_iff_sortsBool n net).mpr hsb
  exact ⟨hs, ⟨net, hnet, hs, hlen⟩, ⟨net, hnet, hs, hdep⟩⟩

end LeapsInBounds.SortingNetwork
