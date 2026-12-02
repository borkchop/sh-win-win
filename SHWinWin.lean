/-
Copyright (c) 2026 Daniel M. Borkhus. Licensed under the Apache License, Version 2.0.
-/
module

public import WeakETHSquare
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.LinearSize
public import CslibFrontier.Computability.Complexity.FineGrained.CircuitCounting
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.NthRoot
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
public import CslibFrontier.Computability.Complexity.Classes.AlgorithmsToLowerBounds.TableauReduction
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.FineNondeterministicExponentialTime
public import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential

/-!
# SH win-win

Either the Satisfiability Hypothesis holds, or `E^NP` has a language outside `SIZE(n · n^{1/j})`.
The route is a power-saving variant of cslib-frontier's `LinearReduction` argument
(`AlgorithmsToLowerBounds/LinearSize.lean`): under `¬ SH`, CircuitSAT has a power-saving
algorithm, which replaces the sub-exponential total decider there.
-/

@[expose] public section

namespace SHWinWin

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM Filter

/-- The superlinear size budget `n · ⌊n^{1/j}⌋`. -/
def budget (j n : ℕ) : ℕ := n * Nat.nthRoot j n

/-! ### (a) A power-saving CircuitSAT algorithm from `¬ SH` -/

/-- **(a)** Without SH, CircuitSAT is decidable with a power saving in the number of gates
(Tseitin through `CircuitCounting.computableInPolyTime_toSatCNF`, then
`DecidableInPowerExpTime.of_polyTime_reduction`). -/
theorem circuitSAT_powerExp_of_not_SH (h : ¬ SH) : ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    DecidableInPowerExpTime CircuitSAT (Boolean.encCircuit 1) (fun c => c.2.size) p := by
  rw [SH_iff_KSAT (le_refl 3)] at h
  push_neg at h
  obtain ⟨p, hp0, hp1, hdec⟩ := h
  have hfan : ∀ c : Σ n, Circuit signature n 1, c.2.FanInAtMost 2 := fun c =>
    Program.fanInAtMost_iff.mpr fun j => by
      cases (c.2.program.lines j).op with
      | const b => cases b <;> decide
      | _ => decide
  let red : (Σ n, Circuit signature n 1) → Logic.PL.CNF ℕ :=
    fun c => Frontier.Compiler.toSatCNF c.2 Boolean.interpretation
  have hred : ComputableInPolyTime red (Boolean.encCircuit 1) encCNF :=
    CircuitCounting.computableInPolyTime_toSatCNF (σ := Boolean.signature) Boolean.encOp
      Boolean.interpretation
  have hmem : ∀ c, c ∈ CircuitSAT ↔ red c ∈ KSAT 3 := fun ⟨n, c⟩ => by
    simp only [red, KSAT, Set.mem_ofPred_eq, Frontier.Compiler.satisfiable_toSatCNF_iff]
    exact ⟨fun hc => ⟨fun cl hcl =>
        Frontier.Compiler.length_le_of_mem_toCNF Boolean.interpretation _ (hfan ⟨n, c⟩) hcl, hc⟩,
      fun hc => hc.2⟩
  have hsize : ∀ c, (((red c).numVars + (red c).length : ℕ) + 1 : ℝ) ≤
      ((25 : ℕ) + 1 : ℝ) * ((c.2.size : ℝ) + 1) ^ (1 : ℝ) := fun c => by
    have hv := Frontier.Compiler.numVars_toCNF_le Boolean.interpretation (fun _ b => b) (hfan c)
    have hl := Frontier.Compiler.length_toCNF_le_numVars Boolean.interpretation (fun _ b => b) (hfan c)
    change (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).numVars ≤ _ at hv
    have : (red c).numVars + (red c).length ≤ 25 * c.2.size + 25 := by
      change (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).numVars +
        (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).length ≤ _
      norm_num at hv hl
      omega
    rw [Real.rpow_one]
    have h' : (((red c).numVars + (red c).length : ℕ) : ℝ) ≤ 25 * (c.2.size : ℝ) + 25 := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  refine ⟨p, hp0, hp1, ?_⟩
  have := DecidableInPowerExpTime.of_polyTime_reduction (b := 1) (K := 25)
    (μA := fun c : Σ n, Circuit signature n 1 => c.2.size)
    (μB := fun φ : Logic.PL.CNF ℕ => φ.numVars + φ.length) hred hmem hsize zero_le_one hp0.le hdec
  rwa [one_mul] at this

/-! ### (b) The total decider -/

/-- **(b)** The power-saving replacement of the private `exists_totalDecider` of `LinearSize`. -/
theorem exists_totalDecider_pow (h : ¬ SH) : ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∃ (sat : (Σ n, Circuit signature n 1) → Bool) (TS SS : (Σ n, Circuit signature n 1) → ℕ)
      (c e : ℕ), ComputableInO sat (Boolean.encCircuit 1) encBool TS SS ∧
      (∀ x, sat x = true ↔ x ∈ CircuitSAT) ∧
      ∀ x, (TS x : ℝ) ≤ c * (2 ^ ((c : ℝ) * ((x.2.size : ℝ) + 1) ^ p) *
        (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) + c := by
  obtain ⟨p, hp0, hp1, C, e, hT⟩ := circuitSAT_powerExp_of_not_SH h
  obtain ⟨g, t, c, hg, hA, ht⟩ := hT.exists_computableInO
  refine ⟨p, hp0, hp1, g, t, t, max c C, e, hg, fun x => (hA x).symm, fun x => ?_⟩
  have h1 := ht x
  have hy : 0 ≤ ((x.2.size : ℝ) + 1) ^ p := by positivity
  have hcC : (c : ℝ) ≤ (max c C : ℕ) := by exact_mod_cast le_max_left c C
  have hC : (C : ℝ) ≤ (max c C : ℕ) := by exact_mod_cast le_max_right c C
  have h2 : (2 : ℝ) ^ ((C : ℝ) * ((x.2.size : ℝ) + 1) ^ p) ≤
      (2 : ℝ) ^ (((max c C : ℕ) : ℝ) * ((x.2.size : ℝ) + 1) ^ p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hC hy)
  have hL : (0 : ℝ) ≤ (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e := by positivity
  have hT0 : (0 : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((x.2.size : ℝ) + 1) ^ p) := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hL
  have h4 : (c : ℝ) * ((2 : ℝ) ^ ((C : ℝ) * ((x.2.size : ℝ) + 1) ^ p) *
      (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) ≤
      ((max c C : ℕ) : ℝ) * ((2 : ℝ) ^ (((max c C : ℕ) : ℝ) * ((x.2.size : ℝ) + 1) ^ p) *
      (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) :=
    mul_le_mul hcC h3 (by positivity) (by positivity)
  simp only at h1
  linarith

/-! ### (c) The superlinear budget -/

/-- **(c1)** The budget is computable in polynomial time, in unary. -/
theorem budget_polyTime (j : ℕ) : ComputableInPolyTime (budget j) encUnary encUnary :=
  ComputableInPolyTime.unary_mul' ComputableInPolyTime.id'
    (ComputableInPolyTime.unary_nthRoot' (ComputableInPolyTime.const j) ComputableInPolyTime.id')

/-- **(c2)** The exponent comparison: for `(1 + 1/j) p < 1`, the saving beats `n / 4` eventually. -/
theorem budget_exponent_eventually {p : ℝ} (hp : 0 ≤ p) {j : ℕ} (hj : 1 ≤ j)
    (hjp : (1 + 1 / (j : ℝ)) * p < 1) (C A : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (A * (n : ℝ) ^ (1 + 1 / (j : ℝ))) ^ p ≤ (n : ℝ) / 4 := by
  set r : ℝ := 1 + 1 / (j : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  set q : ℝ := r * p with hq
  set K : ℝ := |C| * |A| ^ p with hK
  have hK0 : 0 ≤ K := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - q)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (4 * K), eventually_ge_atTop 1] with n hn hn1
  have hx : (0 : ℝ) < n := by exact_mod_cast hn1
  have hbound : C * (A * (n : ℝ) ^ r) ^ p ≤ K * (n : ℝ) ^ q := by
    calc C * (A * (n : ℝ) ^ r) ^ p ≤ |C * (A * (n : ℝ) ^ r) ^ p| := le_abs_self _
      _ = |C| * |(A * (n : ℝ) ^ r) ^ p| := abs_mul _ _
      _ ≤ |C| * |A * (n : ℝ) ^ r| ^ p :=
          mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _) (abs_nonneg _)
      _ = K * (n : ℝ) ^ q := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _),
            Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
          simp only [hK, hq]; ring
  refine hbound.trans ?_
  have hnq : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg hx.le _
  calc K * (n : ℝ) ^ q ≤ ((n : ℝ) ^ (1 - q) / 4) * (n : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith) hnq
    _ = (n : ℝ) / 4 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hx]; simp

/-! ### (d) The lower bound

Adapted from cslib-frontier's `Cslib.Complexity.AlgorithmsToLowerBounds.LinearReduction.
witnessLanguage_not_mem_SIZE` and `exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction`
(`AlgorithmsToLowerBounds/LinearSize.lean`, Samuel Schlesinger and Olivia Daniels, Apache-2.0):
the same witness-circuit argument, with the gate budget `C · budget j n + C` in place of
`C · n + C`, and the power-saving decider of (b) in place of the sub-exponential one. -/

open Cslib.Complexity.AlgorithmsToLowerBounds in
/-- One step of the algorithmic method, for the power budget: given a total CircuitSAT decider in
time `2 ^ (c · (size + 1) ^ p)` with `(1 + 1/j) · p < 1`, the witness language of a reduction of a
language outside `NTIME (2 ^ n / (n + 1) ^ k)` has no circuits of size `C · budget j n + C`. -/
private theorem witnessLanguage_not_mem_SIZE_pow {H : Set (List Bool)} (R : LinearReduction H)
    {k : ℕ} (hHnot : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k))
    {p : ℝ} (hp0 : 0 ≤ p) {j : ℕ} (hj : 1 ≤ j) (hjp : (1 + 1 / (j : ℝ)) * p < 1)
    {sat : (Σ n, Circuit signature n 1) → Bool} {TS SS : (Σ n, Circuit signature n 1) → ℕ}
    {c0 e : ℕ} (hsatO : ComputableInO sat (Boolean.encCircuit 1) encBool TS SS)
    (hspec : ∀ x, sat x = true ↔ x ∈ CircuitSAT)
    (hTS : ∀ x, (TS x : ℝ) ≤ c0 * (2 ^ ((c0 : ℝ) * ((x.2.size : ℝ) + 1) ^ p) *
      (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) + c0) (C : ℕ) :
    (R.witnessLanguage : Language Bool) ∉ SIZE (fun n => C * budget j n + C) := by
  intro hwit
  apply hHnot
  -- the constants
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = R.lin + 3 * C * (R.lin + 2) ^ 2 + 3 * C + 24 := ⟨_, rfl⟩
  -- the gate budget of the guessed circuit
  obtain ⟨s, hs_def⟩ : ∃ s : List Bool → ℕ, ∀ x, s x =
      C * budget j (2 * x.length + 1 + R.variableBits x) + C + 2 := ⟨_, fun _ => rfl⟩
  have hs : ComputableInPolyTime s encBits encUnary := by
    have hvb := R.variableBits_polyTime
    have hb := budget_polyTime j
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
      fun_prop
    have hfun : s = fun x : List Bool =>
        C * budget j (2 * x.length + 1 + R.variableBits x) + C + 2 :=
      funext hs_def
    rw [hfun]
    fun_prop
  have hHeq := R.smallWitnessLanguage_eq_of_slice_complexity_le (s := s) fun x _ => by
    rw [hs_def, ← length_delimit]
    exact Nat.add_le_add_right (hwit _) 2
  -- the size of the query circuits, in the reals
  have hj0 : (j : ℝ) ≠ 0 := by positivity
  have hsize_query : ∀ x : List Bool, ((R.decoder x).size + 3 * s x + 17 : ℕ) + (1 : ℝ) ≤
      (A : ℝ) * ((x.length : ℝ) + 1) ^ (1 + 1 / (j : ℝ)) := by
    intro x
    set n := x.length
    set m := 2 * n + 1 + R.variableBits x with hm_def
    set N : ℝ := (n : ℝ) + 1 with hN
    set L : ℝ := ((R.lin + 2 : ℕ) : ℝ) with hL
    have hN1 : (1 : ℝ) ≤ N := by simp [N]
    have hN0 : (0 : ℝ) < N := by linarith
    have hL1 : (1 : ℝ) ≤ L := by
      simp only [L]; push_cast; linarith [(Nat.cast_nonneg R.lin : (0 : ℝ) ≤ R.lin)]
    set Rt : ℝ := N ^ (1 / (j : ℝ)) with hRt
    have hR1 : (1 : ℝ) ≤ Rt := Real.one_le_rpow hN1 (by positivity)
    have hm : (m : ℝ) ≤ L * N := by
      have h2 := R.variableBits_le x
      have : m ≤ (R.lin + 2) * (n + 1) := by rw [hm_def]; nlinarith
      have : (m : ℝ) ≤ (((R.lin + 2) * (n + 1) : ℕ) : ℝ) := by exact_mod_cast this
      simpa [L, N] using this
    have hroot : (Nat.nthRoot j m : ℝ) ≤ L * Rt := by
      -- as `Nat.cast_nthRoot_le_rpow` (cslib-frontier `Foundations/Analysis/SpecialFunctions/NthRoot`)
      have h1 : (Nat.nthRoot j m : ℝ) ≤ (m : ℝ) ^ (1 / (j : ℝ)) := by
        have h : (Nat.nthRoot j m : ℝ) ^ j ≤ (m : ℝ) := by
          exact_mod_cast Nat.pow_nthRoot_le (n := j) (a := m) (Or.inl (by omega))
        have h' := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ))
        rw [one_div, Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h'
        rwa [one_div]
      have h2 : (m : ℝ) ^ (1 / (j : ℝ)) ≤ (L * N) ^ (1 / (j : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hm (by positivity)
      rw [Real.mul_rpow (by linarith) hN0.le] at h2
      have h3 : L ^ (1 / (j : ℝ)) ≤ L := by
        have := Real.rpow_le_rpow_of_exponent_le hL1
          (show 1 / (j : ℝ) ≤ 1 by
            rw [div_le_one (by positivity)]; exact_mod_cast hj)
        rwa [Real.rpow_one] at this
      calc (Nat.nthRoot j m : ℝ) ≤ L ^ (1 / (j : ℝ)) * Rt := h1.trans h2
        _ ≤ L * Rt := by gcongr
    have hbud : (budget j m : ℝ) ≤ L ^ 2 * (N * Rt) := by
      unfold budget
      push_cast
      calc (m : ℝ) * (Nat.nthRoot j m : ℝ) ≤ (L * N) * (L * Rt) := by gcongr
        _ = L ^ 2 * (N * Rt) := by ring
    have hD : ((R.decoder x).size : ℝ) ≤ R.lin * N := by
      have := R.size_decoder_le x
      have : ((R.decoder x).size : ℝ) ≤ ((R.lin * n + R.lin : ℕ) : ℝ) := by exact_mod_cast this
      simp only [N]; push_cast at this; linarith
    have hP : N ≤ N * Rt := le_mul_of_one_le_right hN0.le hR1
    have hP1 : (1 : ℝ) ≤ N * Rt := hN1.trans hP
    have hpow : N ^ (1 + 1 / (j : ℝ)) = N * Rt := by
      rw [Real.rpow_add hN0, Real.rpow_one]
    rw [hpow, hs_def, hA]
    have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
    have hlin0 : (0 : ℝ) ≤ R.lin := Nat.cast_nonneg _
    have h3 : (3 * C : ℝ) * (budget j m : ℝ) ≤ (3 * C : ℝ) * (L ^ 2 * (N * Rt)) :=
      mul_le_mul_of_nonneg_left hbud (by positivity)
    have h4 : (R.lin : ℝ) * N ≤ R.lin * (N * Rt) := mul_le_mul_of_nonneg_left hP hlin0
    have h5 : (3 * C + 24 : ℝ) ≤ (3 * C + 24) * (N * Rt) := le_mul_of_one_le_right (by positivity) hP1
    simp only [L] at h3
    push_cast at h3 ⊢
    nlinarith
  -- the time bound
  obtain ⟨Benc, hBenc, hlenBound⟩ := exists_polynomiallyBounded_length_encCircuit 1
    (q := fun n => R.lin * n + R.lin) (g := fun n => A * (n + 1) ^ 2) (by fun_prop) (by fun_prop)
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ → ℕ, ∀ n, T n =
      ⌈(c0 : ℝ) * ((A : ℝ) * ((n : ℝ) + 1) ^ (1 + 1 / (j : ℝ))) ^ p⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ → ℕ, ∀ n,
      t n = c0 * (2 ^ T n * (Benc n + 1) ^ e) + c0 := ⟨_, fun _ => rfl⟩
  have ht : ∀ x (c : Σ n, Circuit signature n 1), c.1 = R.addressBits x →
      c.2.size ≤ (R.decoder x).size + 3 * s x + 17 → TS c ≤ t (encBits x).length := by
    intro x c hc1 hcs
    simp only [encBits_apply]
    set n := x.length with hn
    have hq : c.1 ≤ R.lin * n + R.lin := hc1 ▸ R.addressBits_le x
    have hszr : (c.2.size : ℝ) + 1 ≤ (A : ℝ) * ((n : ℝ) + 1) ^ (1 + 1 / (j : ℝ)) := by
      have : (c.2.size : ℝ) ≤ (((R.decoder x).size + 3 * s x + 17 : ℕ) : ℝ) := by
        exact_mod_cast hcs
      linarith [hsize_query x]
    have hsz : c.2.size ≤ A * (n + 1) ^ 2 := by
      have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have h2 : ((n : ℝ) + 1) ^ (1 + 1 / (j : ℝ)) ≤ ((n : ℝ) + 1) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by
          have : 1 / (j : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]; exact_mod_cast hj
          linarith)
      rw [Real.rpow_two] at h2
      have : (c.2.size : ℝ) ≤ ((A * (n + 1) ^ 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
      exact_mod_cast this
    have hlen := hlenBound n c hq hsz
    have h1 := hTS c
    have hexp : (c0 : ℝ) * ((c.2.size : ℝ) + 1) ^ p ≤ (T n : ℝ) := by
      rw [hT_def]
      refine le_trans ?_ (Nat.le_ceil _)
      gcongr
    have hpow : (2 : ℝ) ^ ((c0 : ℝ) * ((c.2.size : ℝ) + 1) ^ p) ≤ (2 : ℝ) ^ T n := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rwa [Real.rpow_natCast] at this
    have hlenr : ((Boolean.encCircuit 1 c).length : ℝ) + 1 ≤ (Benc n : ℝ) + 1 := by
      have : ((Boolean.encCircuit 1 c).length : ℝ) ≤ (Benc n : ℝ) := by exact_mod_cast hlen
      linarith
    have h2 : (TS c : ℝ) ≤ (c0 : ℝ) * ((2 : ℝ) ^ T n * ((Benc n : ℝ) + 1) ^ e) + c0 :=
      h1.trans (by gcongr)
    rw [ht_def]
    exact_mod_cast h2
  have hq := R.addressBits_polyTime
  have hr := R.variableBits_polyTime
  obtain ⟨P, hP, hNTIME⟩ := AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime
    (D := R.decoder) (s := s) (enc := encBits) (t := t) (sat := sat) (TS := TS) (SS := SS)
    hq hr hs R.decoder_polyTime hsatO hspec ht
  rw [hHeq] at hNTIME
  refine NTIME_mono_of_eventually_le ?_ hNTIME
  have henv := PolynomiallyBounded.eventually_add_two_pow_half_mul_le_div_pow
    (p := fun n => P n + c0) (q := fun n => c0 * (Benc n + 1) ^ e) (by fun_prop) (by fun_prop) k
  have hexpo : ∀ᶠ n : ℕ in atTop, (c0 : ℝ) * ((A : ℝ) * ((n : ℝ) + 1) ^ (1 + 1 / (j : ℝ))) ^ p ≤
      ((n : ℝ) + 1) / 4 := by
    have := (tendsto_add_atTop_nat 1).eventually (budget_exponent_eventually hp0 hj hjp c0 A)
    filter_upwards [this] with n hn
    push_cast at hn
    exact hn
  filter_upwards [henv, hexpo, eventually_ge_atTop 5] with n hn hex hlarge
  rw [ht_def]
  apply le_trans _ hn
  have hTn : T n ≤ n / 2 := by
    rw [hT_def, Nat.ceil_le]
    refine hex.trans ?_
    have hnat : n + 1 ≤ 4 * (n / 2) := by omega
    have : ((n : ℝ) + 1) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow : 2 ^ T n ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hTn
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left (c0 * (Benc n + 1) ^ e) hpow)
      (P n + c0)

open Cslib.Complexity.AlgorithmsToLowerBounds in
/-- **(d)** Without SH, some `E^NP` language is outside `SIZE(C · n ⌊n^{1/j}⌋ + C)` for every `C`.
The language is the witness language of a `LinearReduction` of a language outside
`NTIME (2 ^ n / (n + 1) ^ k)`, as in `exists_mem_ENP_forall_not_mem_SIZE_of_linearReduction`; `j`
is chosen from the power saving `p` so that `(1 + 1/j) · p < 1`. -/
theorem exists_mem_ENP_not_mem_SIZE_pow_of_not_SH (h : ¬ SH) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * budget j n + C) := by
  obtain ⟨p, hp0, hp1, sat, TS, SS, c0, e, hsatO, hspec, hTS⟩ := exists_totalDecider_pow h
  obtain ⟨j, hj1, hjp⟩ : ∃ j : ℕ, 1 ≤ j ∧ (1 + 1 / (j : ℝ)) * p < 1 := by
    refine ⟨⌊p / (1 - p)⌋₊ + 1, by omega, ?_⟩
    have h1p : 0 < 1 - p := by linarith
    have hlt : p / (1 - p) < ((⌊p / (1 - p)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    set J : ℝ := ((⌊p / (1 - p)⌋₊ + 1 : ℕ) : ℝ)
    have hJ : 0 < J := lt_of_le_of_lt (div_nonneg hp0.le h1p.le) hlt
    rw [div_lt_iff₀ h1p] at hlt
    have : p / J < 1 - p := by rw [div_lt_iff₀ hJ]; linarith
    have : (1 + 1 / J) * p = p + p / J := by ring
    linarith
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  exact ⟨j, hj1, R.witnessLanguage, R.witnessLanguage_mem_ENP, fun C =>
    witnessLanguage_not_mem_SIZE_pow R hHnot hp0.le hj1 hjp hsatO hspec hTS C⟩

/-! ### The win-win -/

/-- **SH win-win.** -/
theorem SH_or_ENP_superlinear :
    SH ∨ ∃ j : ℕ, 1 ≤ j ∧ ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * budget j n + C) := by
  by_cases h : SH
  · exact Or.inl h
  · exact Or.inr (exists_mem_ENP_not_mem_SIZE_pow_of_not_SH h)

/-- **The OpenAI form**, through the Weak ETH Square's `SH ↔ OAI.WeakETH`. -/
theorem oaiWeakETH_or_ENP_superlinear :
    OAI.Computability.MultitapeWeakETH.WeakETH ∨ ∃ j : ℕ, 1 ≤ j ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧ ∀ C : ℕ, L ∉ SIZE (fun n => C * budget j n + C) :=
  SH_or_ENP_superlinear.imp_left WeakETHSquare.SH_iff_oaiWeakETH.mp

end SHWinWin

#print axioms SHWinWin.SH_or_ENP_superlinear
#print axioms SHWinWin.oaiWeakETH_or_ENP_superlinear
