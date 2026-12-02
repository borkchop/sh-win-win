# The SH Win-Win

A Lean 4 proof (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1) that the Satisfiability Hypothesis either
holds or yields a superlinear circuit lower bound for `E^NP`:

```lean
def SHWinWin.budget (j n : ℕ) : ℕ := n * Nat.nthRoot j n

theorem SHWinWin.SH_or_ENP_superlinear :
    Cslib.Complexity.SH ∨ ∃ j : ℕ, 1 ≤ j ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * budget j n + C)
```

In words: either SH holds, or for some j ≥ 1 there is an E^NP language that, for every C, needs
more than C·n·⌊n^{1/j}⌋ + C gates at infinitely many input lengths n.

Read precisely:

* `SIZE` counts gates only (cslib's De Morgan basis), so it is Arora–Barak's `SIZE` up to the inputs
  ([definition](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Circuit/Boolean/PPoly.lean#L60-L65)).
* The bound holds infinitely often, not almost everywhere: `L ∉ SIZE s` means one length is too hard,
  and the additive `C` makes it infinitely many.
* `SH` ([definition](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/FineGrained/SatisfiabilityHypothesis.lean#L50-L56)),
  `ENP` ([definition](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/Classes/Oracle/Exponential.lean#L126-L129)) and
  `SIZE` are cslib-frontier's own, imported unchanged.

The OpenAI form follows through the
[Weak ETH Square](https://github.com/borkchop/weak-eth-square)'s `SH ↔ OAI.WeakETH`:

```lean
theorem SHWinWin.oaiWeakETH_or_ENP_superlinear :
    OAI.Computability.MultitapeWeakETH.WeakETH ∨ ∃ j : ℕ, 1 ≤ j ∧ ∃ L : Language Bool,
      (L : Set (List Bool)) ∈ ENP encBits ∧ ∀ C : ℕ, L ∉ SIZE (fun n => C * budget j n + C)
```

## Axioms and replay

`#print axioms` on both theorems reports `[propext, Classical.choice, Quot.sound]`.
An independent replay on a second machine (same pins, Lean v4.37.0-rc1) compiled `SHWinWin.lean`
with no errors and the same axioms.

## How it works

* **(a)** Without SH, 3-SAT has a power-saving algorithm (`SH_iff_KSAT`). Tseitin's
  transformation then gives CircuitSAT a `2^(C·(size+1)^p)` algorithm, with p < 1.
* **(b)** That algorithm becomes a total CircuitSAT decider with an explicit time bound.
* **(c)** The budget `n·⌊n^{1/j}⌋` is polynomial-time computable. When `(1 + 1/j)·p < 1`, the
  decider's time on circuits of size `O(n^{1 + 1/j})` is eventually below `2^(n/4)`.
* **(d)** Williams's witness-circuit argument then applies, adapted from cslib-frontier's
  `LinearSize.lean` with this budget and this decider. If the witness language had circuits of size
  `C·budget j n + C`, a language outside `NTIME(2^n / (n+1)^k)` would fall inside it,
  contradicting the fine nondeterministic time hierarchy.

## Why it matters

cslib-frontier already proves, unconditionally in Lean, that `E^NP` needs `c·n·√(log n)` gates (full binary basis)
infinitely often (`Cslib.Complexity.exists_mem_ENP_frequently_lt_circuitComplexity`, Corollary 1.4 of
OpenAI's ETH refutation, which is not yet peer-reviewed). A power speedup for SAT, an algorithm
running in time `2^(n^p)` for some p < 1, would push this to `n^{1+δ}`. (Such an algorithm would
refute ETH as well; refuting ETH alone is not enough.) The proof does not use
OpenAI's unreviewed ETH refutation.

## Prior work

This is not a new theorem on paper. It is a power-saving instance of Williams' algorithmic method:

* R. Williams, "Improving exhaustive search implies superpolynomial lower bounds" (STOC 2010),
  Theorem 6.1: faster circuit-satisfiability algorithms give circuit lower bounds for `E^NP`.
* H. Jahanjou, E. Miles and E. Viola, "Local reductions" (ICALP 2015), Corollaries 2–3: the
  quasi-linear reductions that make such tradeoffs tight.
* The MIT Hardness Group, "ETH is Dead, Long Live SH" (arXiv:2611.02650): the Satisfiability
  Hypothesis and its equivalence with Weak ETH.

To our knowledge, this repository is the first machine-checked proof of the statement in this SH /
Weak ETH form.

## Build

```
lake exe cache get
lake build
```

## Credits

* Samuel Schlesinger and Olivia Daniels: `LinearSize.lean` in cslib-frontier, adapted for (d).
* Erik Demaine and the cslib-frontier authors.
* The MIT Hardness Group: the Satisfiability Hypothesis, formalized in cslib-frontier as
  `SH_iff_KSAT` and `SH_iff_WeakETH`.
* R. Williams: the algorithmic method.
* OpenAI: the multitape Weak ETH definitions.
* Anthropic: the Groundwork / PolyT toolkit (via weak-eth-bridge-palomar).

Written with AI assistance (Claude Code), with research support from Grok.

Related: [borkchop/weak-eth-square](https://github.com/borkchop/weak-eth-square),
[borkchop/weak-eth-bridge-palomar](https://github.com/borkchop/weak-eth-bridge-palomar),
[cslib-frontier#8457](https://github.com/cslib-community/cslib-frontier/issues/8457).

License: Apache-2.0 (see `LICENSE` and `NOTICE`).
