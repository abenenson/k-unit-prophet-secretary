# Beating the correlation gap in k-unit prophet secretary

[![Lean CI](https://github.com/abenenson/k-unit-prophet-secretary/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/abenenson/k-unit-prophet-secretary/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/k-unit-prophet-secretary)](https://github.com/abenenson/k-unit-prophet-secretary/releases/latest)

Independent nonnegative offers with known laws arrive in uniformly random
order. A policy sees the current label and price, then decides
immediately whether to spend one slot. The prophet knows all the prices and
takes the best subset of at most $k$ labels. Equal prices at different labels
count separately. The benchmark is the expected sum of those selected prices.

The online guarantees hold for **arbitrary laws with finite expected top-k
sum**, including unbounded, continuous and atomic laws. For finite-support laws, the
proof shows that gates ignoring the current label attain the two improved
random-order guarantees. Their private clock uses the arrival index and
private randomness. The proofs establish existence under known laws.

The [paper](paper/kunit-prophet-secretary.pdf) explains the proofs and maps
each theorem to its Lean declarations. The [LaTeX source](paper/kunit-prophet-secretary.tex)
is included.

## Guarantees

### Static baseline

[Arnosti and Ma](https://doi.org/10.1287/opre.2022.2419) proved that the
correlation-gap factor $\gamma_k = 1-e^{-k}k^k/k!$ is the best worst-case
guarantee for static thresholds. For each $k \ge 1$, this library formalizes
their lower bound for finite-support laws. A single cutoff and a
common tie probability, with a fresh independent draw per offer,
can attain at least $\gamma_k$ times the benchmark
([`static_cutoff`](KUnitProphet/Static.lean)), giving the same guarantee for
the online optimum (`static_bound`). For general laws the online guarantee
is [`static_bound_general`](KUnitProphet/GeneralResults.lean).

### New results

A policy that adapts to time and remaining capacity improves the static guarantee,
answering [ORdős problem 060](https://ordos-problems.github.io/problems/kunit-prophet-correlation-gap-random-order.html).
For every $k \ge 2$, [`direct_gain_general`](KUnitProphet/Direct/Result.lean) proves

$$
\mathrm{online}(I,k) \ge
\left(\gamma_k + \frac{10^{-4}}{\sqrt{k}}\right)\mathrm{prophet}(I,k).
$$

The improvement over $\gamma_k$ is strict whenever the benchmark is positive
(`strict_gain_general`). For **two slots**, [`two_slot_general`](KUnitProphet/GeneralResults.lean)
proves the stronger factor **0.73206**, compared with
$\gamma_2 = 1-2e^{-2} \approx 0.72933$. For finite support, the corresponding
theorems are [`direct_gain`](KUnitProphet/Direct/Result.lean) and
[`two_slot`](KUnitProphet/TwoSlot.lean). The finite-support witness in
`two_slot_gate` uses at most two date buckets.

### A two-slot upper bound

On one explicit instance with **402 labels**, even the optimal two-slot
policy has ratio below **0.8315**. The expected
top-two sum is positive. [`two_slot_example_bound` and `two_slot_example_bound_general`](KUnitProphet/TwoSlotExample/Result.lean)
prove this in the finite and general models, respectively.

Two labels always pay 42 and 59. The other 400 labels draw independently
from the same lottery, with probabilities given by the weights divided by 40000.

| Price | 0 | 74 | 77 | 91 | 104 | 119 | 136 | 10000 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Weight | 39826 | 37 | 36 | 23 | 23 | 24 | 30 | 1 |

All labels arrive in a uniform random order, including those with zero price.
The [online identity](KUnitProphet/TwoSlotExample/Online.lean) sums over the next
label and takes the better action after observing its price. The
[offline identity](KUnitProphet/TwoSlotExample/Offline.lean) integrates the two
largest realized prices. The online and offline values have respective
unreduced denominators $402! \cdot 40000^{400}$ and $40000^{400}$. The kernel checks the strict
comparison using [integer arithmetic](KUnitProphet/TwoSlotExample/Certificate.lean).

### The two-slot constants

Take the infimum of the optimal ratio over all finite label counts and all
instances with positive benchmark. For finite support (`twoSlotConstant`)
and for general laws (`General.twoSlotConstant`), the infima coincide by
[`two_slot_constant_eq_general`](KUnitProphet/TwoSlotConstant.lean) and lie in
$[0.73206, 0.8315)$. See [`two_slot_constant_bounds` and
`two_slot_constant_bounds_general`](KUnitProphet/TwoSlotConstant.lean).

### Separation from identical laws

For two slots and identical laws, [`iid_two_slot_general`](KUnitProphet/IID/Result.lean)
guarantees at least **5/6** of the benchmark at every horizon.
Taking the infimum over this subclass with positive benchmark gives
`General.iidTwoSlotConstant`. The theorem [`two_slot_separation`](KUnitProphet/IID/Result.lean)
proves

$$
 C_{\mathrm{PS}}^{(2)} < \frac{8315}{10000} < \frac{5}{6} \le C_{\mathrm{IID}}^{(2)}.
$$

The [finite proof](KUnitProphet/IID/Finite.lean) compares Bellman increments
with a [rational certificate](KUnitProphet/IID/Certificate.lean) for price
layers. Rounding all labels by the same map preserves identical laws.

## Proof guide

* [The finite model](KUnitProphet/Model.lean) defines the online value as the supremum
  over policies with full recall. The gate in `direct_gate` uses only a private
  date bucket, remaining capacity and the observed price. [`Gate.sorted_dates`](KUnitProphet/Dates.lean)
  equates its reward with that of independent bucket assignments to labels
  and uniform arrival order within each bucket.
* [Finite calibration](KUnitProphet/Calibration.lean) uses a Poisson tangent
  bound, equalization and padding by zero trials. The Archimedean property
  removes the finite padding error.
* [The uniform bound](KUnitProphet/Direct/Result.lean) starts from a calibrated
  cutoff. If it falls short, a low cutoff permits a [random veto](KUnitProphet/Direct/Veto.lean)
  on the cheapest qualifying offers. A higher cutoff supplies [late candidates](KUnitProphet/Direct/Bands.lean)
  at or just below the cutoff.
* For the late candidates, [`Direct.tag_pass`](KUnitProphet/Direct/Pass.lean)
  bounds the probability of actual selection. [`Direct.tag_loss`](KUnitProphet/Direct/Exchange.lean)
  averages over dates and ranks at fixed marks, so the [reward comparison](KUnitProphet/Direct/Reserve.lean)
  charges displaced offers at their own prices.
  [Six integer rows](KUnitProphet/Direct/Rows.lean) certify one late bucket for
  $2 \le k \le 255$ through a [uniform bound on each interval](KUnitProphet/Direct/Small.lean).
  For $k \ge 256$ the rule uses $k$ [late buckets](KUnitProphet/Direct/Large.lean)
  and an [exponential tail bound](KUnitProphet/Direct/Tilt.lean).
* [The general model](KUnitProphet/General.lean) defines the online value
  recursively. Each step draws a uniform unseen label and an independent
  offer from its law. [`reward_eq_eval`](KUnitProphet/FiniteBridge.lean)
  proves agreement with the permutation average for every policy when the
  laws have finite support. For general laws,
  [`General.reward_eq_pi`](KUnitProphet/GeneralFaithfulness.lean) proves
  the same identity for every Borel policy with full recall.
  [`General.online_eq_pi`](KUnitProphet/GeneralFaithfulness.lean) identifies
  the online value with the supremum of these expected payoffs. Each policy
  is fixed before the arrival order and the independent offers are drawn.
  A [Borel threshold policy](KUnitProphet/Borel.lean) attains the supremum
  by [`General.online_eq_optimal_pi`](KUnitProphet/GeneralFaithfulness.lean).
* [Dyadic rounding](KUnitProphet/Dyadic.lean) truncates each offer and rounds
  it down to a finite grid. The expected top-k sums increase to the general
  benchmark, and the rounded online values are bounded by the general optimum.
  [`transfer`](KUnitProphet/Transfer.lean) carries any uniform lower bound
  across this approximation. `General.limit_online` also proves convergence
  of the online values.

## References

* Nick Arnosti and Will Ma, [Tight Guarantees for Static Threshold Policies in the
  Prophet Secretary Problem](https://doi.org/10.1287/opre.2022.2419), *Operations
  Research* 71 (2023), 1777–1788. [Theorems 1 and 2](https://arxiv.org/pdf/2108.12893#page=4)
  give the tight static factor. [Appendix B.2](https://arxiv.org/pdf/2108.12893#page=34)
  supplies the two-variable optimization behind the Bernoulli equalization.
* Shuchi Chawla, Nikhil Devanur and Thodoris Lykouris, [Static Pricing for
  Multi-unit Prophet Inequalities](https://doi.org/10.1287/opre.2023.0031),
  *Operations Research* 72 (2024), 1388–1399. Their work on utilization and
  the probability of selling out gives a related equalization argument.
* Qiqi Yan, [Mechanism Design via Correlation Gap](https://doi.org/10.1137/1.9781611973082.56),
  SODA 2011, pp. 710–719. This gives the correlation-gap calculation for k-unit allocation.
* Hossein Esfandiari, MohammadTaghi Hajiaghayi, Vahid Liaghat and Morteza Monemizadeh,
  [Prophet Secretary](https://doi.org/10.1137/15M1029394), *SIAM Journal on Discrete
  Mathematics* 31, no. 3 (2017), pp. 1685–1701. This introduced the random-order model for one slot.

## Use from another Lean project

Use Lean `v4.36.0` with Mathlib at
[`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
Add the package to `lakefile.toml`.

```toml
[[require]]
name = "kunit_prophet"
git = "https://github.com/abenenson/k-unit-prophet-secretary"
rev = "v1.0.0"
```

Import the library `KUnitProphet`. The capacity in `General.Instance n k`
determines which top sum must be integrable.

```lean
import KUnitProphet
open KUnitProphet

example {n : ℕ} (I : General.Instance n 2) :
    (73206 / 100000 : ℝ) * General.prophet I ≤ General.online I :=
  two_slot_general I
```

## Build and verify

Mathlib is the only direct Lean dependency. The verification script requires
`python3` to check the axiom reports and paper citations. From a fresh clone
with the pinned Lean toolchain, fetch the Mathlib cache and run the check.

```sh
lake exe cache get
bash scripts/check.sh
```

The check treats warnings as errors and audits the declarations in
[Verify.lean](Verify.lean). It also checks the declarations cited in the paper
against the axiom reports. With Mathlib already cached and six Lean threads,
one clean build and verification run took 5 minutes 28 seconds and used
3.34 GiB of RAM at peak.

Licensed under the [Apache License, Version 2.0](LICENSE).
