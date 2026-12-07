# Verified ZeroTrace SGX Data-Oblivious Memory & Recursive ORAM in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-zerotrace/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-zerotrace/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *ZeroTrace: Oblivious Memory Primitives from Intel SGX* by Sajin Sasy, Sergey Gorbunov, and Christopher W. Fletcher (NDSS 2018 / [IACR ePrint 2017/549](https://eprint.iacr.org/2017/549)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **ZeroTrace** (19 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Branchless `CMOV` Algebra (`BranchlessCMOVSelect.lean`)**: Proves `cmov 1 a b = a`, `cmov 0 a b = b`, and oblivious conditional swap `(cmov c y x, cmov c x y)` conserving `{x, y}` without data-dependent branches!
- **Trace-Invariant Linear Stash Update (`LinearStashObliviousScan.lean`)**: Proves that scanning a stash with `slot' i := cmov (i == target) newVal (slot i)` updates `slot target = newVal`, leaves every `i ≠ target` untouched, and executes the exact same `S`-address read/write sequence `[0, 1, ..., S-1]` for any `target1 ≠ target2`!
- **Exponential Position-Map Compression (`RecursivePosMapCompression.lean`)**: Proves `N / (c ^ d)` shrinks exponentially so `d = 5` levels with packing factor `c = 16` compress `2^{20}` blocks into `1` enclave register (`2^20 / 16^5 = 1`)!
- **SGX Page-Fault Early-Exit Leak Counterexample (`ZeroTraceSoundnessExtractor.lean`)**: Formalizes how standard Path ORAM stash code with `if slot[i].id == req then break` executes `i + 1` memory accesses—leaking the exact secret stash index `i` (`i_1 + 1 ≠ i_2 + 1`) to an untrusted SGX host OS monitoring cache/page accesses!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Arithmetic/bitwise branchless `cmov(cond, x_true, x_false) := cond * x_true + (1 - cond) * x_false` executing fixed instruction traces | `cmov_one_selects_left`, `cmov_zero_selects_right`, `oswap_conserves_sum_for_any_c`, `oswap_boolean_exact_cases`, `oswap_involutive_for_boolean` | [`BranchlessCMOVSelect.lean`](VerifiedZeroTrace/BranchlessCMOVSelect.lean) |
| Full-stash linear CMOV scan reading & updating target block `addr*` while touching identical memory addresses `[0..S-1]` regardless of hit index | `cmov_implements_obliviousWrite`, `obliviousWrite_hits_target`, `obliviousWrite_preserves_other_slots`, `accessTrace_identical_for_all_targets`, `accessTrace_length_constant_S` | [`LinearStashObliviousScan.lean`](VerifiedZeroTrace/LinearStashObliviousScan.lean) |
| ZeroTrace's recursive `c`-ary position-map hierarchy shrinking enclave SRAM footprint from `N` entries to `N / c^d ≤ stashRegs` | `single_recursion_step_shrinks_map`, `concrete_5_level_posmap_fits_1_register`, `packed_posmap_address_decomposition`, `sub_offset_in_bounds`, `recursive_depth_logarithmic_vs_linear_map` | [`RecursivePosMapCompression.lean`](VerifiedZeroTrace/RecursivePosMapCompression.lean) |
| Early-exit stash search page-fault / cache-line timing leak (`steps = idx + 1` leaks exact stash index to untrusted OS!) vs. constant-step `S` scan | `early_exit_stash_search_leaks_exact_slot_index`, `signed_minus_one_selector_corrupts_cmov`, `full_stash_scan_hides_index_zero_vs_last`, `normalized_bitmask_zero_or_one` | [`ZeroTraceSoundnessExtractor.lean`](VerifiedZeroTrace/ZeroTraceSoundnessExtractor.lean) |

Total machine-checked declarations audited: **19** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Untrusted Host OS Learns Secret Stash Recency From Early-Exit Loop Termination ([`ZeroTraceSoundnessExtractor.lean`](VerifiedZeroTrace/ZeroTraceSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Classical ORAM hides **external** untrusted-DRAM block addresses while treating the client CPU as a black box; inside Intel SGX, the host OS observes intra-enclave cache lines and branch lengths, so a non-oblivious client stash lookup `break on match` leaks recency (`most recently accessed block sits at stash index 0 vs 63`)!
   - **Our Solution**: We formalize this exact `earlyExitSteps idx1 ≠ earlyExitSteps idx2` side-channel distinguisher and prove constant trace length `obliviousSteps S idx1 = obliviousSteps S idx2 = S` under ZeroTrace's full-stash `CMOV` sweep.
2. **Corrupted Output When `CMOV` Selector `cond ∉ {0, 1}` ([`BranchlessCMOVSelect.lean`](VerifiedZeroTrace/BranchlessCMOVSelect.lean))**:
   - **Open Problem During Verification**: Arithmetic `cond * a + (1 - cond) * b` with `cond = -1` (e.g., signed C comparison `-1` instead of `1`!) outputs `-a + 2b ≠ a`!
   - **Our Solution**: We exhibit this signed `-1` selector bug witness and enforce normalized `{0, 1}` flags!

## Scope

This repository mechanizes branchless `CMOV` selection/swaps, trace-invariant linear stash scans, recursive position-map compression, and SGX early-exit side-channel defenses of ZeroTrace.

## Axiom Audit

[`VerifiedZeroTrace/Audit/Axioms.lean`](VerifiedZeroTrace/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedZeroTrace/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_zerotrace,
  author       = {Xu, Hao},
  title        = {{Verified ZeroTrace}: A {Lean~4} Formalization of Branchless Constant-Time Multiplexers, Recursive Position-Map Compression, Stash-Scan Trace Invariance, and Branch-Dependent Cache Side-Channel Contrasts},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-zerotrace}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *ZeroTrace: Oblivious Memory Primitives from Intel SGX* by Sajin Sasy, Sergey Gorbunov, and Christopher W. Fletcher (NDSS 2018 / [IACR ePrint 2017/549](https://eprint.iacr.org/2017/549)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
