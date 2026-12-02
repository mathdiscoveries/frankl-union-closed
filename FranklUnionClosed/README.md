# `FranklUnionClosed`: Pure-Kernel Lean 4 Formalization of Picard-`FC` Theory, Exact Minimax Floors, Codimension-2 Dual Certificates, and the Cross-Fiber Seesaw Barrier

**Author:** Tyler B. Hughes  
**Disclosure:** AI systems generated and checked this Lean 4 formalization. **No human mathematician has yet refereed the proof.**  
**Scope:** Structural partial results on Frankl's 1979 union-closed sets conjecture (`FC`-families, Picard directed-closure bounds, minimax floors on `UCM`/`UCM_+`, solver-free codimension-2 refutations at $k = 8, 9$, and cross-fiber pure-trace lower bounds). This library does **not** prove or disprove Frankl's 1979 conjecture.

---

## Verification Summary & Claim Coverage

- **Lean toolchain:** `leanprover/lean4:v4.35.0` (Mathlib `v4.35.0`, default kernel `maxRecDepth` / `maxHeartbeats`).
- **Pure-kernel structure:**
  - `FranklUnionClosed` library (`364` public declarations across `Basic.lean`, `PicardAndSteiner.lean`, `MinimaxAndCodim2.lean`, and `CrossFiberSeesaw.lean`, all `#check @...` and `#print axioms ...` audited in `FranklUnionClosed/Verify.lean`).
  - Palomar Comparator package (`Challenge.lean`, `Solution.lean`, `comparator.json`) exposing **78 compared theorems** across Foundations and Theorems 1–3, plus `FranklUnionClosed/Sanity.lean` (`208` public named sanity theorems: `56` non-vacuity witnesses matching all `56/56` kernel binder-bearing compared theorems and `76` affirmative + `76` negative definition tests covering all `76/76` public definitions, with `22/78` compared theorems kernel binder-free).
  - **Zero** `sorry` (outside `Challenge.lean` stubs), `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`), or kernel-limit overrides. Every proved declaration depends only on a subset of `{propext, Classical.choice, Quot.sound}`.
- **Main-result claim coverage:**
  - **10 of 10 main proved sub-claims in Lean 4 pure kernel (100%)** and 100% exposed in Palomar `Challenge.lean` / `Solution.lean` / `comparator.json`.
  - **Theorem 3(a) full closure:** Pure-trace union-closure, cross-fiber shift inclusion $m(Y) \le m(Y \cup Z)$, superlevel upset layer-cake monotonicity, upset-Frankl for every Boolean cube $2^W$ of arbitrary dimension $|W| \ge 1$, upset-Frankl for every singleton-bearing union-closed base, and the structural proof `upset_frankl_card_universe_le_four` covering every non-trivial union-closed base with $|U(\mathcal{G}_0)| \le 4$ (specializing to all `60` bases on $|W| = 3$ via `upset_frankl_all_w3_bases` and all `2,479` bases on $|W| = 4$ via `upset_frankl_all_w4_bases`, alongside `upset_frankl_all_w3_bases_bitmask`) are all proved inside the pure Lean 4 kernel (`CrossFiberSeesaw.lean`).
  - **External literature cited for comparative context (not reproved here):** Balla's asymptotic bound $s_k \ge \frac{\log_2 k}{2k}$ (`arXiv:1106.0369`, Theorem 3), Pulaj's linear formula $\operatorname{FC}(3, k) = \lfloor k/2 \rfloor + 1$ (`2021`/`2023`), and the `431/879` frequency ratio of the external `293`-set coatom witness `moduleA293` (see `../BARRIERS.md`).

---

## Module Architecture

| File | Lines | Public Decls | Contents |
|---|---:|---:|---|
| `lean/FranklUnionClosed.lean` | 11 | 0 | Root umbrella import for all four library modules |
| `lean/FranklUnionClosed/Basic.lean` | 2,079 | 156 | Union-closed families, Frankl equivalence, `IsMod` / `IsUCM` / `IsUCMPlus` / `IsFC`, Poonen averaging (`weightedAvg_ge_half_implies_frankl`), Farkas dual engine (`exists_ratio_le_of_farkas`), $S_k$-permutation invariance, `BTree` / `ArcTree` sparse Picard flow certifier |
| `lean/FranklUnionClosed/PicardAndSteiner.lean` | 3,411 | 113 | Theorem 1(a) upper-layer dichotomy & closed-form flow; Theorem 1(b) all-$k$ exact 3-set star minimax formula $c_{\operatorname{Mod}}(\mathcal{S}_k) = c^*(k)$, quadratic separation $\operatorname{FC}_{\operatorname{Mod}}(3, k) \ge \binom{k-1}{2} + 1$, exact $\operatorname{FC}_{\operatorname{Mod}}(3, 4) = 4$ and $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$; Theorem 1(c) Fano $\operatorname{STS}(7)$ vs affine $\operatorname{AG}(2, 3) = \operatorname{STS}(9)$ phase transition |
| `lean/FranklUnionClosed/MinimaxAndCodim2.lean` | 4,159 | 47 | Theorem 2(a) spanning-base monotonicity, exact $c_{\operatorname{Mod}}(\{\emptyset, [k]\}) = \frac{2}{k+2}$, uniqueness for $k \ge 3$, tie at $k = 2$; Theorem 2(b) all-$k$ subcube bounds and all `14` exact minimax values of $c_{\text{Poonen}}$ and $c_{\text{Poonen}}^+$ for $k = 2..8$; Theorem 2(c) solver-free $k = 8$ 5-orbit Farkas certificates & $\operatorname{FC}(6, 8) \ge 26$, $k = 9$ 173-set `86/173` refutation of $\mathcal{U}_{7,9}$, coatom cutoff $k = 5$ vs $k = 6$ |
| `lean/FranklUnionClosed/CrossFiberSeesaw.lean` | 1,629 | 48 | Theorem 3(a) pure-trace $\mathcal{G}_0$ decomposition, shift monotonicity, upset layer-cake bound, Boolean cubes, singleton bases, complete $|U(\mathcal{G}_0)| \le 4$ structural proof (covering all $|W|=3$ & $|W|=4$ bases); Theorem 3(b) two-regime seesaw bound, universal $\operatorname{UCM}(\{\emptyset, [3]\})$ spectrum, all-$|\mathcal{F}|$ bounds $9|\mathcal{F}| < 16 M_0$ and $9|\mathcal{F}| < 128|\mathcal{G}_0|$; Theorem 3(c) unconditional all-universe minimality $|\mathcal{F}| \ge 19$ and certified witnesses $\mathcal{F}_{19}, \mathcal{F}_{21}, \mathcal{F}_{29}$ |
| `lean/FranklUnionClosed/Sanity.lean` | 814 | — | `208` public named sanity theorems (`56` non-vacuity witnesses + `76` affirmative + `76` negative definition tests) for `Challenge.lean` |
| `lean/FranklUnionClosed/Verify.lean` | 754 | 0 | Exhaustive `#check @...` and `#print axioms ...` audit of all `364` public declarations |
| `lean/Challenge.lean` / `Solution.lean` | 857 / 19 | 78 | Standalone Palomar Comparator specification (`76` frozen public definitions, `78` compared theorems) and re-export (`13,733` lines total across `9` `.lean` files) |

---

## Verified Main Theorems

### Foundation (`Basic.lean`)
- `frankl_three_formulations_equiv`: equivalence of empty-normalized, nonempty-set, and standard union-closed formulations of Frankl's property.
- `weightedAvg_ge_half_implies_frankl` & `isFC_of_ucmLowerBound_half` / `isFC_of_modLowerBound_half`: Poonen's rational weighting criterion for `FC`-families and the relaxation chain `ModLowerBound B (1/2) → UCMLowerBound B (1/2) → IsFC B`.
- `exists_ratio_le_of_farkas` & `ucmUpperBound_of_farkas` / `modUpperBound_of_farkas`: finite positive-integer Farkas certificate soundness across all simplex weights $w \in \Delta_{k-1}$.
- `sum_eInt_nonneg_of_verifySparsePicardFlow` & `sum_eInt_nonneg_of_verifyArcTreePicardFlow`: pure-kernel binary-tree (`BTree` / `ArcTree`) directed-closure flow verifier over $2^k$ nodes.

### Theorem 1 (`PicardAndSteiner.lean`)
- **Theorem 1(a) — All-$k$ Picard Upper-Layer Dichotomy & Explicit Flow:**
  - `upperLayer_picard_dichotomy`: for all $k \ge 2$ and $1 \le r \le k$, `ModLowerBound (upperLayer k r) (1 / 2) ↔ r ≤ k / 2 + 1`.
  - `picard_fc_of_contains_middle_layer`: constructive Picard-flow proof of Gao & Yu's (1998) sufficiency: any union-closed family containing $\emptyset$ and $\binom{[k]}{\lfloor k/2 \rfloor + 1}$ satisfies `HasExactModValue B (1 / 2) ∧ IsFC B`.
- **Theorem 1(b) — All-$k$ Exact 3-Set Star Value & Quadratic Separation:**
  - `star3_hasExactModValue`: for every $d = k - 1 \ge 3$ (all $k \ge 4$), exact equality `HasExactModValue (star3Closure d) (cStar d)` where $c^*(k) = \frac{(d - 1) 2^d - d^2 + d}{(d - 1) 2^{d+1} - 2d^2 + 2d + 1} < \frac{1}{2}$ (extending the $k = 4..9$ finite flow certifications to all $k \ge 4$).
  - `star3_exact_values_k4_to_k9`: certified exact values `10/21, 36/73, 108/217, 290/581, 726/1453, 1736/3473` for $k = 4, \dots, 9$.
  - `fcMod_3_quadratic_separation`: for all $k \ge 3$, $\operatorname{FC}_{\operatorname{Mod}}(3, k) \ge \binom{k - 1}{2} + 1$.
  - `fcMod_3_4_exact` & `fcMod_3_5_exact` (with `b7_hasExactModValue : HasExactModValue b7Closure (41 / 83)`): exact $\operatorname{FC}_{\operatorname{Mod}}(3, 4) = 4$ and $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$.
- **Theorem 1(c) — Sparse Steiner Triple System Phase Transition:**
  - `steiner_sts7_vs_sts9_phase_transition`: Fano plane $\operatorname{STS}(7)$ (`7` lines, `37`-set closure, `0` 4-sets, `121`-set complement of the `7` hyperovals) satisfies `HasExactModValue fanoClosure (60 / 121)` (`¬ ModLowerBound fanoClosure (1 / 2)`) while still satisfying `HasExactUCMValue fanoClosure (1 / 2)` and `IsFC fanoBlocks`; by contrast, affine plane $\operatorname{AG}(2, 3) = \operatorname{STS}(9)$ (`12` lines on `Fin 9`, `ag23_is_steiner_triple_system`, closure size `197` via `ag23_closure_size_197`) satisfies `HasExactModValue ag23Blocks (1 / 2)` and `IsFC ag23Blocks` via a pure-kernel staged `ArcTree` flow (`ag23_flow_verified`).

### Theorem 2 (`MinimaxAndCodim2.lean`)
- **Theorem 2(a) — Universal Monotonicity & Exact All-$k$ Picard Floor:**
  - `spanning_base_monotone`: `baseMin k = {∅, univ}` minimizes `c_Mod`, `c_Poonen`, and `c_Poonen^+` over all spanning union-closed bases with $\emptyset \in B$.
  - `baseMin_hasExactModValue`: for all $k \ge 2$, `HasExactModValue (baseMin k) (2 / (k + 2))`.
  - `baseMin_unique_mod_minimizer` ($k \ge 3$) & `k2_spanning_base_mod_tie` ($k = 2$).
- **Theorem 2(b) — Exact Minimax Spectrum ($k = 2..8$):**
  - `baseMin_ucmUpperBound_subcube`, `baseMin_ucmPlusUpperBound_subcube`, `baseMin_ucmPlusUpperBound_full`: all-$k$ upper bounds.
  - `minima_spectrum_k2_to_k8`: pure-kernel proofs of all `14` exact minimax values for $k = 2..8$:
    - $c_{\text{Poonen}}(\{\emptyset, [k]\}) = s_k$: `1/2, 4/9, 2/5, 9/25, 1/3, 19/63, 5/18`.
    - $c_{\text{Poonen}}^+(\{\emptyset, [k]\})$: `2/3, 4/7, 1/2, 17/40, 3/8, 19/56, 5/16`.
- **Theorem 2(c) — Solver-Free Codimension-2 Dual Certificates ($k = 8, 9$) & Coatom Cutoff:**
  - `k8_five_orbits_farkas_certs`: pure-integer subcube Farkas upper bounds `2369/4741` ($3K_2$), `2959/5922` ($P_3 + K_2$), `987/1975` ($K_{1,3}$), `893/1787` ($P_4$), and `2707/5420` ($K_3$), all strictly below $1/2$.
  - `k8_eight_coatom_only_suffices`: states `¬ IsFC (k8SixSets G)` across all 5 canonical missing-3-edge graphs, proved in `MinimaxAndCodim2.lean` using only the 8 coatom subcubes.
  - `k8_three_edge_graph_classification` & `k8_all_25_sixSets_not_isFC`: every 25-element family of 6-subsets of `Fin 8` satisfies `¬ IsFC T` (reproving $\operatorname{FC}(6, 8) \ge 26$ without an external MIP/LP solver).
  - `k9_u79_moduleA173_refutation` & `k9_moduleA293_comparison`: explicit 173-set $\mathbb{Z}_9$-symmetric module `moduleA173` (`9` shifts, total size `1557`, uniform atom frequency `774`, exact ratio `86/173 < 1/2`, `120` fewer sets per module than the 293-set coatom module `moduleA293`), proving `¬ IsFC (upperLayer 9 7)` and `¬ IsFC` for $\binom{[9]}{7}$.
  - `k5_coatoms_isFC` & `k6_coatoms_not_isFC`: exact coatom cutoff (`IsFC (upperLayer 5 4)`, while `6` shifts of the 38-set `moduleA38` give `111/228 = 37/76 < 1/2` and `¬ IsFC (upperLayer 6 5)`).

### Theorem 3 (`CrossFiberSeesaw.lean`)
- **Theorem 3(a) — Pure-Trace Decomposition & Upset Layer-Cake Bound:**
  - `pureTrace_isUnionClosed`, `fiber_subset_union_pureTrace`, `fiberCard_mono_on_pureTrace`, `superlevel_isUpset_and_isUnionClosed`, `pureTrace_upset_layer_cake`.
  - `upset_frankl_boolean_cube` (all Boolean cubes $2^W$ of arbitrary finite size), `upset_frankl_of_singleton_mem` (all singleton-bearing bases), and `upset_frankl_card_universe_le_four` (structural proof covering every non-trivial union-closed base with $|U(\mathcal{G}_0)| \le 4$, specializing to `upset_frankl_all_w3_bases` for all `60` $|W| = 3$ bases and `upset_frankl_all_w4_bases` for all `2,479` $|W| = 4$ bases, alongside `upset_frankl_all_w3_bases_bitmask`).
- **Theorem 3(b) — Size-Independent Two-Regime Cross-Fiber Seesaw:**
  - `two_regime_seesaw_bound`, `two_regime_seesaw_M0_lower`, `ucm3_complete_spectrum` (universal characterization over all `A` in $\operatorname{UCM}(\{\emptyset, [3]\})$), and `k3_seesaw_constant_fraction` (`9 * F.card < 16 * M0 F ∧ 9 * F.card < 128 * (pureTrace F).card` unconditionally for all $W$ and all $|F|$).
- **Theorem 3(c) — Unconditional All-Universe 19-Set Minimality & Sharp Witnesses:**
  - `pairwise_excess_k3_forces_empty_and_singleton` & `all_universe_minimality_19`: over every finite universe `Fin 3 ⊕ W`, any union-closed extension `F` of `baseMin 3` with `∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card` forces `fiber F ∅ = baseMin 3`, `Zmax ∈ pureTrace F`, `Zmax ≠ ∅`, `fiber F Zmax = Finset.univ`, at least `3` negative-excess fibers (`twoS3 (fiber F Y) < 0`), and `19 ≤ F.card`.
  - `witnessF19_certified` (`19` sets, inside degrees `9`, outside degrees `14`), `witnessF21_certified` (`21` sets, inside degrees `10`; `witnessF21Spec` encodes a shared 5-set negative-surplus fiber via `(213, 3)`), and `witnessF29_certified` (`29` sets on `Fin 3 ⊕ Fin 7`, inside degrees `14`, global top fiber size `1`, pure-trace maximum fiber size `8`).

---

## Reproducing the Build & Pure-Kernel Audit

From the `lean/` directory of the repository:

```bash
lake build FranklUnionClosed FranklUnionClosed.Verify FranklUnionClosed.Sanity Solution
```

---

## Prior Work & Attribution

This formalization builds on the published literature on Frankl's 1979 union-closed sets conjecture and `FC`-families:
- **P. Wójcik (1992),** *Discrete Math.* 105, 259–267 (minimal density $s_k$ for $\{\emptyset, [k]\}$, exact subcube values through $k \le 10$).
- **B. Poonen (1992),** *J. Combin. Theory Ser. A* 59, 253–268, with Vaughan/Poonen errata (averaging theorem and `FC`-family characterization).
- **W. Gao & H. Yu (1998),** *Ars Combin.* 49, 280–288 (`FC` sufficiency for upper layers $\mathcal{U}_{r, k}$ with $k \ge 2r - 2$).
- **R. Morris (2006),** *J. Combin. Theory Ser. A* 113, 368–380 (`FC`-families of 3-sets and small $k$).
- **I. Balla (2011),** `arXiv:1106.0369` (Theorem 3: $s_k \ge \frac{\log_2 k}{2k}$).
- **J. Pulaj (2020, 2021)** and **J. Pulaj & K. Wood (`arXiv:2301.01331v2`)** (cutting-plane `FC` certificates, $\operatorname{FC}(3, k) = \lfloor k/2 \rfloor + 1$, $\operatorname{FC}(6, 8) = 26$, and non-`FC` status of $\binom{[9]}{7}$).
- **`dabeeruhlaq12-cell/frankl-upper-layers`** (`2026-11-18`, uniform-averaging upper-layer cutoffs and the 293-set coatom witness $431/879 < 1/2$ on $\mathcal{U}_{7,9}$).
- **`cyberlinkz/frankl-zero-illusion-lean4`** (`2026-10-16`, top-fiber analysis on $k = 3$ extensions).
