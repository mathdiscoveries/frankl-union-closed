# Blind first reading: `FranklUnionClosed` (module `Challenge`)

Seat: lean-auditor-blind, family anthropic, harness claude, model `claude-opus-5-5`.
Only input: `fidelity-packet.json`. No paper, ledger, README or proof file was read.

## 1. Packet identity

| Item | Value |
|---|---|
| Canonical packet SHA-256 (recomputed) | `804ad6ea56f99acd9a2b9954a4b6a61c86cb1cacc01aa5a2df35f4a627047074` (matches) |
| Raw file SHA-256 (recomputed) | `68f0b2e0cca5b0a75e580229e11864dc1a220a8d2274d5d7ce7225f3bf3f6451` (matches) |
| Definitions | 76 |
| Theorems | 78 |
| Kernel footguns | 40 (34 `division_operator`, 4 `nat_truncating_sub`, 2 `modulo_operator`) |

Per-item readings are in `backtranslation.json` (76 definitions, 78 renderings). The seat
also recomputed the concrete constants with a short Python script (bitmask decodings, closure sizes,
module counts, witness frequencies, `cStar` values, and the `baseMin` UCM spectrum against the
subcube formulas); everything recomputed matched the Lean statements.

## 2. Definitions (76)

**Foundations.** `IsUnionClosed` (no nonemptiness and no `∅` requirement), `elementFreq` (ℕ count),
`familyUniverse` (the union of the members), `SatisfiesFrankl` (`∃ x ∈ universe, |F| ≤ 2·freq`; false
when every member is empty), `SatisfiesFranklOn` (`∃ i : Fin k` with no universe membership, so
it holds for `F = ∅` when `k ≥ 1`), `IsUpset G U` (upward closed only *within* `G`; `U` may be empty).

**Modules, cones and weights.** `IsMod B A` means `A` is nonempty and `X ∪ Y ∈ A` for `X ∈ A, Y ∈ B`.
`IsUCM` adds union-closedness and `IsUCMPlus` adds `∅ ∉ A`. `IsWeightSimplex w` is a rational
probability vector on `Fin k`, so none exists when `k = 0`. `setWeight` and `weightedFreqSum` are ℚ sums.
The `*LowerBound B c` definitions say there is one simplex `w` with `c·|A| ≤ Σ w_i freq_A(i)` for
every admissible `A`. The `*UpperBound B c` definitions say that for every simplex some admissible
`A` has `Σ w_i freq_A(i) ≤ c·|A|`. `HasExact*Value` is the conjunction of the two, i.e. an attained max-min value.
At `k = 0`, lower bounds are false and upper bounds are vacuously true.

**FC.** `IsFCExtension B F` requires `F ⊆ P(Fin k ⊕ W)` to be union-closed and to contain `inl`-copies of `B`.
It does not require `∅ ∈ F` or that the base trace equals `B`. `IsFC B` quantifies over every
`W : Type` (universe 0 only) with `DecidableEq`, and every such extension `F` that has a nonempty member, and asks for a
**base** element `i : Fin k` with `|F| ≤ 2·freq_F(inl i)`. For `k = 0` it is false.

**Permutations and bitmasks.** `permSet` and `permFamily` apply `σ : Equiv.Perm (Fin k)`. `maskOfFinset S = Σ 2^i`.
`finsetOfMask k m` reads bits `< k` and ignores higher bits. `decodeFam3 fm` puts `S ⊆ Fin 3` in the family iff bit
`mask(S)` of `fm` is set; for example 129 = {∅, {0,1,2}}, 213 = {∅,{1},{2},{1,2},{0,1,2}} and 128 = {{0,1,2}}.
`familyOfFibers` folds `S ⊔ Y` over a list of `(family, W-set)` pairs.

**Upper layers, stars and designs.** `baseMin k = {∅, univ}`, which has one member at `k = 0`.
`upperLayer k r` is `{∅}` together with all sets of size `≥ r`. `star3 d` is the set of triples through 0 in `Fin (d+1)`.
`star3Closure d` is `{∅}` together with the sets of size `≥ 3` that contain 0. `star3Num` and `star3Denom` are computed in ℚ, so `d - 1` is not
truncated. `star3Denom d` is always odd, so `cStar` never divides by zero; it equals `-1` at `d = 0`, so `cStar 0 = 1`.
`b7Missing` is {034, 123, 124}; `b7Triples` is the other 7 triples of `Fin 5`; `b7Closure` has 14 sets.
`fanoBlocks` are the translates `i + {0,1,3} mod 7`. `fanoClosure` is `{∅}` plus the 7 lines plus the sets of size `≥ 5`, 37 sets in all.
`fanoHyperovals` are the line complements, and `fanoCut121` is all 128 subsets minus those 7.
`ag23Blocks` are the 12 lines of AG(2,3) under `i ↦ (i/3, i%3)`, and `ag23GensMasks` encodes exactly these
blocks in the same order. `ag23MaskInClosure m` holds iff `m` is the OR of its sub-generators, so
`ag23Closure` is the union-closure of the blocks together with `∅` (197 sets).

**Cyclic intervals, k8 graphs and codimension modules.** `cyclicInterval k m shift = {(shift + r) % k : r < m}`; it wraps
modulo `k` and is all of `Fin k` when `m ≥ k`. `k8Graph*` are five 3-edge graphs on `Fin 8`: 3K2, P3+K2, K1,3,
P4 and K3. `k8SixSets H` is the set of 6-sets whose complement is not an edge of `H`. `k8Closure25 H` adds `∅`, the 7-sets and
the full set. `moduleA38 j` is the family of subsets avoiding `j` plus the sets of size `≥ 5` (38 sets). `moduleA173` and `moduleA293` are
the subsets of a cyclic 7- or 8-interval of `Fin 9` plus the sets of size `≥ 7` (173 and 293 sets).

**Trace and fibers.** For `F` over `Fin k ⊕ W`: `leftPart` and `rightPart` split a set into its base and `W` parts;
`traceFamily` is the image of `rightPart`; `fiber F Y` is the family of base parts of members whose `W`-part is exactly `Y`, and it is empty
when `Y` is not a trace. `pureTrace` is the set of traces whose fiber contains `∅`, and `emptyFreeTrace` is the complement within the traces.
`M0` and `MPlus` are fiber-size sums over those two parts. `superlevel F t` is the set of pure traces with fiber size `≥ t`.
`twoE3 A i = 2·freq − |A|` and `twoS3` are **ℤ**-valued.

**Witnesses.** `witnessF19` and `witnessF21` live on `Fin 3 ⊕ Fin 3` and `witnessF29` on `Fin 3 ⊕ Fin 7`. The seat recounted them:
19, 21 and 29 members, all union-closed. Base frequencies are 9, 10 and 14, each below half.
`W`-frequencies are 14,14,14 for F19, 16,16,14 for F21, and 24 (six times) plus 1 for F29.

## 3. Theorems (78), grouped

**A. Foundations and transfer lemmas.**
- `frankl_three_formulations_equiv` holds for each fixed `α`. It asserts (P1 ↔ P2) ∧ (P2 ↔ P3), where P1 has a nonempty-member hypothesis,
  P2 assumes `∅ ∈ F, |F| ≥ 2`, and P3 assumes `∅ ∉ F` with a **strict** conclusion. It asserts none of P1–P3.
- `weightedAvg_ge_half_implies_frankl` has no `A.Nonempty` and no union-closed hypothesis. It is still correct
  for `A = ∅`, because the simplex forces `k ≥ 1`.
- `isFC_of_modLowerBound_half` and `isFC_of_ucmLowerBound_half` have no hypotheses on `B`.
- `isFC_iff_of_generated`, `isFC_insert_empty_iff` and `isFC_permFamily_iff` are invariances.
- `spanning_base_monotone` says lower bounds for `baseMin k` pass to every union-closed `B` with `∅ ∈ B` whose universe is `univ`.
  It covers three cone types.
- `modLowerBound_of_picardFlow` requires the flow balance for **every** subset `S` of `Fin k`. Its conclusion is existential in the weight.
  `sum_excess_nonneg_of_picardFlow` is the general excess version.
- `not_isFC_of_farkas_ucm` requires `B` to be union-closed and uses `lam : ι → ℕ` and a strict ℕ inequality for every base element.
- Trace lemmas: `pureTrace_isUnionClosed`, `fiber_subset_union_pureTrace`, `fiberCard_mono_on_pureTrace`,
  `superlevel_isUpset_and_isUnionClosed` (all `t`, including `t = 0`) and `pureTrace_upset_layer_cake`.
  In the last one, `v` is nonnegative only on `S_W` and is not a simplex, and the hypothesis is over nonempty upsets.
- Upset Frankl: `upset_frankl_boolean_cube`; `upset_frankl_of_singleton_mem`, which has no `∅ ∈ G0` hypothesis;
  `upset_frankl_card_universe_le_four`, which concludes `∃ a ∈ familyUniverse G0`; and the `w3`/`w4` versions,
  which conclude only `∃ a : Fin 3/4`, with no universe membership in the type.

**B. `baseMin`, the spectrum and the two-regime seesaw.**
- `baseMin_hasExactModValue` (`k ≥ 2`, value `2/(k+2)`). `baseMin_unique_mod_minimizer` (`k ≥ 3`) gives every other spanning
  union-closed `B` with `∅ ∈ B` a strict gap of at least `1/(k(k+2)2^k)`, and states `¬HasExactModValue B (2/(k+2))`.
- `baseMin_ucmUpperBound_subcube` and `baseMin_ucmPlusUpperBound_subcube` assume `2 ≤ k`, `1 ≤ m < k`. `baseMin_ucmPlusUpperBound_full` uses `2^(k-1)/(2^k-1)`.
  These are only **upper** bounds.
- `minima_spectrum_k2_to_k8` gives exact UCM and UCM+ values for `k = 2..8`. The seat checked that each value equals the minimum of the
  subcube formulas over `m`; the UCM+ value at `k = 2` is the full-cube formula.
- `k2_spanning_base_mod_tie` gives the exact value `1/2` for every spanning union-closed `B ⊆ P(Fin 2)` with `∅ ∈ B`.
- `ucm3_complete_spectrum` states cross-multiplied ℕ bounds (`4|A| ≤ 3Σ|S|`, and `12|A| ≤ 7Σ|S|` when `∅ ∉ A`), together with
  `-1 ≤ twoS3` and `twoS3 < 0 → twoS3 = -1 ∧ |A| ∈ {3,5}`. A brute force over all 255 nonempty families on `Fin 3` agrees.
- `pairwise_excess_k3_forces_empty_and_singleton` assumes only `univ ∈ A`, with no closure hypothesis. The statement is still
  true: `f1 + f2 < |A|` forces at least two members to avoid both `j1` and `j2`.
- `two_regime_seesaw_bound` does **not** assume `IsWeightSimplex w`; `two_regime_seesaw_M0_lower` does, and also assumes
  that Frankl fails on the base, giving a strict ℚ inequality.
- `k3_seesaw_constant_fraction` gives `9|F| < 16·M0` and `9|F| < 128·|pureTrace|`, both strict in ℕ.
- `all_universe_minimality_19` concludes `fiber F ∅ = {∅, univ}` and uses a `have`-bound `Zmax`, the union of the pure traces.
  It states `Zmax ∈ pureTrace`, `Zmax ≠ ∅`, that `fiber F Zmax` is all 8 subsets, that at least 3 traces have negative `twoS3` fiber,
  and that `|F| ≥ 19`. `W` is universe-polymorphic here (`Type u_1`).
- `witnessF19_certified` also states the outside degrees `= 14`. `witnessF21_certified` states only the extension, `|F| = 21`
  and base frequency 10. `witnessF29_certified` adds that the fiber over `univ` (all of `Fin 7`) has size 1 and the
  fiber over `Zmax = {0..5}` has size 8.

**C. Triple systems, stars, Fano and AG(2,3).**
- `fcMod_3_4_exact`: there are 3 triples on `Fin 4` whose generated closure fails `ModLowerBound 1/2`, and any union-closed `B ⊇` all 4 triples
  **with `∅ ∈ B`** satisfies it. `fcMod_3_5_exact` and `eight_triples_fin5_modLowerBound_half` say that 8 triples on `Fin 5` suffice
  **without** `∅ ∈ B`. `b7` gives 7 triples with exact value `41/83 < 1/2`.
- `fcMod_3_quadratic_separation`: for `k ≥ 3` there are `C(k-1,2)` triples whose generated closure fails the `1/2` lower bound.
- `star3_card` (`C(d,2)`), `star3Closure_*`, `star3_hasExactModValue` (`d ≥ 3`), `star3_exact_values_k4_to_k9` (`d = 3..8`, on
  `Fin 4..Fin 9`; the values equal `cStar d`) and `cStar_lt_half` (`d ≥ 3`).
- Fano: `fano_basic_counts`, `fanoClosure_*`. `fano_hasExactModValue` (`60/121`) and `fano_hasExactUCMValue` (`1/2`) are stated on
  **`fanoClosure`**, while `fano_isFC` is stated on **`fanoBlocks`**.
- AG(2,3): `ag23_is_steiner_triple_system` uses ℕ `/` and `%` on `i.val`. `ag23Closure_*`, `ag23_closure_size_197`.
  `ag23_hasExactModValue`, `ag23_hasExactUCMValue` and `ag23_isFC` are all stated on the raw **`ag23Blocks`**. Module notions for
  raw blocks and for their closure coincide mathematically, but the packet states no such bridge for `ag23`.
- `steiner_sts7_vs_sts9_phase_transition` bundles the Fano and AG(2,3) facts, including `¬ModLowerBound fanoClosure (1/2)`.

**D. Upper layers, coatoms, k8 and k9.**
- `upperLayer_picard_dichotomy` assumes `2 ≤ k`, `1 ≤ r ≤ k`; it states `ModLowerBound 1/2 ↔ r ≤ k/2 + 1`, with ℕ floor in `k/2`.
  `upperLayer_isFC` assumes only `2 ≤ k` and `r ≤ k/2 + 1`, so `r = 0` is allowed. `picard_fc_of_contains_middle_layer`
  assumes that `B` contains the whole layer of size `k/2 + 1`.
- `k5_coatoms_isFC` is for `upperLayer 5 4`, where `r = 4 > 5/2 + 1 = 3`, outside the Picard range. It gives the exact UCM value 1/2 and FC.
- `k6_coatoms_not_isFC`: six union-closed modules of 38 sets each; per-element totals are 111 out of 228; UCM upper bound `37/76`; not FC.
- `k8Closure25_isUnionClosed` assumes only 2-edges, with no card condition. `k8Closure25_generated` requires `|H| = 3`.
  `k8_three_edge_graph_classification` gives one `σ` and five alternatives. `k8_five_orbits_farkas_certs` gives five UCM upper bounds, all
  `< 1/2`, on the closures, and `¬IsFC` on the six-sets. `k8_eight_coatom_only_suffices` is only the five `¬IsFC` conjuncts; nothing about coatoms
  or subcubes appears in its type. `k8_all_25_sixSets_not_isFC` covers any 25 six-subsets of `Fin 8`.
- `k9_u79_moduleA173_refutation`: nine union-closed modules of 173 sets each; per-element totals are 774 out of 1557, which equals `86/173`; not FC for
  `upperLayer 9 7` and for the bare 7-layer `powersetCard 7 univ`.
- `k9_moduleA293_comparison` asserts only `|A293| = 293`, `|A173| + 120 = |A293|` and two rational-constant comparisons
  (`431/879 < 86/173 < 1/2`). It does **not** assert that `moduleA293` is a module or that its ratio is `431/879`. The seat's recount
  gives that ratio, but the type does not contain it.

## 4. Kernel footguns (40), reviewed

- **`division_operator` (34).** 30 are ℚ-only. In every flagged statement the denominators are literal positive
  numerals or provably positive expressions: `k+2`, `k(k+2)2^k`, `k(2^m+1)`, `k·2^m`, `2^k - 1` with `k ≥ 2`, and the fixed constants.
  None of them can be 0, so the "`x/0 = 0`" convention never fires. The one definition-level instance is `cStar`, where
  `star3Denom d` is odd for every `d`, so it is nonzero; it is negative only at `d = 0`. The remaining 4 involve ℕ floor division.
  `ag23_is_steiner_triple_system` (`i.val / 3`) is the intended row coordinate. `upperLayer_isFC`, `upperLayer_picard_dichotomy`
  and `picard_fc_of_contains_middle_layer` (`k / 2 + 1`) use `⌊k/2⌋ + 1`, which is the intended threshold for both parities of `k`.
  Two of these also carry the ℚ `1/2` flag.
- **`nat_truncating_sub` (4).** `m - 1` appears in the exponent in both `*_subcube` bounds, guarded by `1 ≤ m`. `k - 1` appears in the exponent in
  `baseMin_ucmPlusUpperBound_full`, guarded by `2 ≤ k`. `(k - 1).choose 2` appears in `fcMod_3_quadratic_separation`, guarded by `3 ≤ k`.
  Each guard keeps the subtraction exact, so no truncation is active. `star3Num` and `star3Denom` use ℚ subtraction, and `2^k - 1` in
  `_full` is ℚ subtraction, so these are correctly *not* flagged.
- **`modulo_operator` (2).** `cyclicInterval` uses `(shift + r) % k`. `k > 0` holds because `shift : Fin k`, and wrapping
  is the intended cyclic behaviour. `ag23_is_steiner_triple_system` uses `% 3` for the column coordinate and the mod-3 sums.
  Both are intended.

No footgun changes the intended mathematical meaning. All 40 are benign under their visible guards.

## 5. Notable edge cases to carry forward

1. `IsFC` is false at `k = 0` and quantifies only over `W : Type` (universe 0). `IsFCExtension` does not force `∅ ∈ F`.
2. `SatisfiesFrankl` requires `x ∈ familyUniverse F`, but `SatisfiesFranklOn` does not.
3. Stated objects differ: Fano value theorems use `fanoClosure` and Fano FC uses `fanoBlocks`; all AG(2,3) theorems use the raw blocks.
4. The `∅ ∈ B` hypothesis is asymmetric: it is required in the `Fin 4` sufficiency statement and absent in the `Fin 5` one.
5. Several statements are weaker than their names suggest: `k8_eight_coatom_only_suffices` is only a non-FC conjunction,
   `k9_moduleA293_comparison` is only cardinalities and constant comparisons, and `witnessF21_certified` omits `W` degrees.
6. Hypotheses that might be expected are absent: `two_regime_seesaw_bound` has no simplex hypothesis,
   `pairwise_excess_k3_forces_empty_and_singleton` has no closure hypothesis, and `weightedAvg_ge_half_implies_frankl` has no nonemptiness hypothesis.
   In each case the seat judged the statement still meaningful.
