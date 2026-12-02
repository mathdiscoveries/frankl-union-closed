# Canonical Informal Statements and Claim Ledger: `FranklUnionClosed` (`frankl-union-closed`)

This document states the exact informal mathematics formalized and compared in
`Challenge.lean` / `Solution.lean` / `comparator.json` for *Frankl Union-Closed Picard-FC Theory:
Upper-Layer Dichotomy, 3-Set Star Separation, Steiner Transition, Minimax Floors, and Cross-Fiber
Seesaw Barriers* (`78` compared theorems backed by `364` audited public declarations in
`FranklUnionClosed/Verify.lean` across `9` `.lean` files, `13,733` lines total — `4` library
modules `Basic.lean` [`156`], `PicardAndSteiner.lean` [`113`], `MinimaxAndCodim2.lean` [`47`],
and `CrossFiberSeesaw.lean` [`48`], plus `FranklUnionClosed.lean`, `Sanity.lean`, `Verify.lean`,
`Challenge.lean`, and `Solution.lean`; `7` `.lean` source files in `sources_sha256`; `76` frozen
public packet definitions; `208` public named sanity theorems in `FranklUnionClosed/Sanity.lean`:
`56` non-vacuity witnesses matching all `56/56` kernel binder-bearing compared theorems plus `76`
affirmative and `76` negative definition tests covering all `76/76` public definitions, with
`22/78` compared theorems kernel binder-free; `0` `sorry` in the proof library, `0`
`native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only across all
`364/364` declarations), proving all `10` of `10` main proved sub-claims (Foundations and
Theorems 1–3) inside the pure Lean 4 kernel.

Frankl's 1979 union-closed sets conjecture itself remains open and is not claimed.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

---

## 1. Core Definitions (All 76 Frozen Public Declarations in `Challenge.lean`)

### 1.1. Foundations, Cone Hierarchy, Weights, FC Extensions, Permutations, & Bitmasks (32 declarations)

- **`IsUnionClosed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop`**: `∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F`.
- **`elementFreq {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : ℕ`**: `(F.filter (fun A => x ∈ A)).card`.
- **`familyUniverse {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Finset α`**: `F.biUnion id`.
- **`SatisfiesFrankl {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop`**: `∃ x ∈ familyUniverse F, F.card ≤ 2 * elementFreq F x`.
- **`SatisfiesFranklOn {k : ℕ} (F : Finset (Finset (Fin k))) : Prop`**: `∃ i : Fin k, F.card ≤ 2 * elementFreq F i`.
- **`baseMin (k : ℕ) : Finset (Finset (Fin k))`**: `{∅, Finset.univ}`.
- **`IsMod {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop`**: `A.Nonempty ∧ ∀ X ∈ A, ∀ Y ∈ B, X ∪ Y ∈ A`.
- **`IsUCM {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop`**: `IsMod B A ∧ IsUnionClosed A`.
- **`IsUCMPlus {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop`**: `IsUCM B A ∧ ∅ ∉ A`.
- **`IsWeightSimplex {k : ℕ} (w : Fin k → ℚ) : Prop`**: `(∀ i : Fin k, 0 ≤ w i) ∧ ∑ i : Fin k, w i = 1`.
- **`setWeight {k : ℕ} (w : Fin k → ℚ) (S : Finset (Fin k)) : ℚ`**: `∑ i ∈ S, w i`.
- **`weightedFreqSum {k : ℕ} (w : Fin k → ℚ) (A : Finset (Finset (Fin k))) : ℚ`**: `∑ i : Fin k, w i * (elementFreq A i : ℚ)`.
- **`ModLowerBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `∃ w : Fin k → ℚ, IsWeightSimplex w ∧ ∀ A, IsMod B A → c * (A.card : ℚ) ≤ weightedFreqSum w A`.
- **`ModUpperBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `∀ w : Fin k → ℚ, IsWeightSimplex w → ∃ A, IsMod B A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ)`.
- **`HasExactModValue {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `ModLowerBound B c ∧ ModUpperBound B c`.
- **`UCMLowerBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `∃ w : Fin k → ℚ, IsWeightSimplex w ∧ ∀ A, IsUCM B A → c * (A.card : ℚ) ≤ weightedFreqSum w A`.
- **`UCMUpperBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `∀ w : Fin k → ℚ, IsWeightSimplex w → ∃ A, IsUCM B A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ)`.
- **`HasExactUCMValue {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `UCMLowerBound B c ∧ UCMUpperBound B c`.
- **`UCMPlusLowerBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `∃ w : Fin k → ℚ, IsWeightSimplex w ∧ ∀ A, IsUCMPlus B A → c * (A.card : ℚ) ≤ weightedFreqSum w A`.
- **`UCMPlusUpperBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `∀ w : Fin k → ℚ, IsWeightSimplex w → ∃ A, IsUCMPlus B A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ)`.
- **`HasExactUCMPlusValue {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop`**: `UCMPlusLowerBound B c ∧ UCMPlusUpperBound B c`.
- **`embedLeft {k : ℕ} {W : Type*} [DecidableEq W] (S : Finset (Fin k)) : Finset (Fin k ⊕ W)`**: `S.map Function.Embedding.inl`.
- **`leftPart {k : ℕ} {W : Type*} [DecidableEq W] (X : Finset (Fin k ⊕ W)) : Finset (Fin k)`**: `Finset.univ.filter (fun i : Fin k => Sum.inl i ∈ X)`.
- **`rightPart {k : ℕ} {W : Type*} [DecidableEq W] (X : Finset (Fin k ⊕ W)) : Finset W`**: `X.biUnion fun u => match u with | Sum.inl _ => ∅ | Sum.inr w => {w}`.
- **`traceFamily {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W)`**: `F.image rightPart`.
- **`fiber {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) (Y : Finset W) : Finset (Finset (Fin k))`**: `(F.filter (fun X => rightPart X = Y)).image leftPart`.
- **`IsFCExtension {k : ℕ} {W : Type*} [DecidableEq W] (B : Finset (Finset (Fin k))) (F : Finset (Finset (Fin k ⊕ W))) : Prop`**: `IsUnionClosed F ∧ ∀ S ∈ B, embedLeft S ∈ F`.
- **`IsFC {k : ℕ} (B : Finset (Finset (Fin k))) : Prop`**: `∀ (W : Type) [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))), IsFCExtension B F → (∃ X ∈ F, X.Nonempty) → ∃ i : Fin k, F.card ≤ 2 * elementFreq F (Sum.inl i)`.
- **`permSet {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) : Finset (Fin k)`**: `S.map σ.toEmbedding`.
- **`permFamily {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : Finset (Finset (Fin k))) : Finset (Finset (Fin k))`**: `F.image (permSet σ)`.
- **`finsetOfMask (k m : ℕ) : Finset (Fin k)`**: `Finset.univ.filter (fun i : Fin k => Nat.testBit m i.1)`.
- **`maskOfFinset {k : ℕ} (S : Finset (Fin k)) : ℕ`**: `∑ i ∈ S, 2 ^ i.1`.

### 1.2. Upper Layers, 3-Set Stars, `b_7`, Fano `STS(7)`, & `AG(2, 3)` (17 declarations)

- **`upperLayer (k r : ℕ) : Finset (Finset (Fin k))`**: `insert ∅ (Finset.univ.filter (fun S : Finset (Fin k) => r ≤ S.card))`.
- **`star3 (d : ℕ) : Finset (Finset (Fin (d + 1)))`**: `Finset.univ.filter (fun T : Finset (Fin (d + 1)) => T.card = 3 ∧ (0 : Fin (d + 1)) ∈ T)`.
- **`star3Closure (d : ℕ) : Finset (Finset (Fin (d + 1)))`**: `insert ∅ (Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ 3 ≤ S.card))`.
- **`star3Num (d : ℕ) : ℚ`**: `((d : ℚ) - 1) * (2 : ℚ) ^ d - (d : ℚ) ^ 2 + (d : ℚ)`.
- **`star3Denom (d : ℕ) : ℚ`**: `((d : ℚ) - 1) * (2 : ℚ) ^ (d + 1) - 2 * (d : ℚ) ^ 2 + 2 * (d : ℚ) + 1`.
- **`cStar (d : ℕ) : ℚ`**: `star3Num d / star3Denom d`.
- **`b7Missing : Finset (Finset (Fin 5))`**: `{{0, 3, 4}, {1, 2, 3}, {1, 2, 4}}`.
- **`b7Triples : Finset (Finset (Fin 5))`**: `((Finset.univ : Finset (Fin 5)).powersetCard 3) \ b7Missing`.
- **`b7Closure : Finset (Finset (Fin 5))`**: `insert ∅ (Finset.univ.filter (fun S : Finset (Fin 5) => 3 ≤ S.card ∧ S ∉ b7Missing))`.
- **`fanoBlocks : Finset (Finset (Fin 7))`**: `{{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}`.
- **`fanoHyperovals : Finset (Finset (Fin 7))`**: `fanoBlocks.image compl`.
- **`fanoClosure : Finset (Finset (Fin 7))`**: `insert ∅ (fanoBlocks ∪ Finset.univ.filter (fun S : Finset (Fin 7) => 5 ≤ S.card))`.
- **`fanoCut121 : Finset (Finset (Fin 7))`**: `Finset.univ \ fanoHyperovals`.
- **`ag23GensMasks : List ℕ`**: `[7, 73, 273, 161, 266, 146, 98, 140, 84, 292, 56, 448]`.
- **`ag23Blocks : Finset (Finset (Fin 9))`**: `{{0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7}, {1, 3, 8}, {1, 4, 7}, {1, 5, 6}, {2, 3, 7}, {2, 4, 6}, {2, 5, 8}, {3, 4, 5}, {6, 7, 8}}`.
- **`ag23MaskInClosure (m : ℕ) : Bool`**: `(ag23GensMasks.foldl (fun acc g => if (g &&& m) == g then acc ||| g else acc) 0) == m`.
- **`ag23Closure : Finset (Finset (Fin 9))`**: `Finset.univ.filter (fun S => ag23MaskInClosure (maskOfFinset S) = true)`.

### 1.3. Cyclic Intervals, `k = 8` Missing Graphs, & Codimension-2 Modules (11 declarations)

- **`cyclicInterval (k m : ℕ) (shift : Fin k) : Finset (Fin k)`**: `(Finset.range m).image (fun r => ⟨(shift.1 + r) % k, _⟩)`.
- **`k8SixSets (H : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8))`**: `((Finset.univ : Finset (Fin 8)).powersetCard 6).filter (fun S => Sᶜ ∉ H)`.
- **`k8Closure25 (H : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8))`**: `insert ∅ (Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H))`.
- **`k8Graph3K2 : Finset (Finset (Fin 8))`**: `{{0, 1}, {2, 3}, {4, 5}}`.
- **`k8GraphP3K2 : Finset (Finset (Fin 8))`**: `{{0, 1}, {1, 2}, {3, 4}}`.
- **`k8GraphK13 : Finset (Finset (Fin 8))`**: `{{0, 1}, {0, 2}, {0, 3}}`.
- **`k8GraphP4 : Finset (Finset (Fin 8))`**: `{{0, 1}, {1, 2}, {2, 3}}`.
- **`k8GraphK3 : Finset (Finset (Fin 8))`**: `{{0, 1}, {1, 2}, {0, 2}}`.
- **`moduleA173 (shift : Fin 9) : Finset (Finset (Fin 9))`**: `Finset.univ.filter (fun S : Finset (Fin 9) => S ⊆ cyclicInterval 9 7 shift ∨ 7 ≤ S.card)`.
- **`moduleA293 (shift : Fin 9) : Finset (Finset (Fin 9))`**: `Finset.univ.filter (fun S : Finset (Fin 9) => S ⊆ cyclicInterval 9 8 shift ∨ 7 ≤ S.card)`.
- **`moduleA38 (j : Fin 6) : Finset (Finset (Fin 6))`**: `Finset.univ.filter (fun S : Finset (Fin 6) => S ⊆ Finset.univ.erase j ∨ 5 ≤ S.card)`.

### 1.4. Pure-Trace Decomposition, Upsets, `k = 3` Excess, & Concrete Witnesses (16 declarations)

- **`pureTrace {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W)`**: `(traceFamily F).filter (fun Y => (∅ : Finset (Fin k)) ∈ fiber F Y)`.
- **`emptyFreeTrace {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W)`**: `(traceFamily F).filter (fun Y => (∅ : Finset (Fin k)) ∉ fiber F Y)`.
- **`M0 {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : ℕ`**: `∑ Y ∈ pureTrace F, (fiber F Y).card`.
- **`MPlus {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : ℕ`**: `∑ Y ∈ emptyFreeTrace F, (fiber F Y).card`.
- **`IsUpset {W : Type*} [DecidableEq W] (G U : Finset (Finset W)) : Prop`**: `U ⊆ G ∧ ∀ Y ∈ U, ∀ Z ∈ G, Y ⊆ Z → Z ∈ U`.
- **`superlevel {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) (t : ℕ) : Finset (Finset W)`**: `(pureTrace F).filter (fun Y => t ≤ (fiber F Y).card)`.
- **`twoE3 (A : Finset (Finset (Fin 3))) (i : Fin 3) : ℤ`**: `2 * (elementFreq A i : ℤ) - (A.card : ℤ)`.
- **`twoS3 (A : Finset (Finset (Fin 3))) : ℤ`**: `∑ i : Fin 3, twoE3 A i`.
- **`familyOfFibers {k m : ℕ} (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m))) : Finset (Finset (Fin k ⊕ Fin m))`**: `pairs.foldl (fun acc p => acc ∪ p.1.image (fun S => S.disjSum p.2)) ∅`.
- **`decodeFam3 (fm : ℕ) : Finset (Finset (Fin 3))`**: `(Finset.univ : Finset (Finset (Fin 3))).filter (fun S => Nat.testBit fm (maskOfFinset S))`.
- **`witnessF19Spec : List (ℕ × ℕ)`**: `[(129, 0), (131, 6), (133, 5), (145, 3), (255, 7)]`.
- **`witnessF19 : Finset (Finset (Fin 3 ⊕ Fin 3))`**: `familyOfFibers (witnessF19Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 3 p.2)))`.
- **`witnessF21Spec : List (ℕ × ℕ)`**: `[(129, 0), (131, 6), (131, 5), (213, 3), (255, 7)]` (note mask `213` decodes a 5-set deficit fiber over trace mask `3`).
- **`witnessF21 : Finset (Finset (Fin 3 ⊕ Fin 3))`**: `familyOfFibers (witnessF21Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 3 p.2)))`.
- **`witnessF29Spec : List (ℕ × ℕ)`**: `[(129, 0), (131, 62), (133, 61), (145, 59), (131, 55), (133, 47), (145, 31), (255, 63), (128, 127)]`.
- **`witnessF29 : Finset (Finset (Fin 3 ⊕ Fin 7))`**: `familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2)))`.

---

## 2. Compared Pure-Kernel Lean 4 Theorems (78 of 78 in `Challenge.lean` & `comparator.json`)

Every theorem below is proved unconditionally in pure-kernel Lean 4 (`FranklUnionClosed`, zero
`sorry` in the proof library, zero `native_decide`, standard axioms `{propext, Classical.choice,
Quot.sound}` only) and matched by exact kernel-`Expr` comparison in `comparator.json`.

### 2.1. Group A — Foundations (`Basic.lean`, `C01`–`C10`)

1. **[C01] `frankl_three_formulations_equiv`** (Foundations, compound core): For every type `α` with `[DecidableEq α]`, the three universal statements over finite families `F : Finset (Finset α)` are pairwise logically equivalent: (1) every union-closed `F` containing a nonempty set satisfies `SatisfiesFrankl F`, (2) every union-closed `F` with `∅ ∈ F` and `2 ≤ F.card` satisfies `SatisfiesFrankl F`, and (3) every nonempty union-closed `F` with `∅ ∉ F` admits `x ∈ familyUniverse F` with `F.card < 2 * elementFreq F x`.
2. **[C02] `weightedAvg_ge_half_implies_frankl`** (Foundations, supporting): For every `k : ℕ`, every rational weight simplex `w : Fin k → ℚ` (`IsWeightSimplex w`), and every `A : Finset (Finset (Fin k))`, if `(1 / 2 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum w A`, then `SatisfiesFranklOn A`.
3. **[C03] `isFC_of_ucmLowerBound_half`** (Foundations, compound core): For every `k : ℕ` and `B : Finset (Finset (Fin k))`, `UCMLowerBound B (1 / 2)` implies `IsFC B`.
4. **[C04] `isFC_of_modLowerBound_half`** (Foundations, compound core): For every `k : ℕ` and `B : Finset (Finset (Fin k))`, `ModLowerBound B (1 / 2)` implies `IsFC B`.
5. **[C05] `not_isFC_of_farkas_ucm`** (Foundations, compound core): For every `k : ℕ`, index type `ι`, finite index set `s : Finset ι`, union-closed `B : Finset (Finset (Fin k))`, family of modules `M : ι → Finset (Finset (Fin k))`, and integer multipliers `lam : ι → ℕ`, if every `r ∈ s` with `lam r ≠ 0` satisfies `IsUCM B (M r)` and every `i : Fin k` satisfies `2 * ∑ r ∈ s, lam r * elementFreq (M r) i < ∑ r ∈ s, lam r * (M r).card`, then `¬ IsFC B`.
6. **[C06] `isFC_permFamily_iff`** (Foundations, supporting): For every `k : ℕ`, permutation `σ : Equiv.Perm (Fin k)`, and `B : Finset (Finset (Fin k))`, `IsFC (permFamily σ B) ↔ IsFC B`.
7. **[C07] `isFC_insert_empty_iff`** (Foundations, supporting): For every `k : ℕ` and `B : Finset (Finset (Fin k))`, `IsFC (insert ∅ B) ↔ IsFC B`.
8. **[C08] `isFC_iff_of_generated`** (Foundations, supporting): For every `k : ℕ` and `B_raw, B : Finset (Finset (Fin k))` with `B_raw ⊆ B` and `∀ F : Finset (Finset (Fin k)), IsUnionClosed F → ∅ ∈ F → B_raw ⊆ F → B ⊆ F`, `IsFC B_raw ↔ IsFC B`.
9. **[C09] `sum_excess_nonneg_of_picardFlow`** (Foundations, supporting): For every `k : ℕ`, `B : Finset (Finset (Fin k))`, nodal excess `e : Finset (Fin k) → ℚ`, and flow `f : Finset (Fin k) → Finset (Fin k) → ℚ` satisfying `∀ S T, 0 ≤ f S T`, closure-arc support `∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A`, and nodal balance `∀ S, 0 ≤ e S + (∑ T, f S T) - (∑ T, f T S)`, every `A : Finset (Finset (Fin k))` with `IsMod B A` satisfies `0 ≤ ∑ S ∈ A, e S`.
10. **[C10] `modLowerBound_of_picardFlow`** (Foundations, compound core): For every `k : ℕ`, `B : Finset (Finset (Fin k))`, rational simplex weight `w : Fin k → ℚ` (`IsWeightSimplex w`), threshold `τ : ℚ`, and nonnegative flow `f : Finset (Fin k) → Finset (Fin k) → ℚ` supported on closure arcs (`∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A`) with nodal balance `∀ S, 0 ≤ (setWeight w S - τ) + (∑ T, f S T) - (∑ T, f T S)`, `ModLowerBound B τ` holds.

### 2.2. Group B — Theorem 1: Picard Upper-Layer Dichotomy, 3-Set Star Separation, & Steiner Transition (`PicardAndSteiner.lean`, `C11`–`C41`)

11. **[C11] `upperLayer_picard_dichotomy`** (Theorem 1(a), direct main): For all `k, r : ℕ` with `2 ≤ k`, `1 ≤ r`, and `r ≤ k`, `ModLowerBound (upperLayer k r) (1 / 2) ↔ r ≤ k / 2 + 1`.
12. **[C12] `upperLayer_isFC`** (Theorem 1(a), compound core): For all `k, r : ℕ` with `2 ≤ k` and `r ≤ k / 2 + 1`, `IsFC (upperLayer k r)`.
13. **[C13] `picard_fc_of_contains_middle_layer`** (Theorem 1(a), direct main): For every `k : ℕ` with `2 ≤ k` and every union-closed `B : Finset (Finset (Fin k))` with `∅ ∈ B` and `∀ S : Finset (Fin k), S.card = k / 2 + 1 → S ∈ B`, `HasExactModValue B (1 / 2)` and `IsFC B`.
14. **[C14] `star3_card`** (Theorem 1(b), supporting): For every `d : ℕ`, `(star3 d).card = Nat.choose d 2`.
15. **[C15] `star3Closure_isUnionClosed`** (Theorem 1(b), supporting): For every `d : ℕ`, `IsUnionClosed (star3Closure d)`.
16. **[C16] `star3Closure_generated`** (Theorem 1(b), supporting): For every `d : ℕ` and every union-closed `F : Finset (Finset (Fin (d + 1)))` with `∅ ∈ F` and `star3 d ⊆ F`, `star3Closure d ⊆ F`.
17. **[C17] `cStar_lt_half`** (Theorem 1(b), supporting): For every `d : ℕ` with `3 ≤ d`, `cStar d < 1 / 2`.
18. **[C18] `star3_hasExactModValue`** (Theorem 1(b), direct main): For every `d : ℕ` with `3 ≤ d`, `HasExactModValue (star3Closure d) (cStar d)`.
19. **[C19] `star3_exact_values_k4_to_k9`** (Theorem 1(b), compound core): Conjunction of exact Picard minimax values `HasExactModValue (star3Closure 3) (10 / 21)`, `HasExactModValue (star3Closure 4) (36 / 73)`, `HasExactModValue (star3Closure 5) (108 / 217)`, `HasExactModValue (star3Closure 6) (290 / 581)`, `HasExactModValue (star3Closure 7) (726 / 1453)`, and `HasExactModValue (star3Closure 8) (1736 / 3473)`.
20. **[C20] `fcMod_3_quadratic_separation`** (Theorem 1(b), direct main): For every `k : ℕ` with `3 ≤ k`, there exist `T, B : Finset (Finset (Fin k))` such that every `S ∈ T` has `S.card = 3`, `T.card = Nat.choose (k - 1) 2`, `T ⊆ B`, `∅ ∈ B`, `IsUnionClosed B`, every union-closed `F` with `∅ ∈ F` and `T ⊆ F` satisfies `B ⊆ F`, and `¬ ModLowerBound B (1 / 2)`.
21. **[C21] `fcMod_3_4_exact`** (Theorem 1(b), direct main): On `Fin 4`, (1) there exist `T, B : Finset (Finset (Fin 4))` with every `S ∈ T` having `S.card = 3`, `T.card = 3`, `T ⊆ B`, `∅ ∈ B`, `IsUnionClosed B`, `∀ F, IsUnionClosed F → ∅ ∈ F → T ⊆ F → B ⊆ F`, and `¬ ModLowerBound B (1 / 2)`, and (2) for every `T, B : Finset (Finset (Fin 4))` with every `S ∈ T` having `S.card = 3`, `T.card = 4`, `T ⊆ B`, `∅ ∈ B`, and `IsUnionClosed B`, `ModLowerBound B (1 / 2)` holds.
22. **[C22] `b7Triples_card`** (Theorem 1(b), supporting): `b7Triples.card = 7`.
23. **[C23] `b7Closure_isUnionClosed`** (Theorem 1(b), supporting): `IsUnionClosed b7Closure`.
24. **[C24] `b7Closure_generated`** (Theorem 1(b), supporting): For every union-closed `F : Finset (Finset (Fin 5))` with `∅ ∈ F` and `b7Triples ⊆ F`, `b7Closure ⊆ F`.
25. **[C25] `b7_hasExactModValue`** (Theorem 1(b), compound core): `HasExactModValue b7Closure (41 / 83)`.
26. **[C26] `eight_triples_fin5_modLowerBound_half`** (Theorem 1(b), compound core): For every `T, B : Finset (Finset (Fin 5))` with `∀ S ∈ T, S.card = 3`, `T.card = 8`, `T ⊆ B`, and `IsUnionClosed B`, `ModLowerBound B (1 / 2)`.
27. **[C27] `fcMod_3_5_exact`** (Theorem 1(b), direct main): On `Fin 5`, (1) `b7Triples.card = 7`, every `S ∈ b7Triples` has `S.card = 3`, `HasExactModValue b7Closure (41 / 83)`, and `¬ ModLowerBound b7Closure (1 / 2)`, and (2) for every `T, B : Finset (Finset (Fin 5))` with every `S ∈ T` having `S.card = 3`, `T.card = 8`, `T ⊆ B`, and `IsUnionClosed B`, `ModLowerBound B (1 / 2)` holds.
28. **[C28] `fano_basic_counts`** (Theorem 1(c), supporting): `fanoBlocks.card = 7`, `fanoClosure.card = 37`, `(fanoClosure.filter (fun S => S.card = 4)).card = 0`, and `fanoCut121.card = 121`.
29. **[C29] `fanoClosure_isUnionClosed`** (Theorem 1(c), supporting): `IsUnionClosed fanoClosure`.
30. **[C30] `fanoClosure_generated`** (Theorem 1(c), supporting): For every union-closed `F : Finset (Finset (Fin 7))` with `∅ ∈ F` and `fanoBlocks ⊆ F`, `fanoClosure ⊆ F`.
31. **[C31] `fano_hasExactModValue`** (Theorem 1(c), compound core): `HasExactModValue fanoClosure (60 / 121)`.
32. **[C32] `fano_hasExactUCMValue`** (Theorem 1(c), compound core): `HasExactUCMValue fanoClosure (1 / 2)`.
33. **[C33] `fano_isFC`** (Theorem 1(c), compound core): `IsFC fanoBlocks`.
34. **[C34] `ag23_is_steiner_triple_system`** (Theorem 1(c), compound core): `ag23Blocks.card = 12`, every `L ∈ ag23Blocks` satisfies `L.card = 3`, `(∑ i ∈ L, i.1 / 3) % 3 = 0`, and `(∑ i ∈ L, i.1 % 3) % 3 = 0`, and for all distinct `a, b : Fin 9`, `(ag23Blocks.filter (fun L => a ∈ L ∧ b ∈ L)).card = 1`.
35. **[C35] `ag23Closure_isUnionClosed`** (Theorem 1(c), supporting): `IsUnionClosed ag23Closure`.
36. **[C36] `ag23Closure_generated`** (Theorem 1(c), supporting): For every union-closed `F : Finset (Finset (Fin 9))` with `∅ ∈ F` and `ag23Blocks ⊆ F`, `ag23Closure ⊆ F`.
37. **[C37] `ag23_closure_size_197`** (Theorem 1(c), supporting): `ag23Closure.card = 197`.
38. **[C38] `ag23_hasExactModValue`** (Theorem 1(c), compound core): `HasExactModValue ag23Blocks (1 / 2)`.
39. **[C39] `ag23_hasExactUCMValue`** (Theorem 1(c), compound core): `HasExactUCMValue ag23Blocks (1 / 2)`.
40. **[C40] `ag23_isFC`** (Theorem 1(c), compound core): `IsFC ag23Blocks`.
41. **[C41] `steiner_sts7_vs_sts9_phase_transition`** (Theorem 1(c), direct main): Joint conjunction `HasExactModValue fanoClosure (60 / 121)`, `¬ ModLowerBound fanoClosure (1 / 2)`, `HasExactUCMValue fanoClosure (1 / 2)`, `IsFC fanoBlocks`, `ag23Blocks.card = 12`, `HasExactModValue ag23Blocks (1 / 2)`, and `IsFC ag23Blocks`.

### 2.3. Group C — Theorem 2: Minimax Floors & Solver-Free Codimension-2 Duals (`MinimaxAndCodim2.lean`, `C42`–`C59`)

42. **[C42] `spanning_base_monotone`** (Theorem 2(a), compound core): For every `k : ℕ` and every union-closed `B : Finset (Finset (Fin k))` with `∅ ∈ B` and `familyUniverse B = Finset.univ`, for every `c : ℚ`: `ModLowerBound (baseMin k) c → ModLowerBound B c`, `UCMLowerBound (baseMin k) c → UCMLowerBound B c`, and `UCMPlusLowerBound (baseMin k) c → UCMPlusLowerBound B c`.
43. **[C43] `baseMin_hasExactModValue`** (Theorem 2(a), direct main): For every `k : ℕ` with `2 ≤ k`, `HasExactModValue (baseMin k) (2 / ((k : ℚ) + 2))`.
44. **[C44] `baseMin_unique_mod_minimizer`** (Theorem 2(a), direct main): For every `k : ℕ` with `3 ≤ k` and every union-closed `B : Finset (Finset (Fin k))` with `∅ ∈ B`, `familyUniverse B = Finset.univ`, and `B ≠ baseMin k`, `ModLowerBound B (2 / ((k : ℚ) + 2) + 1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k))` and `¬ HasExactModValue B (2 / ((k : ℚ) + 2))`.
45. **[C45] `k2_spanning_base_mod_tie`** (Theorem 2(a), compound core): For every union-closed `B : Finset (Finset (Fin 2))` with `∅ ∈ B` and `familyUniverse B = Finset.univ`, `HasExactModValue B (1 / 2)`.
46. **[C46] `baseMin_ucmUpperBound_subcube`** (Theorem 2(b), compound core): For all `k, m : ℕ` with `2 ≤ k`, `1 ≤ m`, and `m < k`, `UCMUpperBound (baseMin k) (((m : ℚ) * (2 : ℚ) ^ (m - 1) + (k : ℚ)) / ((k : ℚ) * ((2 : ℚ) ^ m + 1)))`.
47. **[C47] `baseMin_ucmPlusUpperBound_subcube`** (Theorem 2(b), compound core): For all `k, m : ℕ` with `2 ≤ k`, `1 ≤ m`, and `m < k`, `UCMPlusUpperBound (baseMin k) (((m : ℚ) * (2 : ℚ) ^ (m - 1) + (k : ℚ)) / ((k : ℚ) * (2 : ℚ) ^ m))`.
48. **[C48] `baseMin_ucmPlusUpperBound_full`** (Theorem 2(b), compound core): For every `k : ℕ` with `2 ≤ k`, `UCMPlusUpperBound (baseMin k) ((2 : ℚ) ^ (k - 1) / ((2 : ℚ) ^ k - 1))`.
49. **[C49] `minima_spectrum_k2_to_k8`** (Theorem 2(b), direct main): Conjunction of all 14 exact minimax pairs for `k = 2, ..., 8`: `HasExactUCMValue (baseMin k)` equal to `1/2, 4/9, 2/5, 9/25, 1/3, 19/63, 5/18` and `HasExactUCMPlusValue (baseMin k)` equal to `2/3, 4/7, 1/2, 17/40, 3/8, 19/56, 5/16`.
50. **[C50] `k8Closure25_isUnionClosed`** (Theorem 2(c), supporting): For every `H : Finset (Finset (Fin 8))` with `∀ e ∈ H, e.card = 2`, `IsUnionClosed (k8Closure25 H)`.
51. **[C51] `k8Closure25_generated`** (Theorem 2(c), supporting): For every `H : Finset (Finset (Fin 8))` with `∀ e ∈ H, e.card = 2` and `H.card = 3`, and every union-closed `F : Finset (Finset (Fin 8))` with `∅ ∈ F` and `k8SixSets H ⊆ F`, `k8Closure25 H ⊆ F`.
52. **[C52] `k8_five_orbits_farkas_certs`** (Theorem 2(c), compound core): Conjunction for the five canonical 3-edge missing graphs on `Fin 8`: `UCMUpperBound (k8Closure25 k8Graph3K2) (2369 / 4741) ∧ ¬ IsFC (k8SixSets k8Graph3K2)`, `UCMUpperBound (k8Closure25 k8GraphP3K2) (2959 / 5922) ∧ ¬ IsFC (k8SixSets k8GraphP3K2)`, `UCMUpperBound (k8Closure25 k8GraphK13) (987 / 1975) ∧ ¬ IsFC (k8SixSets k8GraphK13)`, `UCMUpperBound (k8Closure25 k8GraphP4) (893 / 1787) ∧ ¬ IsFC (k8SixSets k8GraphP4)`, and `UCMUpperBound (k8Closure25 k8GraphK3) (2707 / 5420) ∧ ¬ IsFC (k8SixSets k8GraphK3)`.
53. **[C53] `k8_eight_coatom_only_suffices`** (Theorem 2(c), supporting): Conjunction of non-FC refutations `¬ IsFC (k8SixSets k8Graph3K2)`, `¬ IsFC (k8SixSets k8GraphP3K2)`, `¬ IsFC (k8SixSets k8GraphK13)`, `¬ IsFC (k8SixSets k8GraphP4)`, and `¬ IsFC (k8SixSets k8GraphK3)`.
54. **[C54] `k8_three_edge_graph_classification`** (Theorem 2(c), compound core): For every `H : Finset (Finset (Fin 8))` with `∀ e ∈ H, e.card = 2` and `H.card = 3`, there exists `σ : Equiv.Perm (Fin 8)` such that `permFamily σ G = H` for one of `G ∈ {k8Graph3K2, k8GraphP3K2, k8GraphK13, k8GraphP4, k8GraphK3}`.
55. **[C55] `k8_all_25_sixSets_not_isFC`** (Theorem 2(c), direct main): For every `T : Finset (Finset (Fin 8))` with `∀ S ∈ T, S.card = 6` and `T.card = 25`, `¬ IsFC T`.
56. **[C56] `k9_u79_moduleA173_refutation`** (Theorem 2(c), direct main): On `Fin 9`, (1) for every `shift : Fin 9`, `IsUCM (upperLayer 9 7) (moduleA173 shift)` and `(moduleA173 shift).card = 173`, (2) `∑ shift : Fin 9, (moduleA173 shift).card = 1557`, (3) for every `i : Fin 9`, `∑ shift : Fin 9, elementFreq (moduleA173 shift) i = 774`, (4) `UCMUpperBound (upperLayer 9 7) (86 / 173)`, (5) `¬ IsFC (upperLayer 9 7)`, and (6) `¬ IsFC ((Finset.univ : Finset (Fin 9)).powersetCard 7)`.
57. **[C57] `k9_moduleA293_comparison`** (Theorem 2(c), supporting): For every `shift : Fin 9`, `(moduleA293 shift).card = 293`, `(moduleA173 shift).card + 120 = (moduleA293 shift).card`, `(431 / 879 : ℚ) < 86 / 173`, and `(86 / 173 : ℚ) < 1 / 2`.
58. **[C58] `k5_coatoms_isFC`** (Theorem 2(c), direct main): `HasExactUCMValue (upperLayer 5 4) (1 / 2)` and `IsFC (upperLayer 5 4)`.
59. **[C59] `k6_coatoms_not_isFC`** (Theorem 2(c), direct main): On `Fin 6`, (1) for every `j : Fin 6`, `IsUCM (upperLayer 6 5) (moduleA38 j)` and `(moduleA38 j).card = 38`, (2) `∑ j : Fin 6, (moduleA38 j).card = 228`, (3) for every `i : Fin 6`, `∑ j : Fin 6, elementFreq (moduleA38 j) i = 111`, (4) `UCMUpperBound (upperLayer 6 5) (37 / 76)`, and (5) `¬ IsFC (upperLayer 6 5)`.

### 2.4. Group D — Theorem 3: Pure-Trace Upset Layer-Cake, Seesaw Barrier, & All-Universe `|F| ≥ 19` Minimality (`CrossFiberSeesaw.lean`, `C60`–`C78`)

60. **[C60] `pureTrace_isUnionClosed`** (Theorem 3(a), supporting): For every `k : ℕ`, type `W` with `[DecidableEq W]`, and union-closed `F : Finset (Finset (Fin k ⊕ W))`, `IsUnionClosed (pureTrace F)`.
61. **[C61] `fiber_subset_union_pureTrace`** (Theorem 3(a), supporting): For every `k : ℕ`, type `W` with `[DecidableEq W]`, union-closed `F : Finset (Finset (Fin k ⊕ W))`, `Y ∈ traceFamily F`, and `Z ∈ pureTrace F`, `Y ∪ Z ∈ traceFamily F`, `fiber F Y ⊆ fiber F (Y ∪ Z)`, and `(fiber F Y).card ≤ (fiber F (Y ∪ Z)).card`.
62. **[C62] `fiberCard_mono_on_pureTrace`** (Theorem 3(a), supporting): For every `k : ℕ`, type `W` with `[DecidableEq W]`, union-closed `F : Finset (Finset (Fin k ⊕ W))`, and `Y₁, Y₂ ∈ pureTrace F` with `Y₁ ⊆ Y₂`, `(fiber F Y₁).card ≤ (fiber F Y₂).card`.
63. **[C63] `superlevel_isUpset_and_isUnionClosed`** (Theorem 3(a), supporting): For every `k : ℕ`, type `W` with `[DecidableEq W]`, union-closed `F : Finset (Finset (Fin k ⊕ W))`, and `t : ℕ`, `IsUpset (pureTrace F) (superlevel F t)` and `IsUnionClosed (superlevel F t)`.
64. **[C64] `pureTrace_upset_layer_cake`** (Theorem 3(a), direct main): For every `k : ℕ`, type `W` with `[DecidableEq W]`, union-closed `F : Finset (Finset (Fin k ⊕ W))`, `S_W : Finset W`, and weight `v : W → ℚ` satisfying `∀ w ∈ S_W, 0 ≤ v w` and `∀ U : Finset (Finset W), U.Nonempty → IsUpset (pureTrace F) U → (1 / 2 : ℚ) * (U.card : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq U w : ℚ)`, both `(1 / 2 : ℚ) * (M0 F : ℚ) ≤ ∑ w ∈ S_W, v w * (∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ))` and `(1 / 2 : ℚ) * (M0 F : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq F (Sum.inr w) : ℚ)` hold.
65. **[C65] `upset_frankl_boolean_cube`** (Theorem 3(a), compound core): For every type `W` with `[DecidableEq W]`, `W0 : Finset W`, `y ∈ W0`, and `U : Finset (Finset W)` satisfying `IsUpset W0.powerset U`, `U.card ≤ 2 * elementFreq U y`.
66. **[C66] `upset_frankl_of_singleton_mem`** (Theorem 3(a), compound core): For every type `W` with `[DecidableEq W]`, union-closed `G0 : Finset (Finset W)`, `a : W` with `{a} ∈ G0`, and `U : Finset (Finset W)` satisfying `IsUpset G0 U`, `U.card ≤ 2 * elementFreq U a`.
67. **[C67] `upset_frankl_card_universe_le_four`** (Theorem 3(a), direct main): For every type `W` with `[DecidableEq W]` and every union-closed `G0 : Finset (Finset W)` with `∅ ∈ G0`, `2 ≤ G0.card`, and `(familyUniverse G0).card ≤ 4`, there exists `a ∈ familyUniverse G0` such that every `U : Finset (Finset W)` with `IsUpset G0 U` satisfies `U.card ≤ 2 * elementFreq U a`.
68. **[C68] `upset_frankl_all_w3_bases`** (Theorem 3(a), compound core): For every union-closed `G0 : Finset (Finset (Fin 3))` with `∅ ∈ G0` and `2 ≤ G0.card`, there exists `a : Fin 3` such that every `U : Finset (Finset (Fin 3))` with `IsUpset G0 U` satisfies `U.card ≤ 2 * elementFreq U a`.
69. **[C69] `upset_frankl_all_w4_bases`** (Theorem 3(a), compound core): For every union-closed `G0 : Finset (Finset (Fin 4))` with `∅ ∈ G0` and `2 ≤ G0.card`, there exists `a : Fin 4` such that every `U : Finset (Finset (Fin 4))` with `IsUpset G0 U` satisfies `U.card ≤ 2 * elementFreq U a`.
70. **[C70] `two_regime_seesaw_bound`** (Theorem 3(b), compound core): For every `k : ℕ`, type `W` with `[DecidableEq W]`, `B : Finset (Finset (Fin k))`, `F : Finset (Finset (Fin k ⊕ W))` with `IsFCExtension B F`, `w : Fin k → ℚ`, and `c0, cPlus : ℚ` satisfying `∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A` and `∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A`, `c0 * (M0 F : ℚ) + cPlus * (MPlus F : ℚ) ≤ ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ)`.
71. **[C71] `two_regime_seesaw_M0_lower`** (Theorem 3(b), direct main): For every `k : ℕ`, type `W` with `[DecidableEq W]`, `B : Finset (Finset (Fin k))`, `F : Finset (Finset (Fin k ⊕ W))` with `IsFCExtension B F`, `w : Fin k → ℚ` with `IsWeightSimplex w`, and `c0, cPlus : ℚ` satisfying `∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A`, `∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A`, and `∀ i : Fin k, 2 * elementFreq F (Sum.inl i) < F.card`, `(cPlus - 1 / 2) * (F.card : ℚ) < (cPlus - c0) * (M0 F : ℚ)`.
72. **[C72] `ucm3_complete_spectrum`** (Theorem 3(b), compound core): For every `A : Finset (Finset (Fin 3))` with `IsUCM (baseMin 3) A`, `4 * A.card ≤ 3 * ∑ S ∈ A, S.card`, `∅ ∉ A → 12 * A.card ≤ 7 * ∑ S ∈ A, S.card`, `-1 ≤ twoS3 A`, and `twoS3 A < 0 → twoS3 A = -1 ∧ (A.card = 3 ∨ A.card = 5)`.
73. **[C73] `k3_seesaw_constant_fraction`** (Theorem 3(b), direct main): For every type `W` with `[DecidableEq W]` and every `F : Finset (Finset (Fin 3 ⊕ W))` satisfying `IsFCExtension (baseMin 3) F` and `∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card`, `9 * F.card < 16 * M0 F` and `9 * F.card < 128 * (pureTrace F).card`.
74. **[C74] `pairwise_excess_k3_forces_empty_and_singleton`** (Theorem 3(c), supporting): For every `A : Finset (Finset (Fin 3))` with `(Finset.univ : Finset (Fin 3)) ∈ A` and pairwise distinct `j1, j2, j3 : Fin 3`, if `twoE3 A j1 + twoE3 A j2 < 0`, then `(∅ : Finset (Fin 3)) ∈ A` and `({j3} : Finset (Fin 3)) ∈ A`.
75. **[C75] `all_universe_minimality_19`** (Theorem 3(c), direct main): For every type `W` with `[DecidableEq W]` and every `F : Finset (Finset (Fin 3 ⊕ W))` satisfying `IsFCExtension (baseMin 3) F` and `∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card`, setting `Zmax := (pureTrace F).biUnion id`: `fiber F ∅ = baseMin 3`, `Zmax ∈ pureTrace F`, `Zmax ≠ ∅`, `fiber F Zmax = Finset.univ`, `3 ≤ ((traceFamily F).filter (fun Y => twoS3 (fiber F Y) < 0)).card`, and `19 ≤ F.card`.
76. **[C76] `witnessF19_certified`** (Theorem 3(c), compound core): `IsFCExtension (baseMin 3) witnessF19`, `witnessF19.card = 19`, `∀ i : Fin 3, elementFreq witnessF19 (Sum.inl i) = 9`, and `∀ j : Fin 3, elementFreq witnessF19 (Sum.inr j) = 14`.
77. **[C77] `witnessF21_certified`** (Theorem 3(c), compound core): `IsFCExtension (baseMin 3) witnessF21`, `witnessF21.card = 21`, and `∀ i : Fin 3, elementFreq witnessF21 (Sum.inl i) = 10`.
78. **[C78] `witnessF29_certified`** (Theorem 3(c), compound core): `IsFCExtension (baseMin 3) witnessF29`, `witnessF29.card = 29`, `∀ i : Fin 3, elementFreq witnessF29 (Sum.inl i) = 14`, `(fiber witnessF29 Finset.univ).card = 1`, and `(fiber witnessF29 ((pureTrace witnessF29).biUnion id)).card = 8`.

---

## 3. Scope Boundaries, External Literature Context, & Open Problems

All `10` of `10` main proved sub-claims (all `78` compared theorems `C01`–`C78` above) are proved
completely inside the pure Lean 4 kernel (`0` unformalized claims of our own; `external_hypotheses = []`).
For complete transparency (matching `../BARRIERS.md`):

- **External literature cited for comparative context (not reproved in Lean 4):**
  - Balla (2011) asymptotic bound `s_k ≥ (log₂ k) / (2k)` (via Reimer 2003), cited for asymptotic comparison against our proved Picard floor `2 / (k + 2)` (`C43`) and all `14` exact minimax values for `k = 2..8` (`C49`).
  - Pulaj (2021/2023) linear formula `FC(3, k) = ⌊k / 2⌋ + 1`, cited for contrast against our proved quadratic Picard separation `FC_Mod(3, k) ≥ C(k - 1, 2) + 1` (`C20`).
  - External 9-shift frequency ratio `431 / 879` of the prior-work 293-set coatom module `moduleA293` (`dabeeruhlaq12-cell`); Lean proves `|moduleA293 shift| = 293 = |moduleA173 shift| + 120` and `431 / 879 < 86 / 173 < 1 / 2` (`C57`), while our own 173-set `86 / 173 < 1 / 2` refutation of `U_{7,9}` and `C([9], 7)` is proved completely in Lean (`C56`).
- **Representation and statement-level precision notes:**
  - `Mod`/`UCM`/`UCMPlus` minimax predicates quantify over rational simplex weights `Fin k → ℚ` rather than `Fin k → ℝ` (coinciding with the real minimax values because all incidence constraints and Farkas duals are integral).
  - `C53` (`k8_eight_coatom_only_suffices`) states the 5-way conjunction `¬ IsFC (k8SixSets G)` across the 5 canonical missing-3-edge graphs; the fact that its proof in `MinimaxAndCodim2.lean` uses only the 8 coatom subcubes (`[]` codimension-2 subcubes) is a property of the proof body rather than an existential conjunct in `Challenge.lean`.
  - Combinatorial enumeration counts cited in companion prose (`60` non-trivial union-closed bases with `∅` on `Fin 3`, `2,479` on `Fin 4`, `90` modules in `UCM(baseMin 3)`) are background counts of the finite domains universally quantified over in `C68`, `C69`, and `C72`; those theorems prove the stronger universal statements over all elements of each domain without asserting the domain cardinalities as conjuncts.
- **Registered open problems (not claimed or resolved):**
  - Frankl's 1979 union-closed sets conjecture; arbitrary-base upset-Frankl beyond Boolean cubes (`C65`), singleton-bearing bases (`C66`), and `|U(G₀)| ≤ 4` (`C67`); the exact leading constant of `FC_Mod(3, k)` for `k ≥ 6`; and open `FC(r, k)` values such as `FC(4, 9)`, `FC(5, 8)`, and `FC(6, 9)`.
