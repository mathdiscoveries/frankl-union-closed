/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Equiv.Basic

/-!
# Palomar Challenge: Frankl Union-Closed Picard-FC Theory, Minimax Floors, Codimension-2 Duals, and Cross-Fiber Seesaw Barriers

Frozen public definitions and 78 compared theorem statements verified by
`Solution.lean` (`FranklUnionClosed`), stated over Mathlib only with zero
proof-helper leakage and zero tactic blocks in definitions.

Covers all 10 main proved sub-claims in pure-kernel Lean 4:
- **Foundations:** Three-formulation equivalence of Frankl's property, Poonen
  averaging and FC sufficiency, Farkas dual refutation, permutation and
  generator invariance, and Picard directed-closure flow duality.
- **Theorem 1:** All-k Picard upper-layer dichotomy and middle-layer FC
  sufficiency; all-k exact 3-set star minimax formula `c_Mod(S_k) = c*(k) < 1/2`,
  quadratic separation `FC_Mod(3, k) >= C(k-1, 2) + 1`, exact `FC_Mod(3, 4) = 4`
  and `FC_Mod(3, 5) = 8` (`c_Mod(b_7) = 41/83`); Steiner triple system phase
  transition between Fano `STS(7)` (`60/121` vs `1/2`) and `AG(2, 3) = STS(9)` (`1/2`).
- **Theorem 2:** Spanning-base monotonicity, exact Picard floor `2/(k+2)` and
  uniqueness for `k >= 3`; all 14 exact minimax values of `c_Poonen` and
  `c_Poonen^+` for `k = 2..8`; solver-free `k = 8` 5-orbit Farkas duals and
  universal `FC(6, 8) >= 26`, compact 173-set `Z_9` refutation of `U_{7,9}`
  (`86/173`), and the `k = 5` vs `k = 6` coatom cutoff (`37/76`).
- **Theorem 3:** Pure-trace upset layer-cake inequality with single-atom
  upset-Frankl weights for all Boolean cubes `2^W`, all singleton-bearing bases,
  and every non-trivial union-closed base with `|U(G_0)| <= 4` (covering all `60`
  `|W| = 3` and all `2,479` `|W| = 4` bases); size-independent seesaw bounds
  `9|F| < 16 M_0` and `9|F| < 128 |G_0|`; unconditional all-universe minimality
  `|F| >= 19` and certified witnesses `F_19`, `F_21`, `F_29`.

Frankl's 1979 union-closed sets conjecture itself remains open.

Generated and checked by AI systems.
-/

@[expose] public section

namespace FranklUnionClosed

open scoped BigOperators

/-! ## Public Definitions: Foundations, Cone Hierarchy, Weights, & FC Extensions -/

/-- A finite family of finite sets is union-closed if it contains the union of any two members. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- The degree (frequency) of an element `x` in a finite family `F`. -/
def elementFreq {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun A => x ∈ A)).card

/-- The ground universe `U(F) = ⋃_{A ∈ F} A` of a finite family `F`. -/
def familyUniverse {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Finset α :=
  F.biUnion id

/-- A family `F` satisfies Frankl's condition if some element of its universe lies in at least
half of its members. -/
def SatisfiesFrankl {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∃ x ∈ familyUniverse F, F.card ≤ 2 * elementFreq F x

/-- Frankl's condition targeted on the fixed ground set `Fin k`. -/
def SatisfiesFranklOn {k : ℕ} (F : Finset (Finset (Fin k))) : Prop :=
  ∃ i : Fin k, F.card ≤ 2 * elementFreq F i

/-- The minimal spanning base `B_0(k) = {∅, [k]}` on `Fin k`. -/
def baseMin (k : ℕ) : Finset (Finset (Fin k)) :=
  {∅, Finset.univ}

/-- `A ∈ Mod(B)`: non-empty family closed under taking unions with members of `B`. -/
def IsMod {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop :=
  A.Nonempty ∧ ∀ X ∈ A, ∀ Y ∈ B, X ∪ Y ∈ A

/-- `A ∈ UCM(B)`: non-empty union-closed `B`-module (`Mod(B)` + self-union closure). -/
def IsUCM {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop :=
  IsMod B A ∧ IsUnionClosed A

/-- `A ∈ UCM_+(B)`: empty-free union-closed `B`-module. -/
def IsUCMPlus {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop :=
  IsUCM B A ∧ ∅ ∉ A

/-- A rational probability weight vector `w ∈ Δ_{k-1}` on `Fin k`. -/
def IsWeightSimplex {k : ℕ} (w : Fin k → ℚ) : Prop :=
  (∀ i : Fin k, 0 ≤ w i) ∧ ∑ i : Fin k, w i = 1

/-- Weight of a subset `S ⊆ Fin k` under weight vector `w`. -/
def setWeight {k : ℕ} (w : Fin k → ℚ) (S : Finset (Fin k)) : ℚ :=
  ∑ i ∈ S, w i

/-- Total weighted element frequency `∑_i w_i * d_A(i)`. -/
def weightedFreqSum {k : ℕ} (w : Fin k → ℚ) (A : Finset (Finset (Fin k))) : ℚ :=
  ∑ i : Fin k, w i * (elementFreq A i : ℚ)

/-- Lower bound `c_Mod(B) ≥ c`: there exists `w ∈ Δ_{k-1}` achieving ratio `≥ c` on `Mod(B)`. -/
def ModLowerBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ∃ w : Fin k → ℚ, IsWeightSimplex w ∧ ∀ A, IsMod B A → c * (A.card : ℚ) ≤ weightedFreqSum w A

/-- Upper bound `c_Mod(B) ≤ c`: every `w ∈ Δ_{k-1}` meets some `A ∈ Mod(B)` with ratio `≤ c`. -/
def ModUpperBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ∀ w : Fin k → ℚ, IsWeightSimplex w → ∃ A, IsMod B A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ)

/-- Exact minimax value `c_Mod(B) = c`. -/
def HasExactModValue {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ModLowerBound B c ∧ ModUpperBound B c

/-- Lower bound `c_Poonen(B) ≥ c`. -/
def UCMLowerBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ∃ w : Fin k → ℚ, IsWeightSimplex w ∧ ∀ A, IsUCM B A → c * (A.card : ℚ) ≤ weightedFreqSum w A

/-- Upper bound `c_Poonen(B) ≤ c`. -/
def UCMUpperBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ∀ w : Fin k → ℚ, IsWeightSimplex w → ∃ A, IsUCM B A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ)

/-- Exact minimax value `c_Poonen(B) = c`. -/
def HasExactUCMValue {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  UCMLowerBound B c ∧ UCMUpperBound B c

/-- Lower bound `c_Poonen^+(B) ≥ c` over empty-free union-closed `B`-modules. -/
def UCMPlusLowerBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ∃ w : Fin k → ℚ, IsWeightSimplex w ∧ ∀ A, IsUCMPlus B A → c * (A.card : ℚ) ≤ weightedFreqSum w A

/-- Upper bound `c_Poonen^+(B) ≤ c`. -/
def UCMPlusUpperBound {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  ∀ w : Fin k → ℚ, IsWeightSimplex w →
    ∃ A, IsUCMPlus B A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ)

/-- Exact empty-free minimax value `c_Poonen^+(B) = c`. -/
def HasExactUCMPlusValue {k : ℕ} (B : Finset (Finset (Fin k))) (c : ℚ) : Prop :=
  UCMPlusLowerBound B c ∧ UCMPlusUpperBound B c

/-- Embed a subset of `Fin k` into the left component of `Fin k ⊕ W`. -/
def embedLeft {k : ℕ} {W : Type*} [DecidableEq W] (S : Finset (Fin k)) : Finset (Fin k ⊕ W) :=
  S.map Function.Embedding.inl

/-- Extract the `Fin k`-part of a subset of `Fin k ⊕ W`. -/
def leftPart {k : ℕ} {W : Type*} [DecidableEq W] (X : Finset (Fin k ⊕ W)) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Sum.inl i ∈ X)

/-- Extract the `W`-part (outside trace) of a subset of `Fin k ⊕ W`. -/
def rightPart {k : ℕ} {W : Type*} [DecidableEq W] (X : Finset (Fin k ⊕ W)) : Finset W :=
  X.biUnion fun u => match u with | Sum.inl _ => ∅ | Sum.inr w => {w}

/-- The outside trace semilattice `G = {F \ [k] : F ∈ F}`. -/
def traceFamily {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W) :=
  F.image rightPart

/-- The inside fiber `A_Y = {S ⊆ [k] : S ⊔ Y ∈ F}` over an outside trace `Y`. -/
def fiber {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (Y : Finset W) : Finset (Finset (Fin k)) :=
  (F.filter (fun X => rightPart X = Y)).image leftPart

/-- `F` is a union-closed extension of `B ⊆ 2^{[k]}` on ground universe `Fin k ⊕ W`. -/
def IsFCExtension {k : ℕ} {W : Type*} [DecidableEq W]
    (B : Finset (Finset (Fin k))) (F : Finset (Finset (Fin k ⊕ W))) : Prop :=
  IsUnionClosed F ∧ ∀ S ∈ B, embedLeft S ∈ F

/-- `B ⊆ 2^{[k]}` is **Frankl-Complete (`FC`)** on `Fin k` if every non-empty finite union-closed
extension `F` of `B` over every finite universe `Fin k ⊕ W` has an atom in `Fin k` of frequency
at least `|F| / 2`. -/
def IsFC {k : ℕ} (B : Finset (Finset (Fin k))) : Prop :=
  ∀ (W : Type) [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))),
    IsFCExtension B F → (∃ X ∈ F, X.Nonempty) →
      ∃ i : Fin k, F.card ≤ 2 * elementFreq F (Sum.inl i)

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin k)` on a subset `S ⊆ Fin k`. -/
def permSet {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) : Finset (Fin k) :=
  S.map σ.toEmbedding

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin k)` on a family `F ⊆ 2^{[k]}`. -/
def permFamily {k : ℕ} (σ : Equiv.Perm (Fin k))
    (F : Finset (Finset (Fin k))) : Finset (Finset (Fin k)) :=
  F.image (permSet σ)

/-- Decode a natural-number bitmask `m` into a subset of `Fin k`. -/
def finsetOfMask (k m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Nat.testBit m i.1)

/-- Encode a subset `S ⊆ Fin k` as its natural-number bitmask `∑_{i ∈ S} 2^i`. -/
def maskOfFinset {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

/-! ## Public Definitions: Upper Layers, 3-Set Stars, `b_7`, Fano `STS(7)`, & `AG(2, 3)` -/

/-- The upper-layer union-closed family `U_{r, k} = {∅} ∪ {S ⊆ Fin k | r ≤ |S|}`. -/
def upperLayer (k r : ℕ) : Finset (Finset (Fin k)) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin k) => r ≤ S.card))

/-- The 3-set star `S_{d+1} = {T ∈ C([d+1], 3) : 0 ∈ T}` of cardinality `C(d, 2)` on `Fin (d + 1)`. -/
def star3 (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  Finset.univ.filter (fun T : Finset (Fin (d + 1)) => T.card = 3 ∧ (0 : Fin (d + 1)) ∈ T)

/-- Union-closure (with `∅`) of the 3-set star `star3 d`: `{∅} ∪ {S : 0 ∈ S ∧ 3 ≤ |S|}`. -/
def star3Closure (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ 3 ≤ S.card))

/-- Exact numerator `(d - 1) 2^d - d^2 + d` of `c_Mod(S_{d+1})`. -/
def star3Num (d : ℕ) : ℚ :=
  ((d : ℚ) - 1) * (2 : ℚ) ^ d - (d : ℚ) ^ 2 + (d : ℚ)

/-- Exact denominator `(d - 1) 2^{d+1} - 2d^2 + 2d + 1` of `c_Mod(S_{d+1})`. -/
def star3Denom (d : ℕ) : ℚ :=
  ((d : ℚ) - 1) * (2 : ℚ) ^ (d + 1) - 2 * (d : ℚ) ^ 2 + 2 * (d : ℚ) + 1

/-- Exact minimax Picard value `c^*(d + 1) = c_Mod(S_{d+1})`. -/
def cStar (d : ℕ) : ℚ :=
  star3Num d / star3Denom d

/-- The 3 excluded triples `M = {{0,3,4}, {1,2,3}, {1,2,4}}` defining the $K_4^{(3)}$-free Turán
7-triple family `b_7` on `Fin 5`. -/
def b7Missing : Finset (Finset (Fin 5)) :=
  {{0, 3, 4}, {1, 2, 3}, {1, 2, 4}}

/-- The 7-triple family `b7Triples = C([5], 3) \ M` on `Fin 5`. -/
def b7Triples : Finset (Finset (Fin 5)) :=
  ((Finset.univ : Finset (Fin 5)).powersetCard 3) \ b7Missing

/-- Union-closure (with `∅`) of `b7Triples`: `{∅} ∪ {S : 3 ≤ |S| ∧ S ∉ b7Missing}`. -/
def b7Closure : Finset (Finset (Fin 5)) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin 5) => 3 ≤ S.card ∧ S ∉ b7Missing))

/-- The 7 blocks (lines) of the Fano plane `STS(7)` as subsets of `Fin 7`. -/
def fanoBlocks : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2}}

/-- The 7 hyperovals (line complements `[7] \ L`) of the Fano plane `STS(7)`. -/
def fanoHyperovals : Finset (Finset (Fin 7)) :=
  fanoBlocks.image compl

/-- Union-closure (with `∅`) of the Fano plane `STS(7)` (`37` sets, `0` four-sets):
`{∅} ∪ fanoBlocks ∪ {S : 5 ≤ |S|}`. -/
def fanoClosure : Finset (Finset (Fin 7)) :=
  insert ∅ (fanoBlocks ∪ Finset.univ.filter (fun S : Finset (Fin 7) => 5 ≤ S.card))

/-- The 121-set hyperoval-complement closure `A_121 = 2^{[7]} \ fanoHyperovals ∈ Mod(STS(7))`. -/
def fanoCut121 : Finset (Finset (Fin 7)) :=
  Finset.univ \ fanoHyperovals

/-- The 12 line bitmasks of the affine plane `AG(2, 3) = STS(9)` on `Fin 9` (`𝔽_3^2`). -/
def ag23GensMasks : List ℕ := [7, 73, 273, 161, 266, 146, 98, 140, 84, 292, 56, 448]

/-- The 12 lines of `AG(2, 3) = STS(9)` as explicit 3-subsets of `Fin 9`
(identifying `i : Fin 9` with `(i / 3, i % 3) ∈ 𝔽_3^2`). -/
def ag23Blocks : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7}, {1, 3, 8}, {1, 4, 7},
   {1, 5, 6}, {2, 3, 7}, {2, 4, 6}, {2, 5, 8}, {3, 4, 5}, {6, 7, 8}}

/-- Pure-kernel predicate testing whether a bitmask `m` lies in the union-closure (with `∅`)
of `ag23Blocks` (equals the bitwise OR of all generator masks contained in `m`). -/
def ag23MaskInClosure (m : ℕ) : Bool :=
  (ag23GensMasks.foldl (fun acc g => if (g &&& m) == g then acc ||| g else acc) 0) == m

/-- Exact union-closure (with `∅`) of the 12 lines of `AG(2, 3) = STS(9)` (`197` sets). -/
def ag23Closure : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S => ag23MaskInClosure (maskOfFinset S) = true)

/-! ## Public Definitions: Cyclic Intervals, `k = 8` Missing Graphs, & Codimension-2 Modules -/

/-- Cyclic `m`-element interval `{shift, shift + 1, ..., shift + m - 1} mod k` in `Fin k`. -/
def cyclicInterval (k m : ℕ) (shift : Fin k) : Finset (Fin k) :=
  (Finset.range m).image (fun r => ⟨(shift.1 + r) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) shift.isLt)⟩)

/-- Given a 3-edge missing graph `H` (a family of 2-subsets of `Fin 8`), the 25-element family
of 6-subsets `{[8] \ e : e ∈ C([8], 2) \ H}`. -/
def k8SixSets (H : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8)) :=
  ((Finset.univ : Finset (Fin 8)).powersetCard 6).filter (fun S => Sᶜ ∉ H)

/-- Union-closure (with `∅`) of `k8SixSets H`: `{∅} ∪ {S : 6 ≤ |S| ∧ Sᶜ ∉ H}`. -/
def k8Closure25 (H : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8)) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H))

/-- The 5 non-isomorphic 3-edge missing graphs on `Fin 8`. -/
def k8Graph3K2 : Finset (Finset (Fin 8)) := {{0, 1}, {2, 3}, {4, 5}}

def k8GraphP3K2 : Finset (Finset (Fin 8)) := {{0, 1}, {1, 2}, {3, 4}}

def k8GraphK13 : Finset (Finset (Fin 8)) := {{0, 1}, {0, 2}, {0, 3}}

def k8GraphP4 : Finset (Finset (Fin 8)) := {{0, 1}, {1, 2}, {2, 3}}

def k8GraphK3 : Finset (Finset (Fin 8)) := {{0, 1}, {1, 2}, {0, 2}}

/-- The compact **173-set** codimension-2 $\mathbb{Z}_9$-shifted union-closed module
`A_173(shift) = 2^{cyclicInterval 9 7 shift} ∪ {S ⊆ Fin 9 : 7 ≤ |S|}` in `UCM(U_{7, 9})`. -/
def moduleA173 (shift : Fin 9) : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S : Finset (Fin 9) => S ⊆ cyclicInterval 9 7 shift ∨ 7 ≤ S.card)

/-- The 293-set coatom module `A_293(shift) = 2^{cyclicInterval 9 8 shift} ∪ {S : 7 ≤ |S|}`
noted by `dabeeruhlaq12-cell` (`431/879 < 1/2`), for exact side-by-side comparison. -/
def moduleA293 (shift : Fin 9) : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S : Finset (Fin 9) => S ⊆ cyclicInterval 9 8 shift ∨ 7 ≤ S.card)

/-- **Coatom Cutoff at $k = 6$ (`FC(5, 6) = ∞`):**
6 shifts of the 38-set coatom module `2^{[6] \ {j}} ∪ {|S| ≥ 5}` give total weight
`6 * 38 = 228` and uniform atom degree `111`, ratio `111 / 228 = 37 / 76 < 1 / 2`, refuting `IsFC`. -/
def moduleA38 (j : Fin 6) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter (fun S : Finset (Fin 6) => S ⊆ Finset.univ.erase j ∨ 5 ≤ S.card)

/-! ## Public Definitions: Pure-Trace Decomposition, Upsets, `k = 3` Excess, & Witnesses -/

/-- The pure-trace sub-semilattice `G_0 = {Y ∈ G : ∅ ∈ A_Y} ≡ F ∩ 2^W`. -/
def pureTrace {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W) :=
  (traceFamily F).filter (fun Y => (∅ : Finset (Fin k)) ∈ fiber F Y)

/-- The empty-free trace set `G_+ = {Y ∈ G : ∅ ∉ A_Y} = G \ G_0`. -/
def emptyFreeTrace {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W) :=
  (traceFamily F).filter (fun Y => (∅ : Finset (Fin k)) ∉ fiber F Y)

/-- Total cardinality `M_0 = ∑_{Y ∈ G_0} |A_Y|` carried by pure-trace fibers. -/
def M0 {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : ℕ :=
  ∑ Y ∈ pureTrace F, (fiber F Y).card

/-- Total cardinality `M_+ = ∑_{Y ∈ G_+} |A_Y|` carried by empty-free fibers. -/
def MPlus {k : ℕ} {W : Type*} [DecidableEq W] (F : Finset (Finset (Fin k ⊕ W))) : ℕ :=
  ∑ Y ∈ emptyFreeTrace F, (fiber F Y).card

/-- An upset (upward-closed subfamily) `U ⊆ G` under subset inclusion `⊆`. -/
def IsUpset {W : Type*} [DecidableEq W] (G U : Finset (Finset W)) : Prop :=
  U ⊆ G ∧ ∀ Y ∈ U, ∀ Z ∈ G, Y ⊆ Z → Z ∈ U

/-- The `t`-th superlevel set `U_{≥ t} = {Y ∈ G_0 : t ≤ |A_Y|}` of `m|_{G_0}`. -/
def superlevel {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (t : ℕ) : Finset (Finset W) :=
  (pureTrace F).filter (fun Y => t ≤ (fiber F Y).card)

/-- Scaled per-atom excess `2 * e_i(A) = 2 * d_A(i) - |A|` on `Fin 3`. -/
def twoE3 (A : Finset (Finset (Fin 3))) (i : Fin 3) : ℤ :=
  2 * (elementFreq A i : ℤ) - (A.card : ℤ)

/-- Scaled total excess `2 * s(A) = ∑_{i : Fin 3} (2 * d_A(i) - |A|) = 2 * ∑_{S ∈ A} |S| - 3 * |A|`. -/
def twoS3 (A : Finset (Finset (Fin 3))) : ℤ :=
  ∑ i : Fin 3, twoE3 A i

/-- Helper building a union-closed extension from explicit `(fiber_A, trace_Y)` pairs. -/
def familyOfFibers {k m : ℕ} (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m))) :
    Finset (Finset (Fin k ⊕ Fin m)) :=
  pairs.foldl (fun acc p => acc ∪ p.1.image (fun S => S.disjSum p.2)) ∅

/-- Pure-kernel bitmask-verified constructor for `familyOfFibers` on `Fin 3 ⊕ Fin m`:
decodes `List (ℕ × ℕ)` of `(fiber3Mask, traceMMask)` into `Finset (Finset (Fin 3)) × Finset (Fin m)`. -/
def decodeFam3 (fm : ℕ) : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Finset (Fin 3))).filter (fun S => Nat.testBit fm (maskOfFinset S))

/-- Sharp 19-set union-closed extension `F_19 ⊆ 2^{[3] ⊕ [3]}` attaining equality in Theorem 3(c)
(`9/19 < 1/2` on all three inside atoms, `14/19 > 1/2` on all three outside atoms). -/
def witnessF19Spec : List (ℕ × ℕ) :=
  [(129, 0), (131, 6), (133, 5), (145, 3), (255, 7)]

def witnessF19 : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  familyOfFibers (witnessF19Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 3 p.2)))

/-- Boundary witness `F_21 ⊆ 2^{[3] ⊕ [3]}`: realizes a shared 5-set
negative-surplus fiber `2^{{1, 2}} ∪ {[3]}` (`Z^{(1)} = Z^{(2)}`) with all inside degrees `10/21 < 1/2`. -/
def witnessF21Spec : List (ℕ × ℕ) :=
  [(129, 0), (131, 6), (131, 5), (213, 3), (255, 7)]

def witnessF21 : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  familyOfFibers (witnessF21Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 3 p.2)))

/-- Boundary witness `F_29 ⊆ 2^{[3] ⊕ [7]}`: realizes global top fiber
`|A_{Y_max}| = 1` (not `8`) while pure-trace maximum achieves `|A_{Z_max}| = 8`, with all
three inside degrees `14/29 < 1/2`. -/
def witnessF29Spec : List (ℕ × ℕ) :=
  [(129, 0), (131, 62), (133, 61), (145, 59), (131, 55), (133, 47), (145, 31), (255, 63), (128, 127)]

def witnessF29 : Finset (Finset (Fin 3 ⊕ Fin 7)) :=
  familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2)))

/-! ## Compared Theorems: Foundations (`Basic`) -/

theorem frankl_three_formulations_equiv (α : Type*) [DecidableEq α] :
    ((∀ F : Finset (Finset α), IsUnionClosed F → (∃ A ∈ F, A.Nonempty) → SatisfiesFrankl F) ↔
     (∀ F : Finset (Finset α), IsUnionClosed F → ∅ ∈ F → 2 ≤ F.card → SatisfiesFrankl F)) ∧
    ((∀ F : Finset (Finset α), IsUnionClosed F → ∅ ∈ F → 2 ≤ F.card → SatisfiesFrankl F) ↔
     (∀ F : Finset (Finset α), IsUnionClosed F → F.Nonempty → ∅ ∉ F →
        ∃ x ∈ familyUniverse F, F.card < 2 * elementFreq F x)) := by
  sorry

theorem weightedAvg_ge_half_implies_frankl {k : ℕ} {w : Fin k → ℚ}
    (hw : IsWeightSimplex w) {A : Finset (Finset (Fin k))}
    (havg : (1 / 2 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum w A) :
    SatisfiesFranklOn A := by
  sorry

theorem isFC_of_ucmLowerBound_half {k : ℕ} {B : Finset (Finset (Fin k))}
    (hlo : UCMLowerBound B (1 / 2)) : IsFC B := by
  sorry

theorem isFC_of_modLowerBound_half {k : ℕ} {B : Finset (Finset (Fin k))}
    (hlo : ModLowerBound B (1 / 2)) : IsFC B := by
  sorry

theorem not_isFC_of_farkas_ucm {k : ℕ} {ι : Type*} (s : Finset ι)
    {B : Finset (Finset (Fin k))} (hBUC : IsUnionClosed B)
    (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
    (hM : ∀ r ∈ s, lam r ≠ 0 → IsUCM B (M r))
    (hdef : ∀ i : Fin k,
      2 * ∑ r ∈ s, lam r * elementFreq (M r) i < ∑ r ∈ s, lam r * (M r).card) :
    ¬ IsFC B := by
  sorry

theorem isFC_permFamily_iff {k : ℕ} (σ : Equiv.Perm (Fin k))
    (B : Finset (Finset (Fin k))) :
    IsFC (permFamily σ B) ↔ IsFC B := by
  sorry

theorem isFC_insert_empty_iff {k : ℕ} (B : Finset (Finset (Fin k))) :
    IsFC (insert ∅ B) ↔ IsFC B := by
  sorry

theorem isFC_iff_of_generated {k : ℕ} {B_raw B : Finset (Finset (Fin k))}
    (hsub : B_raw ⊆ B)
    (hgen : ∀ (F : Finset (Finset (Fin k))), IsUnionClosed F → ∅ ∈ F → B_raw ⊆ F → B ⊆ F) :
    IsFC B_raw ↔ IsFC B := by
  sorry

theorem sum_excess_nonneg_of_picardFlow {k : ℕ} {B : Finset (Finset (Fin k))}
    (e : Finset (Fin k) → ℚ) (f : Finset (Fin k) → Finset (Fin k) → ℚ)
    (hf_nonneg : ∀ S T, 0 ≤ f S T)
    (hf_arc : ∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A)
    (hbal : ∀ S, 0 ≤ e S + (∑ T, f S T) - (∑ T, f T S))
    {A : Finset (Finset (Fin k))} (hA : IsMod B A) :
    0 ≤ ∑ S ∈ A, e S := by
  sorry

theorem modLowerBound_of_picardFlow {k : ℕ} {B : Finset (Finset (Fin k))}
    (w : Fin k → ℚ) (hw : IsWeightSimplex w) (τ : ℚ)
    (f : Finset (Fin k) → Finset (Fin k) → ℚ)
    (hf_nonneg : ∀ S T, 0 ≤ f S T)
    (hf_arc : ∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A)
    (hbal : ∀ S, 0 ≤ (setWeight w S - τ) + (∑ T, f S T) - (∑ T, f T S)) :
    ModLowerBound B τ := by
  sorry

/-! ## Compared Theorems: Theorem 1 — Picard Dichotomy, 3-Set Stars, & Steiner Transition -/

theorem upperLayer_picard_dichotomy {k r : ℕ} (hk : 2 ≤ k) (_hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ModLowerBound (upperLayer k r) (1 / 2) ↔ r ≤ k / 2 + 1 := by
  sorry

theorem upperLayer_isFC {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k / 2 + 1) :
    IsFC (upperLayer k r) := by
  sorry

theorem picard_fc_of_contains_middle_layer {k : ℕ} (hk : 2 ≤ k)
    {B : Finset (Finset (Fin k))} (hUC : IsUnionClosed B) (h0 : ∅ ∈ B)
    (hmid : ∀ S : Finset (Fin k), S.card = k / 2 + 1 → S ∈ B) :
    HasExactModValue B (1 / 2) ∧ IsFC B := by
  sorry

theorem star3_card (d : ℕ) : (star3 d).card = Nat.choose d 2 := by
  sorry

theorem star3Closure_isUnionClosed (d : ℕ) : IsUnionClosed (star3Closure d) := by
  sorry

theorem star3Closure_generated (d : ℕ) (F : Finset (Finset (Fin (d + 1))))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : star3 d ⊆ F) :
    star3Closure d ⊆ F := by
  sorry

theorem cStar_lt_half {d : ℕ} (hd : 3 ≤ d) : cStar d < 1 / 2 := by
  sorry

theorem star3_hasExactModValue {d : ℕ} (hd : 3 ≤ d) :
    HasExactModValue (star3Closure d) (cStar d) := by
  sorry

theorem star3_exact_values_k4_to_k9 :
    HasExactModValue (star3Closure 3) (10 / 21) ∧
    HasExactModValue (star3Closure 4) (36 / 73) ∧
    HasExactModValue (star3Closure 5) (108 / 217) ∧
    HasExactModValue (star3Closure 6) (290 / 581) ∧
    HasExactModValue (star3Closure 7) (726 / 1453) ∧
    HasExactModValue (star3Closure 8) (1736 / 3473) := by
  sorry

theorem fcMod_3_quadratic_separation {k : ℕ} (hk : 3 ≤ k) :
    ∃ (T B : Finset (Finset (Fin k))),
      (∀ S ∈ T, S.card = 3) ∧
      T.card = Nat.choose (k - 1) 2 ∧
      T ⊆ B ∧ ∅ ∈ B ∧ IsUnionClosed B ∧
      (∀ F, IsUnionClosed F → ∅ ∈ F → T ⊆ F → B ⊆ F) ∧
      ¬ ModLowerBound B (1 / 2) := by
  sorry

theorem fcMod_3_4_exact :
    (∃ T B : Finset (Finset (Fin 4)), (∀ S ∈ T, S.card = 3) ∧ T.card = 3 ∧ T ⊆ B ∧ ∅ ∈ B ∧
      IsUnionClosed B ∧ (∀ F, IsUnionClosed F → ∅ ∈ F → T ⊆ F → B ⊆ F) ∧
      ¬ ModLowerBound B (1 / 2)) ∧
    (∀ T B : Finset (Finset (Fin 4)), (∀ S ∈ T, S.card = 3) → T.card = 4 → T ⊆ B → ∅ ∈ B →
      IsUnionClosed B → ModLowerBound B (1 / 2)) := by
  sorry

theorem b7Triples_card : b7Triples.card = 7 := by
  sorry

theorem b7Closure_isUnionClosed : IsUnionClosed b7Closure := by
  sorry

theorem b7Closure_generated (F : Finset (Finset (Fin 5)))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : b7Triples ⊆ F) :
    b7Closure ⊆ F := by
  sorry

theorem b7_hasExactModValue : HasExactModValue b7Closure (41 / 83) := by
  sorry

theorem eight_triples_fin5_modLowerBound_half {T B : Finset (Finset (Fin 5))}
    (hT3 : ∀ S ∈ T, S.card = 3) (hTcard : T.card = 8) (hTB : T ⊆ B) (hUC : IsUnionClosed B) :
    ModLowerBound B (1 / 2) := by
  sorry

theorem fcMod_3_5_exact :
    (b7Triples.card = 7 ∧ (∀ S ∈ b7Triples, S.card = 3) ∧
      HasExactModValue b7Closure (41 / 83) ∧ ¬ ModLowerBound b7Closure (1 / 2)) ∧
    (∀ T B : Finset (Finset (Fin 5)), (∀ S ∈ T, S.card = 3) → T.card = 8 → T ⊆ B →
      IsUnionClosed B → ModLowerBound B (1 / 2)) := by
  sorry

theorem fano_basic_counts :
    fanoBlocks.card = 7 ∧
    fanoClosure.card = 37 ∧
    (fanoClosure.filter (fun S => S.card = 4)).card = 0 ∧
    fanoCut121.card = 121 := by
  sorry

theorem fanoClosure_isUnionClosed : IsUnionClosed fanoClosure := by
  sorry

theorem fanoClosure_generated (F : Finset (Finset (Fin 7)))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : fanoBlocks ⊆ F) :
    fanoClosure ⊆ F := by
  sorry

theorem fano_hasExactModValue : HasExactModValue fanoClosure (60 / 121) := by
  sorry

theorem fano_hasExactUCMValue : HasExactUCMValue fanoClosure (1 / 2) := by
  sorry

theorem fano_isFC : IsFC fanoBlocks := by
  sorry

theorem ag23_is_steiner_triple_system :
    ag23Blocks.card = 12 ∧
    (∀ L ∈ ag23Blocks, L.card = 3 ∧
      (∑ i ∈ L, i.1 / 3) % 3 = 0 ∧ (∑ i ∈ L, i.1 % 3) % 3 = 0) ∧
    (∀ a b : Fin 9, a ≠ b → (ag23Blocks.filter (fun L => a ∈ L ∧ b ∈ L)).card = 1) := by
  sorry

theorem ag23Closure_isUnionClosed : IsUnionClosed ag23Closure := by
  sorry

theorem ag23Closure_generated (F : Finset (Finset (Fin 9)))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : ag23Blocks ⊆ F) :
    ag23Closure ⊆ F := by
  sorry

theorem ag23_closure_size_197 : ag23Closure.card = 197 := by
  sorry

theorem ag23_hasExactModValue : HasExactModValue ag23Blocks (1 / 2) := by
  sorry

theorem ag23_hasExactUCMValue : HasExactUCMValue ag23Blocks (1 / 2) := by
  sorry

theorem ag23_isFC : IsFC ag23Blocks := by
  sorry

theorem steiner_sts7_vs_sts9_phase_transition :
    HasExactModValue fanoClosure (60 / 121) ∧
    ¬ ModLowerBound fanoClosure (1 / 2) ∧
    HasExactUCMValue fanoClosure (1 / 2) ∧
    IsFC fanoBlocks ∧
    ag23Blocks.card = 12 ∧
    HasExactModValue ag23Blocks (1 / 2) ∧
    IsFC ag23Blocks := by
  sorry

/-! ## Compared Theorems: Theorem 2 — Minimax Floors & Solver-Free Codimension-2 Duals -/

theorem spanning_base_monotone {k : ℕ} {B : Finset (Finset (Fin k))}
    (hUC : IsUnionClosed B) (h0 : ∅ ∈ B) (hspan : familyUniverse B = Finset.univ) :
    (∀ c, ModLowerBound (baseMin k) c → ModLowerBound B c) ∧
    (∀ c, UCMLowerBound (baseMin k) c → UCMLowerBound B c) ∧
    (∀ c, UCMPlusLowerBound (baseMin k) c → UCMPlusLowerBound B c) := by
  sorry

theorem baseMin_hasExactModValue {k : ℕ} (hk : 2 ≤ k) :
    HasExactModValue (baseMin k) (2 / ((k : ℚ) + 2)) := by
  sorry

theorem baseMin_unique_mod_minimizer {k : ℕ} (hk : 3 ≤ k)
    {B : Finset (Finset (Fin k))} (hUC : IsUnionClosed B) (h0 : ∅ ∈ B)
    (hspan : familyUniverse B = Finset.univ) (hne : B ≠ baseMin k) :
    ModLowerBound B (2 / ((k : ℚ) + 2) + 1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k)) ∧
    ¬ HasExactModValue B (2 / ((k : ℚ) + 2)) := by
  sorry

theorem k2_spanning_base_mod_tie {B : Finset (Finset (Fin 2))}
    (hUC : IsUnionClosed B) (h0 : ∅ ∈ B) (hspan : familyUniverse B = Finset.univ) :
    HasExactModValue B (1 / 2) := by
  sorry

theorem baseMin_ucmUpperBound_subcube {k m : ℕ} (hk : 2 ≤ k) (_hm1 : 1 ≤ m) (hmk : m < k) :
    UCMUpperBound (baseMin k)
      (((m : ℚ) * (2 : ℚ) ^ (m - 1) + (k : ℚ)) / ((k : ℚ) * ((2 : ℚ) ^ m + 1))) := by
  sorry

theorem baseMin_ucmPlusUpperBound_subcube {k m : ℕ} (hk : 2 ≤ k) (_hm1 : 1 ≤ m) (hmk : m < k) :
    UCMPlusUpperBound (baseMin k)
      (((m : ℚ) * (2 : ℚ) ^ (m - 1) + (k : ℚ)) / ((k : ℚ) * (2 : ℚ) ^ m)) := by
  sorry

theorem baseMin_ucmPlusUpperBound_full {k : ℕ} (hk : 2 ≤ k) :
    UCMPlusUpperBound (baseMin k) ((2 : ℚ) ^ (k - 1) / ((2 : ℚ) ^ k - 1)) := by
  sorry

theorem minima_spectrum_k2_to_k8 :
    (HasExactUCMValue (baseMin 2) (1 / 2) ∧ HasExactUCMPlusValue (baseMin 2) (2 / 3)) ∧
    (HasExactUCMValue (baseMin 3) (4 / 9) ∧ HasExactUCMPlusValue (baseMin 3) (4 / 7)) ∧
    (HasExactUCMValue (baseMin 4) (2 / 5) ∧ HasExactUCMPlusValue (baseMin 4) (1 / 2)) ∧
    (HasExactUCMValue (baseMin 5) (9 / 25) ∧ HasExactUCMPlusValue (baseMin 5) (17 / 40)) ∧
    (HasExactUCMValue (baseMin 6) (1 / 3) ∧ HasExactUCMPlusValue (baseMin 6) (3 / 8)) ∧
    (HasExactUCMValue (baseMin 7) (19 / 63) ∧ HasExactUCMPlusValue (baseMin 7) (19 / 56)) ∧
    (HasExactUCMValue (baseMin 8) (5 / 18) ∧ HasExactUCMPlusValue (baseMin 8) (5 / 16)) := by
  sorry

theorem k8Closure25_isUnionClosed {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) : IsUnionClosed (k8Closure25 H) := by
  sorry

theorem k8Closure25_generated {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3)
    (F : Finset (Finset (Fin 8))) (hUC : IsUnionClosed F) (h0 : ∅ ∈ F)
    (hsub : k8SixSets H ⊆ F) : k8Closure25 H ⊆ F := by
  sorry

theorem k8_five_orbits_farkas_certs :
    (UCMUpperBound (k8Closure25 k8Graph3K2) (2369 / 4741) ∧ ¬ IsFC (k8SixSets k8Graph3K2)) ∧
    (UCMUpperBound (k8Closure25 k8GraphP3K2) (2959 / 5922) ∧ ¬ IsFC (k8SixSets k8GraphP3K2)) ∧
    (UCMUpperBound (k8Closure25 k8GraphK13) (987 / 1975) ∧ ¬ IsFC (k8SixSets k8GraphK13)) ∧
    (UCMUpperBound (k8Closure25 k8GraphP4) (893 / 1787) ∧ ¬ IsFC (k8SixSets k8GraphP4)) ∧
    (UCMUpperBound (k8Closure25 k8GraphK3) (2707 / 5420) ∧ ¬ IsFC (k8SixSets k8GraphK3)) := by
  sorry

theorem k8_eight_coatom_only_suffices :
    ¬ IsFC (k8SixSets k8Graph3K2) ∧
    ¬ IsFC (k8SixSets k8GraphP3K2) ∧
    ¬ IsFC (k8SixSets k8GraphK13) ∧
    ¬ IsFC (k8SixSets k8GraphP4) ∧
    ¬ IsFC (k8SixSets k8GraphK3) := by
  sorry

theorem k8_three_edge_graph_classification {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3) :
    ∃ σ : Equiv.Perm (Fin 8),
      permFamily σ k8Graph3K2 = H ∨
      permFamily σ k8GraphP3K2 = H ∨
      permFamily σ k8GraphK13 = H ∨
      permFamily σ k8GraphP4 = H ∨
      permFamily σ k8GraphK3 = H := by
  sorry

theorem k8_all_25_sixSets_not_isFC {T : Finset (Finset (Fin 8))}
    (hT6 : ∀ S ∈ T, S.card = 6) (hTcard : T.card = 25) : ¬ IsFC T := by
  sorry

theorem k9_u79_moduleA173_refutation :
    (∀ shift : Fin 9, IsUCM (upperLayer 9 7) (moduleA173 shift) ∧ (moduleA173 shift).card = 173) ∧
    (∑ shift : Fin 9, (moduleA173 shift).card = 1557) ∧
    (∀ i : Fin 9, ∑ shift : Fin 9, elementFreq (moduleA173 shift) i = 774) ∧
    UCMUpperBound (upperLayer 9 7) (86 / 173) ∧
    ¬ IsFC (upperLayer 9 7) ∧
    ¬ IsFC ((Finset.univ : Finset (Fin 9)).powersetCard 7) := by
  sorry

theorem k9_moduleA293_comparison (shift : Fin 9) :
    (moduleA293 shift).card = 293 ∧
    (moduleA173 shift).card + 120 = (moduleA293 shift).card ∧
    (431 / 879 : ℚ) < 86 / 173 ∧ (86 / 173 : ℚ) < 1 / 2 := by
  sorry

theorem k5_coatoms_isFC : HasExactUCMValue (upperLayer 5 4) (1 / 2) ∧ IsFC (upperLayer 5 4) := by
  sorry

theorem k6_coatoms_not_isFC :
    (∀ j : Fin 6, IsUCM (upperLayer 6 5) (moduleA38 j) ∧ (moduleA38 j).card = 38) ∧
    (∑ j : Fin 6, (moduleA38 j).card = 228) ∧
    (∀ i : Fin 6, ∑ j : Fin 6, elementFreq (moduleA38 j) i = 111) ∧
    UCMUpperBound (upperLayer 6 5) (37 / 76) ∧
    ¬ IsFC (upperLayer 6 5) := by
  sorry

/-! ## Compared Theorems: Theorem 3 — Upset Layer-Cake, Seesaw Bounds, & `|F| >= 19` Minimality -/

theorem pureTrace_isUnionClosed {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F) :
    IsUnionClosed (pureTrace F) := by
  sorry

theorem fiber_subset_union_pureTrace {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F)
    {Y Z : Finset W} (hY : Y ∈ traceFamily F) (hZ : Z ∈ pureTrace F) :
    Y ∪ Z ∈ traceFamily F ∧ fiber F Y ⊆ fiber F (Y ∪ Z) ∧
      (fiber F Y).card ≤ (fiber F (Y ∪ Z)).card := by
  sorry

theorem fiberCard_mono_on_pureTrace {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F)
    {Y₁ Y₂ : Finset W} (hY₁ : Y₁ ∈ pureTrace F) (hY₂ : Y₂ ∈ pureTrace F) (hsub : Y₁ ⊆ Y₂) :
    (fiber F Y₁).card ≤ (fiber F Y₂).card := by
  sorry

theorem superlevel_isUpset_and_isUnionClosed {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F) (t : ℕ) :
    IsUpset (pureTrace F) (superlevel F t) ∧ IsUnionClosed (superlevel F t) := by
  sorry

theorem pureTrace_upset_layer_cake {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F)
    (S_W : Finset W) (v : W → ℚ) (hv_nonneg : ∀ w ∈ S_W, 0 ≤ v w)
    (hupset : ∀ U : Finset (Finset W), U.Nonempty → IsUpset (pureTrace F) U →
      (1 / 2 : ℚ) * (U.card : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq U w : ℚ)) :
    (1 / 2 : ℚ) * (M0 F : ℚ) ≤
      ∑ w ∈ S_W, v w * (∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ)) ∧
    (1 / 2 : ℚ) * (M0 F : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq F (Sum.inr w) : ℚ) := by
  sorry

theorem upset_frankl_boolean_cube {W : Type*} [DecidableEq W]
    (W0 : Finset W) {y : W} (hy : y ∈ W0)
    {U : Finset (Finset W)} (hU : IsUpset W0.powerset U) :
    U.card ≤ 2 * elementFreq U y := by
  sorry

theorem upset_frankl_of_singleton_mem {W : Type*} [DecidableEq W]
    {G0 : Finset (Finset W)} (hUC : IsUnionClosed G0) {a : W} (ha : ({a} : Finset W) ∈ G0)
    {U : Finset (Finset W)} (hU : IsUpset G0 U) :
    U.card ≤ 2 * elementFreq U a := by
  sorry

theorem upset_frankl_card_universe_le_four {W : Type*} [DecidableEq W]
    {G0 : Finset (Finset W)} (hUC : IsUnionClosed G0) (h0 : ∅ ∈ G0)
    (hcard : 2 ≤ G0.card) (huniv : (familyUniverse G0).card ≤ 4) :
    ∃ a ∈ familyUniverse G0, ∀ U : Finset (Finset W), IsUpset G0 U →
      U.card ≤ 2 * elementFreq U a := by
  sorry

theorem upset_frankl_all_w3_bases
    {G0 : Finset (Finset (Fin 3))} (hUC : IsUnionClosed G0) (h0 : ∅ ∈ G0)
    (hcard : 2 ≤ G0.card) :
    ∃ a : Fin 3, ∀ U : Finset (Finset (Fin 3)), IsUpset G0 U →
      U.card ≤ 2 * elementFreq U a := by
  sorry

theorem upset_frankl_all_w4_bases
    {G0 : Finset (Finset (Fin 4))} (hUC : IsUnionClosed G0) (h0 : ∅ ∈ G0)
    (hcard : 2 ≤ G0.card) :
    ∃ a : Fin 4, ∀ U : Finset (Finset (Fin 4)), IsUpset G0 U →
      U.card ≤ 2 * elementFreq U a := by
  sorry

theorem two_regime_seesaw_bound {k : ℕ} {W : Type*} [DecidableEq W]
    {B : Finset (Finset (Fin k))} {F : Finset (Finset (Fin k ⊕ W))}
    (hExt : IsFCExtension B F)
    {w : Fin k → ℚ} {c0 cPlus : ℚ}
    (hc0 : ∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A)
    (hcPlus : ∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A) :
    c0 * (M0 F : ℚ) + cPlus * (MPlus F : ℚ) ≤
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) := by
  sorry

theorem two_regime_seesaw_M0_lower {k : ℕ} {W : Type*} [DecidableEq W]
    {B : Finset (Finset (Fin k))} {F : Finset (Finset (Fin k ⊕ W))}
    (hExt : IsFCExtension B F)
    {w : Fin k → ℚ} (hw : IsWeightSimplex w) {c0 cPlus : ℚ}
    (hc0 : ∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A)
    (hcPlus : ∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A)
    (hsub_half : ∀ i : Fin k, 2 * elementFreq F (Sum.inl i) < F.card) :
    (cPlus - 1 / 2) * (F.card : ℚ) < (cPlus - c0) * (M0 F : ℚ) := by
  sorry

theorem ucm3_complete_spectrum (A : Finset (Finset (Fin 3))) (hA : IsUCM (baseMin 3) A) :
    4 * A.card ≤ 3 * ∑ S ∈ A, S.card ∧
    (∅ ∉ A → 12 * A.card ≤ 7 * ∑ S ∈ A, S.card) ∧
    -1 ≤ twoS3 A ∧
    (twoS3 A < 0 → twoS3 A = -1 ∧ (A.card = 3 ∨ A.card = 5)) := by
  sorry

theorem k3_seesaw_constant_fraction {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin 3 ⊕ W))} (hExt : IsFCExtension (baseMin 3) F)
    (hsub_half : ∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card) :
    9 * F.card < 16 * M0 F ∧ 9 * F.card < 128 * (pureTrace F).card := by
  sorry

theorem pairwise_excess_k3_forces_empty_and_singleton
    {A : Finset (Finset (Fin 3))} (huniv : (Finset.univ : Finset (Fin 3)) ∈ A)
    {j1 j2 j3 : Fin 3} (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (hlt : twoE3 A j1 + twoE3 A j2 < 0) :
    (∅ : Finset (Fin 3)) ∈ A ∧ ({j3} : Finset (Fin 3)) ∈ A := by
  sorry

theorem all_universe_minimality_19 {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin 3 ⊕ W))} (hExt : IsFCExtension (baseMin 3) F)
    (hsub_half : ∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card) :
    fiber F ∅ = baseMin 3 ∧
    let Zmax := (pureTrace F).biUnion id
    Zmax ∈ pureTrace F ∧ Zmax ≠ ∅ ∧ fiber F Zmax = Finset.univ ∧
    3 ≤ ((traceFamily F).filter (fun Y => twoS3 (fiber F Y) < 0)).card ∧
    19 ≤ F.card := by
  sorry

theorem witnessF19_certified :
    IsFCExtension (baseMin 3) witnessF19 ∧
    witnessF19.card = 19 ∧
    (∀ i : Fin 3, elementFreq witnessF19 (Sum.inl i) = 9) ∧
    (∀ j : Fin 3, elementFreq witnessF19 (Sum.inr j) = 14) := by
  sorry

theorem witnessF21_certified :
    IsFCExtension (baseMin 3) witnessF21 ∧
    witnessF21.card = 21 ∧
    (∀ i : Fin 3, elementFreq witnessF21 (Sum.inl i) = 10) := by
  sorry

theorem witnessF29_certified :
    IsFCExtension (baseMin 3) witnessF29 ∧
    witnessF29.card = 29 ∧
    (∀ i : Fin 3, elementFreq witnessF29 (Sum.inl i) = 14) ∧
    (fiber witnessF29 Finset.univ).card = 1 ∧
    (fiber witnessF29 ((pureTrace witnessF29).biUnion id)).card = 8 := by
  sorry

end FranklUnionClosed
