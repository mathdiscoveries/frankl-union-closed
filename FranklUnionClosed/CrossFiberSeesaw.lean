/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FranklUnionClosed.Basic
public import FranklUnionClosed.MinimaxAndCodim2

import Mathlib.Tactic

/-!
# Theorem 3: Size-Independent Pure-Trace $Z_{\max}$ Cross-Fiber Seesaw Barrier & All-Universe Minimality $|\mathcal{F}| \ge 19$

Pure-kernel Lean 4 formalization of Theorem 3 (`m1-report.md` §3):

1. **Theorem 3(a) — Pure-Trace Identification & Upset Layer-Cake Monotonicity:**
   For any finite union-closed extension $\mathcal{F} \subseteq 2^{[k] \sqcup W}$ of a base
   $\mathcal{B} \subseteq 2^{[k]}$ over **any** type $W$, the pure-trace sub-semilattice
   $\mathcal{G}_0 = \{Y \in \mathcal{G} : \emptyset \in \mathcal{A}_Y\} \equiv \mathcal{F} \cap 2^W$
   is union-closed (`pureTrace_isUnionClosed`), every cross-fiber shift satisfies
   $\mathcal{A}_Y \subseteq \mathcal{A}_{Y \cup Z}$ and $m(Y) \le m(Y \cup Z)$ for all
   $Y \in \mathcal{G}, Z \in \mathcal{G}_0$ (`fiber_subset_union_pureTrace`), and the exact
   layer-cake upset decomposition (`pureTrace_upset_layer_cake`) forces outside frequency
   $\ge \frac{1}{2} M_0$ **independently of $|\mathcal{G}_0|$ and $|\mathcal{F}|$** whenever
   $\mathcal{G}_0$ admits an upset-Frankl weight — proved unconditionally for every Boolean cube
   $2^{W_0}$ of arbitrary dimension (`upset_frankl_boolean_cube`), every singleton-bearing
   union-closed base (`upset_frankl_of_singleton_mem`), and every non-trivial union-closed
   base with $|U(\mathcal{G}_0)| \le 4$ (`upset_frankl_card_universe_le_four`, specializing
   to all `60` bases on $|W| = 3$ via `upset_frankl_all_w3_bases` and all `2,479` bases on
   $|W| = 4$ via `upset_frankl_all_w4_bases`, alongside the bitmask check
   `upset_frankl_all_w3_bases_bitmask`).
2. **Theorem 3(b) — Size-Independent All-$|\mathcal{G}|$ Two-Regime Seesaw Bound:**
   For any $w \in \Delta_{k-1}$ with $c_0$ on $\operatorname{UCM}(\mathcal{B})$ and $c_+$ on
   $\operatorname{UCM}_+(\mathcal{B})$, every union-closed extension satisfies
   $c_0 M_0 + c_+ M_+ \le \sum_i w_i d_{\mathcal{F}}(i)$ (`two_regime_seesaw_bound`).
   At $k = 3$ ($\mathcal{B}_0(3) = \{\emptyset, [3]\}$, $c_0 = 4/9$, $c_+ = 4/7$), forcing
   $\max_{i \in [3]} d_{\mathcal{F}}(i) < \frac{1}{2} |\mathcal{F}|$ forces
   $9 |\mathcal{F}| < 16 M_0$ (`M_0 / |F| > 9/16`) and $9 |\mathcal{F}| < 128 |\mathcal{G}_0|$
   (`|F ∩ 2^W| > (9/128) |F|`) unconditionally for **all** $|\mathcal{F}|$ and **all** $W$
   (`k3_seesaw_constant_fraction`).
3. **Theorem 3(c) — Unconditional All-Universe Minimality $|\mathcal{F}| \ge 19$ & Sharp Witnesses:**
   Over **every** finite universe $[3] \sqcup W$ of arbitrary size, every union-closed family
   $\mathcal{F} \supseteq \{\emptyset, [3]\}$ with $\max_{i \in [3]} d_{\mathcal{F}}(i) < \frac{1}{2}|\mathcal{F}|$
   has base fiber $\mathcal{A}_\emptyset = \{\emptyset, [3]\}$ (`size 2`), pure-trace maximum
   $Z_{\max} = \bigcup \mathcal{G}_0 \in \mathcal{G}_0 \setminus \{\emptyset\}$ with
   $\mathcal{A}_{Z_{\max}} = 2^{[3]}$ (`size 8`), and at least `3` negative-surplus fibers of
   size $\in \{3, 5\}$, forcing $|\mathcal{F}| \ge 2 + 8 + 3 \cdot 3 = 19$
   (`all_universe_minimality_19`). Accompanied by pure-kernel certifications of the sharp
   19-set extension `witnessF19` (`9/19 < 1/2` inside, `14/19 > 1/2` outside) and the boundary
   witnesses `witnessF21` (shared 5-set deficit fiber) and `witnessF29` (`|A_{Y_max}| = 1` vs
   `|A_{Z_max}| = 8`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace FranklUnionClosed

open scoped BigOperators

/-! ## 1. Theorem 3(a): Pure-Trace Identification & Upset Layer-Cake Monotonicity -/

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

theorem mem_pureTrace_iff {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} {Y : Finset W} :
    Y ∈ pureTrace F ↔ (∅ : Finset (Fin k)).disjSum Y ∈ F := by
  unfold pureTrace
  simp only [Finset.mem_filter, mem_fiber_iff]
  constructor
  · exact fun h => h.2
  · intro hY
    exact ⟨Finset.mem_image.mpr ⟨(∅ : Finset (Fin k)).disjSum Y, hY, rightPart_disjSum _ _⟩, hY⟩

theorem empty_mem_pureTrace {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (h0 : (∅ : Finset (Fin k ⊕ W)) ∈ F) :
    (∅ : Finset W) ∈ pureTrace F := by
  rw [mem_pureTrace_iff]
  simpa [disjSum_empty_eq_embedLeft, embedLeft_empty] using h0

theorem pureTrace_isUnionClosed {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F) :
    IsUnionClosed (pureTrace F) := by
  intro Y₁ hY₁ Y₂ hY₂
  rw [mem_pureTrace_iff] at hY₁ hY₂ ⊢
  have hu := hUC _ hY₁ _ hY₂
  rw [disjSum_union_disjSum, Finset.empty_union] at hu
  exact hu

theorem card_eq_M0_add_MPlus {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) :
    F.card = M0 F + MPlus F := by
  rw [card_eq_sum_fiber_card F]
  unfold M0 MPlus pureTrace emptyFreeTrace
  exact (Finset.sum_filter_add_sum_filter_not (traceFamily F)
    (fun Y => (∅ : Finset (Fin k)) ∈ fiber F Y) (fun Y => (fiber F Y).card)).symm

theorem fiber_isUCMPlus_of_mem_emptyFreeTrace {k : ℕ} {W : Type*} [DecidableEq W]
    {B : Finset (Finset (Fin k))} {F : Finset (Finset (Fin k ⊕ W))}
    (hExt : IsFCExtension B F) {Y : Finset W} (hY : Y ∈ emptyFreeTrace F) :
    IsUCMPlus B (fiber F Y) :=
  ⟨fiber_isUCM_of_isFCExtension hExt (Finset.mem_filter.mp hY).1, (Finset.mem_filter.mp hY).2⟩

/-- **Theorem 3(a)(1) — Cross-Fiber Shift Inclusion & Monotonicity:**
For every `Y ∈ traceFamily F` and every pure-trace `Z ∈ pureTrace F`,
`Y ∪ Z ∈ traceFamily F`, `fiber F Y ⊆ fiber F (Y ∪ Z)`, and `m(Y) ≤ m(Y ∪ Z)`. -/
theorem fiber_subset_union_pureTrace {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F)
    {Y Z : Finset W} (hY : Y ∈ traceFamily F) (hZ : Z ∈ pureTrace F) :
    Y ∪ Z ∈ traceFamily F ∧ fiber F Y ⊆ fiber F (Y ∪ Z) ∧
      (fiber F Y).card ≤ (fiber F (Y ∪ Z)).card := by
  have hZmem : (∅ : Finset (Fin k)).disjSum Z ∈ F := mem_pureTrace_iff.mp hZ
  have hsub : fiber F Y ⊆ fiber F (Y ∪ Z) := by
    intro S hS
    rw [mem_fiber_iff] at hS ⊢
    have hu := hUC _ hS _ hZmem
    rw [disjSum_union_disjSum, Finset.union_empty] at hu
    exact hu
  obtain ⟨X0, hX0F, rfl⟩ := Finset.mem_image.mp hY
  have hYZ : rightPart X0 ∪ Z ∈ traceFamily F := by
    have h0 : leftPart X0 ∈ fiber F (rightPart X0) :=
      mem_fiber_iff.mpr (by rwa [disjSum_leftPart_rightPart])
    exact Finset.mem_image.mpr
      ⟨(leftPart X0).disjSum (rightPart X0 ∪ Z), mem_fiber_iff.mp (hsub h0), rightPart_disjSum _ _⟩
  exact ⟨hYZ, hsub, Finset.card_le_card hsub⟩

theorem fiberCard_mono_on_pureTrace {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F)
    {Y₁ Y₂ : Finset W} (hY₁ : Y₁ ∈ pureTrace F) (hY₂ : Y₂ ∈ pureTrace F) (hsub : Y₁ ⊆ Y₂) :
    (fiber F Y₁).card ≤ (fiber F Y₂).card := by
  have h := (fiber_subset_union_pureTrace hUC (Finset.mem_filter.mp hY₁).1 hY₂).2.2
  rwa [Finset.union_eq_right.mpr hsub] at h

/-- An upset (upward-closed subfamily) `U ⊆ G` under subset inclusion `⊆`. -/
def IsUpset {W : Type*} [DecidableEq W] (G U : Finset (Finset W)) : Prop :=
  U ⊆ G ∧ ∀ Y ∈ U, ∀ Z ∈ G, Y ⊆ Z → Z ∈ U

/-- The `t`-th superlevel set `U_{≥ t} = {Y ∈ G_0 : t ≤ |A_Y|}` of `m|_{G_0}`. -/
def superlevel {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (t : ℕ) : Finset (Finset W) :=
  (pureTrace F).filter (fun Y => t ≤ (fiber F Y).card)

theorem superlevel_isUpset_and_isUnionClosed {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F) (t : ℕ) :
    IsUpset (pureTrace F) (superlevel F t) ∧ IsUnionClosed (superlevel F t) := by
  have hup : IsUpset (pureTrace F) (superlevel F t) := by
    refine ⟨Finset.filter_subset _ _, fun Y hY Z hZG hYZ => ?_⟩
    have ⟨hYG, hYt⟩ := Finset.mem_filter.mp hY
    exact Finset.mem_filter.mpr ⟨hZG, le_trans hYt (fiberCard_mono_on_pureTrace hUC hYG hZG hYZ)⟩
  have huc : IsUnionClosed (superlevel F t) := by
    intro Y₁ hY₁ Y₂ hY₂
    have hY₁G := (Finset.mem_filter.mp hY₁).1
    have hY₂G := (Finset.mem_filter.mp hY₂).1
    exact hup.2 Y₁ hY₁ (Y₁ ∪ Y₂) (pureTrace_isUnionClosed hUC Y₁ hY₁G Y₂ hY₂G)
      Finset.subset_union_left
  exact ⟨hup, huc⟩

/-- **Theorem 3(a)(2) — Size-Independent Upset Layer-Cake Bound:**
Whenever `pureTrace F` admits a non-negative upset-Frankl weight `v` on `S_W`, the pure-trace
outside weighted frequency is at least `(1/2) * M_0(F)` — independently of `|G_0|` and `|F|`. -/
theorem pureTrace_upset_layer_cake {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} (hUC : IsUnionClosed F)
    (S_W : Finset W) (v : W → ℚ) (hv_nonneg : ∀ w ∈ S_W, 0 ≤ v w)
    (hupset : ∀ U : Finset (Finset W), U.Nonempty → IsUpset (pureTrace F) U →
      (1 / 2 : ℚ) * (U.card : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq U w : ℚ)) :
    (1 / 2 : ℚ) * (M0 F : ℚ) ≤
      ∑ w ∈ S_W, v w * (∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ)) ∧
    (1 / 2 : ℚ) * (M0 F : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq F (Sum.inr w) : ℚ) := by
  let N : ℕ := 2 ^ k
  have hleN : ∀ Y : Finset W, (fiber F Y).card ≤ N := fun Y => by
    simpa [N, Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ (fiber F Y)
  have hlayer_Y : ∀ Y ∈ pureTrace F,
      ((fiber F Y).card : ℚ) = ∑ t ∈ Finset.Icc 1 N, if Y ∈ superlevel F t then (1 : ℚ) else 0 := by
    intro Y hY
    have hfilt : (Finset.Icc 1 N).filter (fun t => Y ∈ superlevel F t) =
        Finset.Icc 1 (fiber F Y).card := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Icc, superlevel, hY, true_and]
      have := hleN Y; omega
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
    simp
  have hM0_sum : (M0 F : ℚ) = ∑ t ∈ Finset.Icc 1 N, ((superlevel F t).card : ℚ) := by
    unfold M0
    rw [Nat.cast_sum]
    calc
      ∑ Y ∈ pureTrace F, ((fiber F Y).card : ℚ)
        = ∑ Y ∈ pureTrace F, ∑ t ∈ Finset.Icc 1 N, if Y ∈ superlevel F t then (1 : ℚ) else 0 :=
            Finset.sum_congr rfl hlayer_Y
      _ = ∑ t ∈ Finset.Icc 1 N, ∑ Y ∈ pureTrace F, if Y ∈ superlevel F t then (1 : ℚ) else 0 :=
            Finset.sum_comm
      _ = ∑ t ∈ Finset.Icc 1 N, ((superlevel F t).card : ℚ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2; ext Y; simp [superlevel]
  have hdeg_sum : ∀ w : W,
      (∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ)) =
      ∑ t ∈ Finset.Icc 1 N, (elementFreq (superlevel F t) w : ℚ) := by
    intro w
    calc
      ∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ)
        = ∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y),
            ∑ t ∈ Finset.Icc 1 N, if Y ∈ superlevel F t then (1 : ℚ) else 0 :=
            Finset.sum_congr rfl fun Y hY => hlayer_Y Y (Finset.mem_filter.mp hY).1
      _ = ∑ t ∈ Finset.Icc 1 N, ∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y),
            if Y ∈ superlevel F t then (1 : ℚ) else 0 := Finset.sum_comm
      _ = ∑ t ∈ Finset.Icc 1 N, (elementFreq (superlevel F t) w : ℚ) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            unfold elementFreq
            congr 2; ext Y; simp [superlevel]; tauto
  have h1 : (1 / 2 : ℚ) * (M0 F : ℚ) ≤
      ∑ w ∈ S_W, v w * (∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ)) := by
    rw [hM0_sum, Finset.mul_sum]
    simp_rw [hdeg_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases hne : (superlevel F t).Nonempty
    · exact hupset (superlevel F t) hne (superlevel_isUpset_and_isUnionClosed hUC t).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [elementFreq]
  have h2 : ∑ w ∈ S_W, v w * (∑ Y ∈ (pureTrace F).filter (fun Y => w ∈ Y), ((fiber F Y).card : ℚ)) ≤
      ∑ w ∈ S_W, v w * (elementFreq F (Sum.inr w) : ℚ) := by
    refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hv_nonneg w hw)
    rw [elementFreq_inr_eq_sum_fiber, Nat.cast_sum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
    exact Finset.filter_subset_filter _ (Finset.filter_subset _ _)
  exact ⟨h1, le_trans h1 h2⟩

/-- **Theorem 3(a), Boolean Cube Case (Arbitrary Dimension `|W_0| ≥ 1`):**
Every upset `U` of the full Boolean cube `W_0.powerset` satisfies `U.card ≤ 2 * elementFreq U y`
for EVERY `y ∈ W_0`. -/
theorem upset_frankl_boolean_cube {W : Type*} [DecidableEq W]
    (W0 : Finset W) {y : W} (hy : y ∈ W0)
    {U : Finset (Finset W)} (hU : IsUpset W0.powerset U) :
    U.card ≤ 2 * elementFreq U y := by
  have hinj : (U.filter (fun Y => y ∉ Y)).card ≤ (U.filter (fun Y => y ∈ Y)).card := by
    refine Finset.card_le_card_of_injOn (fun Y => insert y Y) ?_ ?_
    · intro Y hY
      have ⟨hYU, _⟩ := Finset.mem_filter.mp hY
      have hYW0 : Y ⊆ W0 := Finset.mem_powerset.mp (hU.1 hYU)
      have hinsW0 : insert y Y ∈ W0.powerset :=
        Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hy, hYW0⟩)
      exact Finset.mem_filter.mpr
        ⟨hU.2 Y hYU (insert y Y) hinsW0 (Finset.subset_insert y Y), Finset.mem_insert_self y Y⟩
    · intro Y₁ hY₁ Y₂ hY₂ heq
      have h1 := (Finset.mem_filter.mp hY₁).2
      have h2 := (Finset.mem_filter.mp hY₂).2
      have := congrArg (fun S => S.erase y) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  have hsum := card_filter_add_card_filter_not U (fun Y => y ∈ Y)
  unfold elementFreq
  omega

/-- **Theorem 3(a), Singleton-Bearing Base Case:**
If `G_0` is union-closed and contains a singleton `{a}`, then EVERY upset `U` of `G_0` satisfies
`U.card ≤ 2 * elementFreq U a`. -/
theorem upset_frankl_of_singleton_mem {W : Type*} [DecidableEq W]
    {G0 : Finset (Finset W)} (hUC : IsUnionClosed G0) {a : W} (ha : ({a} : Finset W) ∈ G0)
    {U : Finset (Finset W)} (hU : IsUpset G0 U) :
    U.card ≤ 2 * elementFreq U a := by
  have hinj : (U.filter (fun Y => a ∉ Y)).card ≤ (U.filter (fun Y => a ∈ Y)).card := by
    refine Finset.card_le_card_of_injOn (fun Y => insert a Y) ?_ ?_
    · intro Y hY
      have ⟨hYU, _⟩ := Finset.mem_filter.mp hY
      have hinsG0 : insert a Y ∈ G0 := by
        rw [← Finset.singleton_union]; exact hUC {a} ha Y (hU.1 hYU)
      exact Finset.mem_filter.mpr
        ⟨hU.2 Y hYU (insert a Y) hinsG0 (Finset.subset_insert a Y), Finset.mem_insert_self a Y⟩
    · intro Y₁ hY₁ Y₂ hY₂ heq
      have h1 := (Finset.mem_filter.mp hY₁).2
      have h2 := (Finset.mem_filter.mp hY₂).2
      have := congrArg (fun S => S.erase a) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  have hsum := card_filter_add_card_filter_not U (fun Y => a ∈ Y)
  unfold elementFreq
  omega

/-- **Theorem 3(a), Complete `|U(G_0)| ≤ 4` Structural Theorem:**
For any type `W` and any union-closed family `G0` with `∅ ∈ G0`, `2 ≤ G0.card`, and
`(familyUniverse G0).card ≤ 4`, there exists a single atom `a ∈ familyUniverse G0` that is
upset-Frankl (`U.card ≤ 2 * elementFreq U a`) on every upset `U` of `G0`. Covers all `60`
non-trivial union-closed bases on `|W| = 3` and all `2,479` non-trivial union-closed bases
on `|W| = 4` purely inside the Lean 4 kernel without enumeration. -/
theorem upset_frankl_card_universe_le_four {W : Type*} [DecidableEq W]
    {G0 : Finset (Finset W)} (hUC : IsUnionClosed G0) (h0 : ∅ ∈ G0)
    (hcard : 2 ≤ G0.card) (huniv : (familyUniverse G0).card ≤ 4) :
    ∃ a ∈ familyUniverse G0, ∀ U : Finset (Finset W), IsUpset G0 U →
      U.card ≤ 2 * elementFreq U a := by
  by_cases hsing : ∃ a : W, ({a} : Finset W) ∈ G0
  · obtain ⟨a, ha⟩ := hsing
    exact ⟨a, mem_familyUniverse_iff.mpr ⟨{a}, ha, Finset.mem_singleton_self a⟩,
      fun _ hU => upset_frankl_of_singleton_mem hUC ha hU⟩
  · push Not at hsing
    have hno1 : ∀ S ∈ G0, S.card ≠ 1 := by
      intro S hS hSc1
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSc1
      exact hsing a hS
    let W0 : Finset W := familyUniverse G0
    have hW0_le4 : W0.card ≤ 4 := huniv
    have hW0_mem : W0 ∈ G0 := biUnion_mem_of_isUnionClosed hUC ⟨∅, h0⟩
    have hW0_ne : W0.Nonempty := by
      have hlt : 1 < G0.card := by omega
      obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hlt
      by_cases hA0 : A = ∅
      · have hB0 : B ≠ ∅ := fun h => hAB (hA0.trans h.symm)
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hB0
        exact ⟨x, mem_familyUniverse_iff.mpr ⟨B, hB, hx⟩⟩
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA0
        exact ⟨x, mem_familyUniverse_iff.mpr ⟨A, hA, hx⟩⟩
    obtain ⟨a, haW0, hmax⟩ := Finset.exists_max_image W0 (fun x => elementFreq G0 x) hW0_ne
    refine ⟨a, haW0, fun U hU => ?_⟩
    have hfreq_pos : 1 ≤ elementFreq G0 a := by
      obtain ⟨x, hxW0⟩ := hW0_ne
      obtain ⟨S, hSG, hxS⟩ := mem_familyUniverse_iff.mp hxW0
      have hxpos : 0 < elementFreq G0 x :=
        Finset.card_pos.mpr ⟨S, Finset.mem_filter.mpr ⟨hSG, hxS⟩⟩
      have hle := hmax x hxW0
      omega
    by_cases h0U : (∅ : Finset W) ∈ U
    · have hUG0 : U = G0 :=
        Finset.Subset.antisymm hU.1 (fun Z hZ => hU.2 ∅ h0U Z hZ (Finset.empty_subset Z))
      rw [hUG0]
      by_cases hcard2 : G0.card = 2
      · omega
      · have hG0'_card : 2 ≤ (G0.erase ∅).card := by
          have := Finset.card_erase_add_one h0
          omega
        obtain ⟨S1, hS1e, S2, hS2e, hS12⟩ :=
          Finset.one_lt_card.mp (by omega : 1 < (G0.erase ∅).card)
        have hS1G : S1 ∈ G0 := (Finset.mem_erase.mp hS1e).2
        have hS2G : S2 ∈ G0 := (Finset.mem_erase.mp hS2e).2
        have hS1_ge2 : 2 ≤ S1.card := by
          have hne0 : S1.card ≠ 0 := fun h =>
            (Finset.mem_erase.mp hS1e).1 (Finset.card_eq_zero.mp h)
          have hne1 : S1.card ≠ 1 := hno1 S1 hS1G
          omega
        have hS2_ge2 : 2 ≤ S2.card := by
          have hne0 : S2.card ≠ 0 := fun h =>
            (Finset.mem_erase.mp hS2e).1 (Finset.card_eq_zero.mp h)
          have hne1 : S2.card ≠ 1 := hno1 S2 hS2G
          omega
        have hU12_ge3 : 3 ≤ (S1 ∪ S2).card := by
          by_contra hlt3
          have h1eq : S1 = S1 ∪ S2 :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
          have h2eq : S2 = S1 ∪ S2 :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
          exact hS12 (h1eq.trans h2eq.symm)
        have hU12_sub : S1 ∪ S2 ⊆ W0 := by
          intro x hx
          rcases Finset.mem_union.mp hx with hx1 | hx2
          · exact mem_familyUniverse_iff.mpr ⟨S1, hS1G, hx1⟩
          · exact mem_familyUniverse_iff.mpr ⟨S2, hS2G, hx2⟩
        have hW0_ge3 : 3 ≤ W0.card := le_trans hU12_ge3 (Finset.card_le_card hU12_sub)
        have hsum_deg : ∑ x ∈ W0, elementFreq G0 x = ∑ S ∈ G0, S.card := by
          unfold elementFreq
          simp_rw [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun S hS => ?_
          rw [← Finset.card_filter]
          congr 1
          ext x
          simp only [Finset.mem_filter]
          exact ⟨fun h => h.2, fun hx => ⟨mem_familyUniverse_iff.mpr ⟨S, hS, hx⟩, hx⟩⟩
        have hsum_le : ∑ x ∈ W0, elementFreq G0 x ≤ 4 * elementFreq G0 a := by
          calc
            ∑ x ∈ W0, elementFreq G0 x
              ≤ ∑ _x ∈ W0, elementFreq G0 a := Finset.sum_le_sum fun x hx => hmax x hx
            _ = W0.card * elementFreq G0 a := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 4 * elementFreq G0 a := Nat.mul_le_mul_right _ hW0_le4
        rw [hsum_deg] at hsum_le
        have hW0_ne0 : W0 ≠ ∅ := fun h => by rw [h, Finset.card_empty] at hW0_ge3; omega
        have hW0_in_er : W0 ∈ G0.erase ∅ := Finset.mem_erase.mpr ⟨hW0_ne0, hW0_mem⟩
        let R := (G0.erase ∅).erase W0
        have hR_card : R.card + 2 = G0.card := by
          have h1 : R.card + 1 = (G0.erase ∅).card := Finset.card_erase_add_one hW0_in_er
          have h2 : (G0.erase ∅).card + 1 = G0.card := Finset.card_erase_add_one h0
          omega
        have hsum_split : ∑ S ∈ G0, S.card = W0.card + ∑ S ∈ R, S.card := by
          rw [← Finset.add_sum_erase G0 Finset.card h0, Finset.card_empty, zero_add,
            ← Finset.add_sum_erase (G0.erase ∅) Finset.card hW0_in_er]
        have hR_ge : 2 * R.card ≤ ∑ S ∈ R, S.card := by
          calc
            2 * R.card = ∑ _S ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ S ∈ R, S.card := Finset.sum_le_sum fun S hS => by
                have hS1 := (Finset.mem_erase.mp hS).2
                have hS0 : S ≠ ∅ := (Finset.mem_erase.mp hS1).1
                have hSG : S ∈ G0 := (Finset.mem_erase.mp hS1).2
                have hne0 : S.card ≠ 0 := fun h => hS0 (Finset.card_eq_zero.mp h)
                have hne1 : S.card ≠ 1 := hno1 S hSG
                omega
        omega
    · let UL := U.filter (fun Y => a ∉ Y)
      let UR := U.filter (fun Y => a ∈ Y)
      have hUsum : UR.card + UL.card = U.card :=
        card_filter_add_card_filter_not U (fun Y => a ∈ Y)
      have hUL_le_UR : UL.card ≤ UR.card := by
        by_cases hUL0 : UL.card = 0
        · omega
        · by_cases hUL1 : UL.card = 1
          · obtain ⟨Y, hY⟩ := Finset.card_pos.mp (by omega : 0 < UL.card)
            have ⟨hYU, _⟩ := Finset.mem_filter.mp hY
            have hfreq_pos' : 0 < (G0.filter (fun S => a ∈ S)).card := by
              unfold elementFreq at hfreq_pos; omega
            obtain ⟨X, hX⟩ := Finset.card_pos.mp hfreq_pos'
            have ⟨hXG, haX⟩ := Finset.mem_filter.mp hX
            have hYX_G : Y ∪ X ∈ G0 := hUC Y (hU.1 hYU) X hXG
            have hYX_UR : Y ∪ X ∈ UR :=
              Finset.mem_filter.mpr
                ⟨hU.2 Y hYU (Y ∪ X) hYX_G Finset.subset_union_left,
                  Finset.mem_union_right Y haX⟩
            have hUR_pos : 0 < UR.card := Finset.card_pos.mpr ⟨Y ∪ X, hYX_UR⟩
            omega
          · have hUL_sub_Wa : ∀ Y ∈ UL, Y ⊆ W0.erase a ∧ 2 ≤ Y.card := by
              intro Y hY
              have ⟨hYU, haY⟩ := Finset.mem_filter.mp hY
              have hYG : Y ∈ G0 := hU.1 hYU
              have hYne0 : Y ≠ ∅ := fun h => h0U (h ▸ hYU)
              have hYc0 : Y.card ≠ 0 := fun h => hYne0 (Finset.card_eq_zero.mp h)
              have hYc1 : Y.card ≠ 1 := hno1 Y hYG
              refine ⟨fun x hx => Finset.mem_erase.mpr
                ⟨fun hxa => haY (hxa ▸ hx), mem_familyUniverse_iff.mpr ⟨Y, hYG, hx⟩⟩, by omega⟩
            have hWa_le3 : (W0.erase a).card ≤ 3 := by
              have := Finset.card_erase_add_one haW0
              omega
            obtain ⟨Y1, hY1, Y2, hY2, hY12⟩ := Finset.one_lt_card.mp (by omega : 1 < UL.card)
            have ⟨hY1_sub, hY1_ge2⟩ := hUL_sub_Wa Y1 hY1
            have ⟨hY2_sub, hY2_ge2⟩ := hUL_sub_Wa Y2 hY2
            have hY12_ge3 : 3 ≤ (Y1 ∪ Y2).card := by
              by_contra hlt3
              have h1eq : Y1 = Y1 ∪ Y2 :=
                Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
              have h2eq : Y2 = Y1 ∪ Y2 :=
                Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
              exact hY12 (h1eq.trans h2eq.symm)
            have hY12_sub : Y1 ∪ Y2 ⊆ W0.erase a := Finset.union_subset hY1_sub hY2_sub
            have hWa_card3 : (W0.erase a).card = 3 := by
              have := Finset.card_le_card hY12_sub
              omega
            have hY12_eq : Y1 ∪ Y2 = W0.erase a :=
              Finset.eq_of_subset_of_card_le hY12_sub (by omega)
            have hWa_G0 : W0.erase a ∈ G0 := by
              rw [← hY12_eq]
              exact hUC Y1 (hU.1 (Finset.mem_filter.mp hY1).1)
                Y2 (hU.1 (Finset.mem_filter.mp hY2).1)
            have hins_G0 : ∀ Y ∈ UL, insert a Y ∈ G0 := by
              intro Y hY
              have ⟨hYU, _⟩ := Finset.mem_filter.mp hY
              have hYG : Y ∈ G0 := hU.1 hYU
              have ⟨hY_sub, hY_ge2⟩ := hUL_sub_Wa Y hY
              by_cases hYWa : Y = W0.erase a
              · rw [hYWa, Finset.insert_erase haW0]
                exact hW0_mem
              · have hY_lt3 : Y.card < 3 := by
                  by_contra hge3
                  exact hYWa (Finset.eq_of_subset_of_card_le hY_sub (by omega))
                have hsdiff1 : ((W0.erase a) \ Y).card = 1 := by
                  rw [Finset.card_sdiff_of_subset hY_sub, hWa_card3]
                  omega
                obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hsdiff1
                have hd_mem_sdiff : d ∈ (W0.erase a) \ Y := by
                  rw [hd_eq]; exact Finset.mem_singleton_self d
                have hd_Wa : d ∈ W0.erase a := (Finset.mem_sdiff.mp hd_mem_sdiff).1
                have hd_W0 : d ∈ W0 := (Finset.mem_erase.mp hd_Wa).2
                by_contra hnot_in
                have hsub_ad : G0.filter (fun X => a ∈ X) ⊆ G0.filter (fun X => d ∈ X) := by
                  intro X hX
                  have ⟨hXG, haX⟩ := Finset.mem_filter.mp hX
                  refine Finset.mem_filter.mpr ⟨hXG, ?_⟩
                  by_contra hdX
                  have heq_ins : Y ∪ X = insert a Y := by
                    ext z
                    simp only [Finset.mem_union, Finset.mem_insert]
                    constructor
                    · rintro (hzY | hzX)
                      · exact Or.inr hzY
                      · by_cases hza : z = a
                        · exact Or.inl hza
                        · right
                          by_contra hzY
                          have hz_sd : z ∈ (W0.erase a) \ Y :=
                            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                              ⟨hza, mem_familyUniverse_iff.mpr ⟨X, hXG, hzX⟩⟩, hzY⟩
                          rw [hd_eq, Finset.mem_singleton] at hz_sd
                          subst hz_sd
                          exact hdX hzX
                    · rintro (rfl | hzY)
                      · exact Or.inr haX
                      · exact Or.inl hzY
                  rw [← heq_ins] at hnot_in
                  exact hnot_in (hUC Y hYG X hXG)
                have hWa_in_d : W0.erase a ∈ G0.filter (fun X => d ∈ X) :=
                  Finset.mem_filter.mpr ⟨hWa_G0, hd_Wa⟩
                have hWa_not_a : W0.erase a ∉ G0.filter (fun X => a ∈ X) := by
                  intro h
                  exact Finset.notMem_erase a W0 (Finset.mem_filter.mp h).2
                have hle_ins := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hWa_in_d, hsub_ad⟩)
                rw [Finset.card_insert_of_notMem hWa_not_a] at hle_ins
                have hlt_ad : elementFreq G0 a < elementFreq G0 d := hle_ins
                have hle_max := hmax d hd_W0
                omega
            refine Finset.card_le_card_of_injOn (fun Y => insert a Y) ?_ ?_
            · intro Y hY
              have ⟨hYU, _⟩ := Finset.mem_filter.mp hY
              exact Finset.mem_filter.mpr
                ⟨hU.2 Y hYU (insert a Y) (hins_G0 Y hY) (Finset.subset_insert a Y),
                  Finset.mem_insert_self a Y⟩
            · intro Y1 hY1 Y2 hY2 heq
              have h1 := (Finset.mem_filter.mp hY1).2
              have h2 := (Finset.mem_filter.mp hY2).2
              have := congrArg (fun S => S.erase a) heq
              simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      have hfreq_eq : elementFreq U a = UR.card := rfl
      omega

/-- **Theorem 3(a), Complete `|W| = 3` Base Case (`Finset` Level):**
Every non-trivial union-closed base `G0 ⊆ 2^{Fin 3}` containing `∅` (`60` bases total) admits
a single atom `a : Fin 3` that is upset-Frankl on every upset `U` of `G0`. -/
theorem upset_frankl_all_w3_bases
    {G0 : Finset (Finset (Fin 3))} (hUC : IsUnionClosed G0) (h0 : ∅ ∈ G0)
    (hcard : 2 ≤ G0.card) :
    ∃ a : Fin 3, ∀ U : Finset (Finset (Fin 3)), IsUpset G0 U →
      U.card ≤ 2 * elementFreq U a := by
  have huniv : (familyUniverse G0).card ≤ 4 := by
    have hle : (familyUniverse G0).card ≤ 3 := by
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (familyUniverse G0)
    omega
  obtain ⟨a, _, ha⟩ := upset_frankl_card_universe_le_four hUC h0 hcard huniv
  exact ⟨a, ha⟩

/-- **Theorem 3(a), Complete `|W| = 4` Base Case (`Finset` Level):**
Every non-trivial union-closed base `G0 ⊆ 2^{Fin 4}` containing `∅` (`2,479` bases across `183`
`S_4`-orbits) admits a single atom `a : Fin 4` that is upset-Frankl on every upset `U` of `G0`. -/
theorem upset_frankl_all_w4_bases
    {G0 : Finset (Finset (Fin 4))} (hUC : IsUnionClosed G0) (h0 : ∅ ∈ G0)
    (hcard : 2 ≤ G0.card) :
    ∃ a : Fin 4, ∀ U : Finset (Finset (Fin 4)), IsUpset G0 U →
      U.card ≤ 2 * elementFreq U a := by
  have huniv : (familyUniverse G0).card ≤ 4 := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (familyUniverse G0)
  obtain ⟨a, _, ha⟩ := upset_frankl_card_universe_le_four hUC h0 hcard huniv
  exact ⟨a, ha⟩

/-- `16 × 16` chunked universal quantifier over `[0, 256)` keeping pure-kernel recursion depth `≤ 32`. -/
def allRange256 (p : ℕ → Bool) : Bool :=
  (List.range 16).all (fun hi => (List.range 16).all (fun lo => p (16 * hi + lo)))

/-- `16 × 16` chunked counter over `[0, 256)` keeping pure-kernel recursion depth `≤ 32`. -/
def countPRange256 (p : ℕ → Bool) : ℕ :=
  ((List.range 16).map (fun hi => (List.range 16).countP (fun lo => p (16 * hi + lo)))).sum

theorem allRange256_eq_true_iff (p : ℕ → Bool) :
    allRange256 p = true ↔ ∀ m < 256, p m = true := by
  unfold allRange256
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h m hm
    have hq : m / 16 < 16 := by omega
    have hr : m % 16 < 16 := by omega
    have heq : 16 * (m / 16) + m % 16 = m := by omega
    simpa [heq] using h (m / 16) hq (m % 16) hr
  · intro h hi hhi lo hlo
    exact h (16 * hi + lo) (by omega)

/-- Pure-kernel bitmask audit of all `60` non-trivial union-closed bases on `|W| = 3` (`Fin 3`)
containing `∅`: every one admits a single atom `a : Fin 3` that is upset-Frankl on every
non-empty upset of `G_0` (`m1-report.md` §3(a)). -/
def w3IsUCBase (gMask : ℕ) : Bool :=
  Nat.testBit gMask 0 &&
  decide (2 ≤ natPopcount 8 gMask) &&
  (List.range 8).all (fun x =>
    !Nat.testBit gMask x || (List.range 8).all (fun y =>
      !Nat.testBit gMask y || Nat.testBit gMask (x ||| y)))

def w3IsUpset (gMask uMask : ℕ) : Bool :=
  (uMask != 0) &&
  ((uMask &&& gMask) == uMask) &&
  (List.range 8).all (fun x =>
    !Nat.testBit uMask x ||
      (List.range 8).all (fun y =>
        !(Nat.testBit gMask y && ((x &&& y) == x)) || Nat.testBit uMask y))

def w3AtomWorksOnUpset (uMask atom : ℕ) : Bool :=
  let tot := natPopcount 8 uMask
  let deg := (List.range 8).countP (fun x => Nat.testBit uMask x && Nat.testBit x atom)
  decide (tot ≤ 2 * deg)

def w3BaseHasSingleAtomUpsetFrankl (gMask : ℕ) : Bool :=
  (List.range 3).any (fun atom =>
    allRange256 (fun uMask =>
      !w3IsUpset gMask uMask || w3AtomWorksOnUpset uMask atom))

theorem upset_frankl_all_w3_bases_bitmask :
    countPRange256 w3IsUCBase = 60 ∧
    ∀ gMask < 256, w3IsUCBase gMask = true → w3BaseHasSingleAtomUpsetFrankl gMask = true := by
  refine ⟨by decide, fun gMask hlt hg => ?_⟩
  have hall : allRange256 (fun g => !w3IsUCBase g || w3BaseHasSingleAtomUpsetFrankl g) = true := by
    decide
  have h := (allRange256_eq_true_iff _).mp hall gMask hlt
  simpa [hg] using h

/-! ## 2. Theorem 3(b): Size-Independent All-$|\mathcal{G}|$ Two-Regime Seesaw Bound -/

/-- **Theorem 3(b) — General Size-Independent Two-Regime Seesaw Inequality:**
For any `w ∈ Δ_{k-1}` achieving floor `c_0` on `UCM(B)` and `c_+` on `UCM_+(B)`, EVERY finite
union-closed extension `F` of `B` over ANY universe `W` satisfies
`c_0 * M_0(F) + c_+ * M_+(F) ≤ ∑_i w_i * d_F(i)`. -/
theorem two_regime_seesaw_bound {k : ℕ} {W : Type*} [DecidableEq W]
    {B : Finset (Finset (Fin k))} {F : Finset (Finset (Fin k ⊕ W))}
    (hExt : IsFCExtension B F)
    {w : Fin k → ℚ} {c0 cPlus : ℚ}
    (hc0 : ∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A)
    (hcPlus : ∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A) :
    c0 * (M0 F : ℚ) + cPlus * (MPlus F : ℚ) ≤
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) := by
  have hsum_w : ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) =
      ∑ Y ∈ traceFamily F, weightedFreqSum w (fiber F Y) := by
    calc
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ)
        = ∑ i : Fin k, w i * (∑ Y ∈ traceFamily F, (elementFreq (fiber F Y) i : ℚ)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [elementFreq_inl_eq_sum_fiber, Nat.cast_sum]
      _ = ∑ Y ∈ traceFamily F, ∑ i : Fin k, w i * (elementFreq (fiber F Y) i : ℚ) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = ∑ Y ∈ traceFamily F, weightedFreqSum w (fiber F Y) := rfl
  rw [hsum_w]
  have hsplit : ∑ Y ∈ traceFamily F, weightedFreqSum w (fiber F Y) =
      (∑ Y ∈ pureTrace F, weightedFreqSum w (fiber F Y)) +
      (∑ Y ∈ emptyFreeTrace F, weightedFreqSum w (fiber F Y)) :=
    (Finset.sum_filter_add_sum_filter_not (traceFamily F)
      (fun Y => (∅ : Finset (Fin k)) ∈ fiber F Y) (fun Y => weightedFreqSum w (fiber F Y))).symm
  rw [hsplit]
  have h1 : c0 * (M0 F : ℚ) ≤ ∑ Y ∈ pureTrace F, weightedFreqSum w (fiber F Y) := by
    unfold M0
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun Y hY =>
      hc0 (fiber F Y) (fiber_isUCM_of_isFCExtension hExt (Finset.mem_filter.mp hY).1)
  have h2 : cPlus * (MPlus F : ℚ) ≤ ∑ Y ∈ emptyFreeTrace F, weightedFreqSum w (fiber F Y) := by
    unfold MPlus
    rw [Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun Y hY =>
      hcPlus (fiber F Y) (fiber_isUCMPlus_of_mem_emptyFreeTrace hExt hY)
  linarith

/-- Consequence of `two_regime_seesaw_bound`: forcing every inside atom below `1/2` forces
a size-independent constant fraction `(c_+ - 1/2) / (c_+ - c_0)` of `|F|` into pure-trace fibers. -/
theorem two_regime_seesaw_M0_lower {k : ℕ} {W : Type*} [DecidableEq W]
    {B : Finset (Finset (Fin k))} {F : Finset (Finset (Fin k ⊕ W))}
    (hExt : IsFCExtension B F)
    {w : Fin k → ℚ} (hw : IsWeightSimplex w) {c0 cPlus : ℚ}
    (hc0 : ∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A)
    (hcPlus : ∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A)
    (hsub_half : ∀ i : Fin k, 2 * elementFreq F (Sum.inl i) < F.card) :
    (cPlus - 1 / 2) * (F.card : ℚ) < (cPlus - c0) * (M0 F : ℚ) := by
  have hse := two_regime_seesaw_bound hExt hc0 hcPlus
  have hcard : (F.card : ℚ) = (M0 F : ℚ) + (MPlus F : ℚ) := by exact_mod_cast card_eq_M0_add_MPlus F
  have hk : ∃ i0 : Fin k, 0 < w i0 := by
    by_contra h0; push Not at h0
    have hzero : ∑ i : Fin k, w i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw.1 i)
    linarith [hw.2]
  obtain ⟨i0, hi0⟩ := hk
  have hlt_i : ∀ i : Fin k, (elementFreq F (Sum.inl i) : ℚ) < (1 / 2 : ℚ) * (F.card : ℚ) := fun i => by
    have hq : (2 : ℚ) * (elementFreq F (Sum.inl i) : ℚ) < (F.card : ℚ) := by exact_mod_cast hsub_half i
    linarith
  have hstrict : ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) < (1 / 2 : ℚ) * (F.card : ℚ) := by
    calc
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ)
        < ∑ i : Fin k, w i * ((1 / 2 : ℚ) * (F.card : ℚ)) :=
            Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt_i i)) (hw.1 i))
              ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt_i i0) hi0⟩
      _ = (∑ i : Fin k, w i) * ((1 / 2 : ℚ) * (F.card : ℚ)) := by rw [← Finset.sum_mul]
      _ = (1 / 2 : ℚ) * (F.card : ℚ) := by rw [hw.2, one_mul]
  have hMP : (MPlus F : ℚ) = (F.card : ℚ) - (M0 F : ℚ) := by linarith
  rw [hMP] at hse
  linarith

/-! ### Pure-Kernel `k = 3` (`UCM(baseMin 3)`, `90` Modules) Surplus & Floor Spectrum -/

/-- Scaled per-atom excess `2 * e_i(A) = 2 * d_A(i) - |A|` on `Fin 3`. -/
def twoE3 (A : Finset (Finset (Fin 3))) (i : Fin 3) : ℤ :=
  2 * (elementFreq A i : ℤ) - (A.card : ℤ)

/-- Scaled total excess `2 * s(A) = ∑_{i : Fin 3} (2 * d_A(i) - |A|) = 2 * ∑_{S ∈ A} |S| - 3 * |A|`. -/
def twoS3 (A : Finset (Finset (Fin 3))) : ℤ :=
  ∑ i : Fin 3, twoE3 A i

theorem twoS3_eq (A : Finset (Finset (Fin 3))) :
    twoS3 A = 2 * (∑ S ∈ A, (S.card : ℤ)) - 3 * (A.card : ℤ) := by
  unfold twoS3 twoE3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hsum : ∑ i : Fin 3, (elementFreq A i : ℤ) = ∑ S ∈ A, (S.card : ℤ) := by
    rw [← Nat.cast_sum, sum_elementFreq_eq_sum_card, Nat.cast_sum]
  rw [hsum]; ring

/-- Pure-kernel 8-bit family checker for `UCM({∅, [3]})` over all `256` subfamilies of `2^{[3]}`. -/
private def fam3MaskOf (A : Finset (Finset (Fin 3))) : ℕ :=
  ∑ S ∈ A, 2 ^ maskOfFinset S

private def fam3IsUCM (fm : ℕ) : Bool :=
  Nat.testBit fm 7 &&
  (List.range 8).all (fun x =>
    !Nat.testBit fm x || (List.range 8).all (fun y =>
      !Nat.testBit fm y || Nat.testBit fm (x ||| y)))

private def fam3Card (fm : ℕ) : ℕ := natPopcount 8 fm

private def fam3SumCard (fm : ℕ) : ℕ :=
  ((List.range 8).map (fun m => if Nat.testBit fm m then natPopcount 3 m else 0)).sum

private def fam3SpectrumCheck (fm : ℕ) : Bool :=
  if fam3IsUCM fm then
    let c := fam3Card fm
    let sc := fam3SumCard fm
    let twoS : ℤ := 2 * (sc : ℤ) - 3 * (c : ℤ)
    decide (4 * c ≤ 3 * sc) &&
    (Nat.testBit fm 0 || decide (12 * c ≤ 7 * sc)) &&
    decide (-1 ≤ twoS) &&
    (!decide (twoS < 0) || (decide (twoS = -1) && decide (c = 3 ∨ c = 5)))
  else true

private theorem fam3_spectrum_bitmask_ok :
    countPRange256 fam3IsUCM = 90 ∧
    allRange256 fam3SpectrumCheck = true ∧
    countPRange256 (fun fm =>
      fam3IsUCM fm && decide ((2 * (fam3SumCard fm : ℤ) - 3 * (fam3Card fm : ℤ)) < 0)) = 6 := by
  decide

private theorem fam3MaskOf_eq_maskOfFinset (A : Finset (Finset (Fin 3))) :
    fam3MaskOf A = maskOfFinset (A.image (fun S => (⟨maskOfFinset S, maskOfFinset_lt S⟩ : Fin 8))) := by
  unfold fam3MaskOf maskOfFinset
  rw [Finset.sum_image (fun X _ Y _ h => maskOfFinset_inj (congrArg Fin.val h))]

private theorem fam3MaskOf_lt (A : Finset (Finset (Fin 3))) : fam3MaskOf A < 256 := by
  rw [fam3MaskOf_eq_maskOfFinset A]
  exact maskOfFinset_lt _

private theorem testBit_fam3MaskOf (A : Finset (Finset (Fin 3))) (m : ℕ) (hm : m < 8) :
    Nat.testBit (fam3MaskOf A) m = decide (finsetOfMask 3 m ∈ A) := by
  rw [fam3MaskOf_eq_maskOfFinset A, testBit_maskOfFinset]
  simp only [hm, ↓reduceDIte, Finset.mem_image]
  congr 1
  apply propext
  constructor
  · rintro ⟨S, hSA, hSeq⟩
    have hmS : maskOfFinset S = m := congrArg Fin.val hSeq
    rw [← hmS, finsetOfMask_maskOfFinset]; exact hSA
  · intro hmA
    exact ⟨finsetOfMask 3 m, hmA, Fin.ext (maskOfFinset_finsetOfMask hm)⟩

private theorem fam3_bridge (A : Finset (Finset (Fin 3))) (hA : IsUCM (baseMin 3) A) :
    fam3IsUCM (fam3MaskOf A) = true ∧
    fam3Card (fam3MaskOf A) = A.card ∧
    fam3SumCard (fam3MaskOf A) = ∑ S ∈ A, S.card := by
  have huniv : (Finset.univ : Finset (Fin 3)) ∈ A := ((isUCM_baseMin_iff A).mp hA).1
  have hUC : IsUnionClosed A := hA.2
  have h7 : finsetOfMask 3 7 = Finset.univ := by decide
  have hucm_b : fam3IsUCM (fam3MaskOf A) = true := by
    unfold fam3IsUCM
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨by rw [testBit_fam3MaskOf A 7 (by omega), h7]; simp [huniv], fun x hx => ?_⟩
    by_cases hbx : Nat.testBit (fam3MaskOf A) x = true
    · right
      intro y hy
      by_cases hby : Nat.testBit (fam3MaskOf A) y = true
      · right
        rw [testBit_fam3MaskOf A x hx, decide_eq_true_eq] at hbx
        rw [testBit_fam3MaskOf A y hy, decide_eq_true_eq] at hby
        have hor_lt : (x ||| y) < 8 := or_lt_two_pow (k := 3) hx hy
        rw [testBit_fam3MaskOf A (x ||| y) hor_lt, decide_eq_true_eq]
        have heq_or : finsetOfMask 3 (x ||| y) = finsetOfMask 3 x ∪ finsetOfMask 3 y := by
          apply maskOfFinset_inj
          rw [maskOfFinset_finsetOfMask hor_lt, maskOfFinset_union,
            maskOfFinset_finsetOfMask hx, maskOfFinset_finsetOfMask hy]
        rw [heq_or]
        exact hUC _ hbx _ hby
      · left; exact Bool.eq_false_iff.mpr hby
    · left; exact Bool.eq_false_iff.mpr hbx
  have hcard : fam3Card (fam3MaskOf A) = A.card := by
    unfold fam3Card
    rw [fam3MaskOf_eq_maskOfFinset A, natPopcount_maskOfFinset]
    exact Finset.card_image_of_injective A (fun _ _ h => maskOfFinset_inj (congrArg Fin.val h))
  have hsc : fam3SumCard (fam3MaskOf A) = ∑ S ∈ A, S.card := by
    unfold fam3SumCard
    have hlist : ∀ n : ℕ, ((List.range n).map
        (fun m => if Nat.testBit (fam3MaskOf A) m then natPopcount 3 m else 0)).sum =
        ∑ m ∈ Finset.range n, if Nat.testBit (fam3MaskOf A) m then natPopcount 3 m else 0 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp
    rw [hlist 8]
    have hsum_eq : ∑ m ∈ Finset.range 8,
        (if Nat.testBit (fam3MaskOf A) m then natPopcount 3 m else 0) =
        ∑ m ∈ Finset.range 8, if finsetOfMask 3 m ∈ A then (finsetOfMask 3 m).card else 0 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m < 8 := Finset.mem_range.mp hm
      rw [testBit_fam3MaskOf A m hm', natPopcount_eq_card_finsetOfMask]
      simp
    rw [hsum_eq, ← Finset.sum_filter]
    refine Finset.sum_bij (fun m _ => finsetOfMask 3 m) ?_ ?_ ?_ ?_
    · intro m hm; exact (Finset.mem_filter.mp hm).2
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).1
      have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).1
      rw [← maskOfFinset_finsetOfMask (k := 3) h1, ← maskOfFinset_finsetOfMask (k := 3) h2, heq]
    · intro S hSA
      refine ⟨maskOfFinset S, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (maskOfFinset_lt S), by rwa [finsetOfMask_maskOfFinset]⟩,
        finsetOfMask_maskOfFinset S⟩
    · intro _ _; rfl
  exact ⟨hucm_b, hcard, hsc⟩

/-- Complete pure-kernel characterization of all `90` modules in `UCM({∅, [3]})`:
exact uniform floors `4/9` (`UCM`) and `4/7` (`UCM_+`), `twoS3 A ≥ -1`, and
`twoS3 A < 0 → twoS3 A = -1 ∧ (A.card = 3 ∨ A.card = 5)`. -/
theorem ucm3_complete_spectrum (A : Finset (Finset (Fin 3))) (hA : IsUCM (baseMin 3) A) :
    4 * A.card ≤ 3 * ∑ S ∈ A, S.card ∧
    (∅ ∉ A → 12 * A.card ≤ 7 * ∑ S ∈ A, S.card) ∧
    -1 ≤ twoS3 A ∧
    (twoS3 A < 0 → twoS3 A = -1 ∧ (A.card = 3 ∨ A.card = 5)) := by
  have ⟨hucm, hcard, hsc⟩ := fam3_bridge A hA
  have hchk := (allRange256_eq_true_iff fam3SpectrumCheck).mp fam3_spectrum_bitmask_ok.2.1
    (fam3MaskOf A) (fam3MaskOf_lt A)
  unfold fam3SpectrumCheck at hchk
  simp only [hucm, ↓reduceIte, hcard, hsc] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hchk
  rcases hchk with ⟨⟨⟨h49, h47⟩, hge⟩, hneg⟩
  rw [twoS3_eq]
  have hsum_cast : (∑ S ∈ A, (S.card : ℤ)) = ((∑ S ∈ A, S.card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
  rw [hsum_cast]
  refine ⟨h49, fun h0not => ?_, hge, fun hlt => ?_⟩
  · have hbit0 : Nat.testBit (fam3MaskOf A) 0 = false := by
      rw [testBit_fam3MaskOf A 0 (by omega)]
      have hf0 : finsetOfMask 3 0 = ∅ := by decide
      rw [hf0]; simp [h0not]
    rcases h47 with hb | h12
    · exact absurd (hbit0.symm.trans hb) (by decide)
    · exact h12
  · rcases hneg with hnotlt | ⟨heq, h35⟩
    · exact absurd hlt hnotlt
    · exact ⟨heq, h35⟩

/-- **Theorem 3(b) Specialization at $k = 3$ (`9/16` and `9/128` All-$|\mathcal{F}|$ Bounds):**
For EVERY universe `W` and EVERY union-closed extension `F` of `{∅, [3]}` with all three inside
degrees strictly below `|F| / 2`, we have `9 * |F| < 16 * M_0(F)` and `9 * |F| < 128 * |G_0|`. -/
theorem k3_seesaw_constant_fraction {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin 3 ⊕ W))} (hExt : IsFCExtension (baseMin 3) F)
    (hsub_half : ∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card) :
    9 * F.card < 16 * M0 F ∧ 9 * F.card < 128 * (pureTrace F).card := by
  have hc0 : ∀ A : Finset (Finset (Fin 3)), IsUCM (baseMin 3) A →
      (4 / 9 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum (uniformWeight 3) A := by
    intro A hA
    have h49 := (ucm3_complete_spectrum A hA).1
    have hq : (4 : ℚ) * (A.card : ℚ) ≤ 3 * ∑ S ∈ A, (S.card : ℚ) := by
      have : ((4 * A.card : ℕ) : ℚ) ≤ ((3 * ∑ S ∈ A, S.card : ℕ) : ℚ) := by exact_mod_cast h49
      simpa [Nat.cast_sum] using this
    rw [weightedFreqSum_uniformWeight]; linarith
  have hcPlus : ∀ A : Finset (Finset (Fin 3)), IsUCMPlus (baseMin 3) A →
      (4 / 7 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum (uniformWeight 3) A := by
    intro A hA
    have h47 := (ucm3_complete_spectrum A hA.toUCM).2.1 hA.2
    have hq : (12 : ℚ) * (A.card : ℚ) ≤ 7 * ∑ S ∈ A, (S.card : ℚ) := by
      have : ((12 * A.card : ℕ) : ℚ) ≤ ((7 * ∑ S ∈ A, S.card : ℕ) : ℚ) := by exact_mod_cast h47
      simpa [Nat.cast_sum] using this
    rw [weightedFreqSum_uniformWeight]; linarith
  have hse := two_regime_seesaw_M0_lower hExt (isWeightSimplex_uniformWeight (k := 3) (by omega))
    hc0 hcPlus hsub_half
  have h16 : 9 * F.card < 16 * M0 F := by
    have hq : (9 : ℚ) * (F.card : ℚ) < 16 * (M0 F : ℚ) := by linarith
    exact_mod_cast hq
  have hM0_le : M0 F ≤ 8 * (pureTrace F).card := by
    unfold M0
    calc
      ∑ Y ∈ pureTrace F, (fiber F Y).card
        ≤ ∑ _Y ∈ pureTrace F, 8 := Finset.sum_le_sum fun Y _ => by
            simpa [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ (fiber F Y)
      _ = 8 * (pureTrace F).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨h16, by omega⟩

/-! ## 3. Theorem 3(c): Unconditional All-Universe Minimality $|\mathcal{F}| \ge 19$ & Sharp Witnesses -/

/-- Pairwise excess lemma (`m1-report.md` §3(c) Step 2): for any `A ⊆ 2^{[3]}` with `[3] ∈ A`
and distinct `j1, j2, j3 : Fin 3`, `twoE3 A j1 + twoE3 A j2 < 0` forces BOTH `∅ ∈ A` and `{j3} ∈ A`! -/
theorem pairwise_excess_k3_forces_empty_and_singleton
    {A : Finset (Finset (Fin 3))} (huniv : (Finset.univ : Finset (Fin 3)) ∈ A)
    {j1 j2 j3 : Fin 3} (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h23 : j2 ≠ j3)
    (hlt : twoE3 A j1 + twoE3 A j2 < 0) :
    (∅ : Finset (Fin 3)) ∈ A ∧ ({j3} : Finset (Fin 3)) ∈ A := by
  have hsum : twoE3 A j1 + twoE3 A j2 =
      ∑ S ∈ A, ((if j1 ∈ S then (2 : ℤ) else 0) + (if j2 ∈ S then (2 : ℤ) else 0) - 2) := by
    unfold twoE3 elementFreq
    simp_rw [Finset.card_filter, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.mul_sum, mul_ite, mul_one, mul_zero]
    ring
  let f : Finset (Fin 3) → ℤ := fun S =>
    (if j1 ∈ S then (2 : ℤ) else 0) + (if j2 ∈ S then (2 : ℤ) else 0) - 2
  have hf_univ : f Finset.univ = 2 := by simp [f]
  have hf_ge0 : ∀ S : Finset (Fin 3), S ≠ ∅ → S ≠ {j3} → 0 ≤ f S := by
    intro S hS0 hS3
    dsimp [f]
    by_cases h1 : j1 ∈ S
    · simp only [h1, ↓reduceIte]; split_ifs <;> omega
    · by_cases h2 : j2 ∈ S
      · simp only [h1, h2, ↓reduceIte]; omega
      · exfalso
        have hsub3 : S ⊆ {j3} := by
          intro x hxS
          rw [Finset.mem_singleton]
          have hall3 : x = j1 ∨ x = j2 ∨ x = j3 := by
            fin_cases x <;> fin_cases j1 <;> fin_cases j2 <;> fin_cases j3 <;> simp_all
          rcases hall3 with rfl | rfl | rfl
          · exact absurd hxS h1
          · exact absurd hxS h2
          · rfl
        have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
        obtain ⟨x, hxS⟩ := hne
        have hx3 : x = j3 := Finset.mem_singleton.mp (hsub3 hxS)
        exact hS3 (Finset.Subset.antisymm hsub3 (Finset.singleton_subset_iff.mpr (hx3 ▸ hxS)))
  have hge_bound : 2 - (if (∅ : Finset (Fin 3)) ∈ A then (2 : ℤ) else 0) -
      (if ({j3} : Finset (Fin 3)) ∈ A then (2 : ℤ) else 0) ≤ ∑ S ∈ A, f S := by
    have huniv_ne0 : (Finset.univ : Finset (Fin 3)) ≠ ∅ := by decide
    have huniv_ne3 : (Finset.univ : Finset (Fin 3)) ≠ {j3} := by
      intro h; have := congrArg Finset.card h; simp at this
    rw [← Finset.add_sum_erase A f huniv, hf_univ]
    let B := A.erase Finset.univ
    have hsplit : ∑ S ∈ B, f S =
        (∑ S ∈ B.filter (fun S => S = ∅ ∨ S = {j3}), f S) +
        (∑ S ∈ B.filter (fun S => ¬ (S = ∅ ∨ S = {j3})), f S) :=
      (Finset.sum_filter_add_sum_filter_not B _ f).symm
    rw [hsplit]
    have hpos_rest : 0 ≤ ∑ S ∈ B.filter (fun S => ¬ (S = ∅ ∨ S = {j3})), f S :=
      Finset.sum_nonneg fun S hS => by
        have ⟨h1, h2⟩ := not_or.mp (Finset.mem_filter.mp hS).2
        exact hf_ge0 S h1 h2
    have h0_ne3 : (∅ : Finset (Fin 3)) ≠ {j3} := by simp
    have hbad_eq : ∑ S ∈ B.filter (fun S => S = ∅ ∨ S = {j3}), f S =
        (if (∅ : Finset (Fin 3)) ∈ A then (-2 : ℤ) else 0) +
        (if ({j3} : Finset (Fin 3)) ∈ A then (-2 : ℤ) else 0) := by
      have hf0 : f ∅ = -2 := by simp [f]
      have hf3 : f {j3} = -2 := by simp [f, h13, h23]
      have h0B : (∅ : Finset (Fin 3)) ∈ B ↔ (∅ : Finset (Fin 3)) ∈ A :=
        ⟨fun h => (Finset.mem_erase.mp h).2, fun h => Finset.mem_erase.mpr ⟨huniv_ne0.symm, h⟩⟩
      have h3B : ({j3} : Finset (Fin 3)) ∈ B ↔ ({j3} : Finset (Fin 3)) ∈ A :=
        ⟨fun h => (Finset.mem_erase.mp h).2, fun h => Finset.mem_erase.mpr ⟨huniv_ne3.symm, h⟩⟩
      by_cases h0A : (∅ : Finset (Fin 3)) ∈ A <;> by_cases h3A : ({j3} : Finset (Fin 3)) ∈ A
      · have heq : B.filter (fun S => S = ∅ ∨ S = {j3}) = {∅, {j3}} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h.elim (fun h1 => h1 ▸ h0B.mpr h0A) (fun h2 => h2 ▸ h3B.mpr h3A), h⟩⟩
        rw [heq, Finset.sum_pair h0_ne3, hf0, hf3]; simp [h0A, h3A]
      · have heq : B.filter (fun S => S = ∅ ∨ S = {j3}) = {∅} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hSB, rfl | rfl⟩; exact rfl; exact absurd (h3B.mp hSB) h3A
          · rintro rfl; exact ⟨h0B.mpr h0A, Or.inl rfl⟩
        rw [heq, Finset.sum_singleton, hf0]; simp [h0A, h3A]
      · have heq : B.filter (fun S => S = ∅ ∨ S = {j3}) = {{j3}} := by
          ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hSB, rfl | rfl⟩; exact absurd (h0B.mp hSB) h0A; exact rfl
          · rintro rfl; exact ⟨h3B.mpr h3A, Or.inr rfl⟩
        rw [heq, Finset.sum_singleton, hf3]; simp [h0A, h3A]
      · have heq : B.filter (fun S => S = ∅ ∨ S = {j3}) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
          rcases (Finset.mem_filter.mp hS).2 with rfl | rfl
          · exact h0A (h0B.mp (Finset.mem_filter.mp hS).1)
          · exact h3A (h3B.mp (Finset.mem_filter.mp hS).1)
        rw [heq, Finset.sum_empty]; simp [h0A, h3A]
    by_cases h0A : (∅ : Finset (Fin 3)) ∈ A <;> by_cases h3A : ({j3} : Finset (Fin 3)) ∈ A <;>
      simp only [h0A, h3A, ↓reduceIte] at hbad_eq ⊢ <;> linarith
  rw [hsum] at hlt
  by_cases h0A : (∅ : Finset (Fin 3)) ∈ A <;> by_cases h3A : ({j3} : Finset (Fin 3)) ∈ A
  · exact ⟨h0A, h3A⟩
  · simp [h0A, h3A] at hge_bound; linarith
  · simp [h0A, h3A] at hge_bound; linarith
  · simp [h0A, h3A] at hge_bound; linarith

/-- **Theorem 3(c) — Unconditional All-Universe 19-Set Minimality for `{∅, {0, 1, 2}}`:**
Over **every** finite universe `Fin 3 ⊕ W` of arbitrary size, every union-closed family
`F ⊇ {∅, [3]}` with `∀ i : Fin 3, 2 * d_F(i) < |F|` satisfies:
1. Base fiber `fiber F ∅ = baseMin 3` (`card = 2`);
2. Pure-trace maximum `Z_max = (pureTrace F).biUnion id ∈ pureTrace F` satisfies `Z_max ≠ ∅`
   and `fiber F Z_max = Finset.univ` (`card = 8`);
3. At least `3` negative-`twoS3` fibers outside `{∅, Z_max}` (each of size `≥ 3`);
4. Total cardinality **`19 ≤ F.card`**! -/
theorem all_universe_minimality_19 {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin 3 ⊕ W))} (hExt : IsFCExtension (baseMin 3) F)
    (hsub_half : ∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card) :
    fiber F ∅ = baseMin 3 ∧
    let Zmax := (pureTrace F).biUnion id
    Zmax ∈ pureTrace F ∧ Zmax ≠ ∅ ∧ fiber F Zmax = Finset.univ ∧
    3 ≤ ((traceFamily F).filter (fun Y => twoS3 (fiber F Y) < 0)).card ∧
    19 ≤ F.card := by
  have hUC : IsUnionClosed F := hExt.1
  have h0F : (∅ : Finset (Fin 3 ⊕ W)) ∈ F := by
    simpa [embedLeft_empty] using hExt.2 ∅ (by simp [baseMin])
  have hunivF : embedLeft (W := W) (Finset.univ : Finset (Fin 3)) ∈ F :=
    hExt.2 Finset.univ (by simp [baseMin])
  have h0_pure : (∅ : Finset W) ∈ pureTrace F := empty_mem_pureTrace h0F
  have h0_trace : (∅ : Finset W) ∈ traceFamily F := (Finset.mem_filter.mp h0_pure).1
  -- Excess sum identities across all fibers Y ∈ traceFamily F
  have hsum_twoE : ∀ i : Fin 3,
      ∑ Y ∈ traceFamily F, twoE3 (fiber F Y) i ≤ -1 := by
    intro i
    unfold twoE3
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
      ← elementFreq_inl_eq_sum_fiber, ← card_eq_sum_fiber_card]
    have hlt := hsub_half i
    omega
  have hsum_pair : ∀ j1 j2 : Fin 3,
      ∑ Y ∈ traceFamily F, (twoE3 (fiber F Y) j1 + twoE3 (fiber F Y) j2) ≤ -2 := by
    intro j1 j2
    rw [Finset.sum_add_distrib]
    linarith [hsum_twoE j1, hsum_twoE j2]
  have hsum_twoS : ∑ Y ∈ traceFamily F, twoS3 (fiber F Y) ≤ -3 := by
    unfold twoS3
    rw [Finset.sum_comm, Fin.sum_univ_three]
    linarith [hsum_twoE 0, hsum_twoE 1, hsum_twoE 2]
  -- Step 1: Base fiber A_∅ = {∅, univ} (cannot contain any 1-set or 2-set!)
  have hfib0 : fiber F ∅ = baseMin 3 := by
    ext S
    simp only [baseMin, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hS0
      by_cases hSc0 : S.card = 0
      · left; exact Finset.card_eq_zero.mp hSc0
      · by_cases hSc3 : S.card = 3
        · right; exact Finset.eq_univ_of_card S (by simpa using hSc3)
        · exfalso
          have hS_emb : embedLeft (W := W) S ∈ F := by
            rw [← disjSum_empty_eq_embedLeft]; exact mem_fiber_iff.mp hS0
          have hle3 : S.card ≤ 3 := by simpa using Finset.card_le_univ S
          by_cases hSc1 : S.card = 1
          · -- S = {j}: X ↦ X ∪ {inl j} injects {X ∈ F | inl j ∉ X} into {X ∈ F | inl j ∈ X}!
            obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hSc1
            have hinj : (F.filter (fun X => Sum.inl j ∉ X)).card ≤
                (F.filter (fun X => Sum.inl j ∈ X)).card := by
              refine Finset.card_le_card_of_injOn (fun X => X ∪ embedLeft {j}) ?_ ?_
              · intro X hX
                have ⟨hXF, _⟩ := Finset.mem_filter.mp hX
                refine Finset.mem_filter.mpr ⟨hUC X hXF _ hS_emb,
                  Finset.mem_union_right X ((mem_embedLeft_inl {j} j).mpr (Finset.mem_singleton_self j))⟩
              · intro X₁ hX₁ X₂ hX₂ heq
                have h1 := (Finset.mem_filter.mp hX₁).2
                have h2 := (Finset.mem_filter.mp hX₂).2
                have hemb_sing : embedLeft (W := W) {j} = {Sum.inl j} := by
                  ext u; cases u <;> simp [embedLeft]
                dsimp only at heq
                rw [hemb_sing] at heq
                have h1' : X₁ ∪ {Sum.inl j} = insert (Sum.inl j) X₁ := by
                  rw [Finset.union_comm, Finset.singleton_union]
                have h2' : X₂ ∪ {Sum.inl j} = insert (Sum.inl j) X₂ := by
                  rw [Finset.union_comm, Finset.singleton_union]
                rw [h1', h2'] at heq
                have := congrArg (fun X => X.erase (Sum.inl j)) heq
                simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
            have hsum := card_filter_add_card_filter_not F (fun X => Sum.inl j ∈ X)
            have hlt := hsub_half j
            unfold elementFreq at hlt
            omega
          · -- S = {j1, j2}: every fiber A_Y is closed under ∪ {j1, j2}, forcing twoE3 A_Y j1 + twoE3 A_Y j2 ≥ 0!
            have hSc2 : S.card = 2 := by omega
            obtain ⟨j1, j2, hj12, rfl⟩ := Finset.card_eq_two.mp hSc2
            have hfib_nonneg : ∀ Y ∈ traceFamily F,
                0 ≤ twoE3 (fiber F Y) j1 + twoE3 (fiber F Y) j2 := by
              intro Y hY
              let A := fiber F Y
              have hcl : ∀ T ∈ A, T ∪ {j1, j2} ∈ A := by
                intro T hT
                rw [mem_fiber_iff] at hT ⊢
                have hu := hUC _ hT _ hS_emb
                rw [← disjSum_empty_eq_embedLeft, disjSum_union_disjSum, Finset.union_empty] at hu
                exact hu
              -- Pairing injection: {T ∈ A | j1 ∉ T ∧ j2 ∉ T} → {T ∈ A | j1 ∈ T ∧ j2 ∈ T} via T ↦ T ∪ {j1, j2}!
              let A00 := A.filter (fun T => j1 ∉ T ∧ j2 ∉ T)
              let A11 := A.filter (fun T => j1 ∈ T ∧ j2 ∈ T)
              have hinj : A00.card ≤ A11.card := by
                refine Finset.card_le_card_of_injOn (fun T => T ∪ {j1, j2}) ?_ ?_
                · intro T hT
                  exact Finset.mem_filter.mpr ⟨hcl T (Finset.mem_filter.mp hT).1, by simp, by simp⟩
                · intro T₁ hT₁ T₂ hT₂ heq
                  have h1 := (Finset.mem_filter.mp hT₁).2
                  have h2 := (Finset.mem_filter.mp hT₂).2
                  have hd1 : Disjoint T₁ {j1, j2} := by
                    rw [Finset.disjoint_right]; intro x hx; simp only [Finset.mem_insert,
                      Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exacts [h1.1, h1.2]
                  have hd2 : Disjoint T₂ {j1, j2} := by
                    rw [Finset.disjoint_right]; intro x hx; simp only [Finset.mem_insert,
                      Finset.mem_singleton] at hx; rcases hx with rfl | rfl; exacts [h2.1, h2.2]
                  dsimp only at heq
                  have := congrArg (fun X => X \ {j1, j2}) heq
                  rw [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] at this
                  exact this
              have hsum_pair_A : twoE3 A j1 + twoE3 A j2 = 2 * ((A11.card : ℤ) - (A00.card : ℤ)) := by
                have hsum_e : twoE3 A j1 + twoE3 A j2 =
                    ∑ T ∈ A, ((if j1 ∈ T then (2 : ℤ) else 0) + (if j2 ∈ T then (2 : ℤ) else 0) - 2) := by
                  unfold twoE3 elementFreq
                  simp_rw [Finset.card_filter, Finset.sum_sub_distrib, Finset.sum_add_distrib,
                    Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
                    Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
                  ring
                rw [hsum_e]
                have hterm : ∀ T ∈ A,
                    ((if j1 ∈ T then (2 : ℤ) else 0) + (if j2 ∈ T then (2 : ℤ) else 0) - 2) =
                    (if j1 ∈ T ∧ j2 ∈ T then (2 : ℤ) else 0) - (if j1 ∉ T ∧ j2 ∉ T then (2 : ℤ) else 0) := by
                  intro T _
                  by_cases h1 : j1 ∈ T <;> by_cases h2 : j2 ∈ T <;> simp [h1, h2]
                rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_filter,
                  ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
                dsimp only [A11, A00]; ring
              rw [hsum_pair_A]
              omega
            have htot_nonneg : 0 ≤ ∑ Y ∈ traceFamily F, (twoE3 (fiber F Y) j1 + twoE3 (fiber F Y) j2) :=
              Finset.sum_nonneg hfib_nonneg
            linarith [hsum_pair j1 j2]
    · rintro (rfl | rfl)
      · exact (Finset.mem_filter.mp h0_pure).2
      · rw [mem_fiber_iff, disjSum_empty_eq_embedLeft]; exact hunivF
  -- Step 2: Pure-trace maximum Zmax = (pureTrace F).biUnion id has fiber F Zmax = univ (card 8)!
  let Zmax : Finset W := (pureTrace F).biUnion id
  have hZmax_mem : Zmax ∈ pureTrace F :=
    biUnion_mem_of_isUnionClosed (pureTrace_isUnionClosed hUC) ⟨∅, h0_pure⟩
  have hsing_in_Zmax : ∀ j : Fin 3, ({j} : Finset (Fin 3)) ∈ fiber F Zmax := by
    intro j3
    -- Pick distinct j1, j2 ≠ j3!
    have hex_pair : ∃ j1 j2 : Fin 3, j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 := by
      fin_cases j3
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨j1, j2, h12, h13, h23⟩ := hex_pair
    -- Since ∑ Y, (twoE j1 + twoE j2) ≤ -2 < 0, some Y ∈ traceFamily F has twoE j1 + twoE j2 < 0!
    have hex_Y : ∃ Y ∈ traceFamily F, twoE3 (fiber F Y) j1 + twoE3 (fiber F Y) j2 < 0 := by
      by_contra hall
      push Not at hall
      have hge : 0 ≤ ∑ Y ∈ traceFamily F, (twoE3 (fiber F Y) j1 + twoE3 (fiber F Y) j2) :=
        Finset.sum_nonneg hall
      linarith [hsum_pair j1 j2]
    obtain ⟨Y, hYtr, hYlt⟩ := hex_Y
    have hunivY : (Finset.univ : Finset (Fin 3)) ∈ fiber F Y :=
      ((isUCM_baseMin_iff _).mp (fiber_isUCM_of_isFCExtension hExt hYtr)).1
    have ⟨h0Y, hj3Y⟩ := pairwise_excess_k3_forces_empty_and_singleton hunivY h12 h13 h23 hYlt
    have hYpure : Y ∈ pureTrace F := Finset.mem_filter.mpr ⟨hYtr, h0Y⟩
    have hYsub : Y ⊆ Zmax := Finset.subset_biUnion_of_mem id hYpure
    have hfib_sub := (fiber_subset_union_pureTrace hUC hYtr hZmax_mem).2.1
    rw [Finset.union_eq_right.mpr hYsub] at hfib_sub
    exact hfib_sub hj3Y
  have hfib_Zmax : fiber F Zmax = Finset.univ := by
    have hUC_Z : IsUnionClosed (fiber F Zmax) :=
      (fiber_isUCM_of_isFCExtension hExt (Finset.mem_filter.mp hZmax_mem).1).2
    have h0_Z : (∅ : Finset (Fin 3)) ∈ fiber F Zmax := (Finset.mem_filter.mp hZmax_mem).2
    ext S
    simp only [Finset.mem_univ, iff_true]
    by_cases hS0 : S = ∅
    · rwa [hS0]
    · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
      have hbi : (S.image (fun j => ({j} : Finset (Fin 3)))).biUnion id = S := by ext x; simp
      rw [← hbi]
      exact biUnion_subset_mem_of_isUnionClosed hUC_Z _
        (fun X hX => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hX; exact hsing_in_Zmax j)
        (hSne.image _)
  have hZmax_ne0 : Zmax ≠ ∅ := by
    intro h
    have hc := congrArg Finset.card (h ▸ hfib_Zmax)
    rw [hfib0] at hc
    have h2 : (baseMin 3).card = 2 := by decide
    have h8 : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
    omega
  -- Step 3: At least 3 negative-twoS3 fibers D outside {∅, Zmax}, each of size ≥ 3!
  let D : Finset (Finset W) := (traceFamily F).filter (fun Y => twoS3 (fiber F Y) < 0)
  have htwoS_0 : twoS3 (fiber F ∅) = 0 := by rw [hfib0]; decide
  have htwoS_Z : twoS3 (fiber F Zmax) = 0 := by rw [hfib_Zmax]; decide
  have h0_notD : (∅ : Finset W) ∉ D := by simp [D, htwoS_0]
  have hZ_notD : Zmax ∉ D := by simp [D, htwoS_Z]
  have hD_props : ∀ Y ∈ D, twoS3 (fiber F Y) = -1 ∧ 3 ≤ (fiber F Y).card := by
    intro Y hY
    have ⟨hYtr, hYlt⟩ := Finset.mem_filter.mp hY
    have ⟨hneg1, h35⟩ := (ucm3_complete_spectrum (fiber F Y)
      (fiber_isUCM_of_isFCExtension hExt hYtr)).2.2.2 hYlt
    exact ⟨hneg1, by rcases h35 with h | h <;> omega⟩
  have hD_card : 3 ≤ D.card := by
    have hsplit : ∑ Y ∈ traceFamily F, twoS3 (fiber F Y) =
        (∑ Y ∈ D, twoS3 (fiber F Y)) +
        (∑ Y ∈ (traceFamily F).filter (fun Y => ¬ twoS3 (fiber F Y) < 0), twoS3 (fiber F Y)) :=
      (Finset.sum_filter_add_sum_filter_not (traceFamily F) _ _).symm
    have hnonneg_rest : 0 ≤ ∑ Y ∈ (traceFamily F).filter (fun Y => ¬ twoS3 (fiber F Y) < 0),
        twoS3 (fiber F Y) :=
      Finset.sum_nonneg fun Y hY => by
        have := (Finset.mem_filter.mp hY).2; omega
    have hD_sum : ∑ Y ∈ D, twoS3 (fiber F Y) = -(D.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun Y hY => (hD_props Y hY).1), Finset.sum_const, nsmul_eq_mul]
      ring
    omega
  -- Step 4: Total cardinality ≥ 2 + 8 + 3 * |D| ≥ 19!
  have hcard19 : 19 ≤ F.card := by
    rw [card_eq_sum_fiber_card F]
    have hZmax_tr : Zmax ∈ traceFamily F := (Finset.mem_filter.mp hZmax_mem).1
    have hsub : insert (∅ : Finset W) (insert Zmax D) ⊆ traceFamily F :=
      Finset.insert_subset_iff.mpr ⟨h0_trace,
        Finset.insert_subset_iff.mpr ⟨hZmax_tr, Finset.filter_subset _ _⟩⟩
    have h0_notZD : (∅ : Finset W) ∉ insert Zmax D := by
      simp [hZmax_ne0.symm, h0_notD]
    have hle : ∑ Y ∈ insert (∅ : Finset W) (insert Zmax D), (fiber F Y).card ≤
        ∑ Y ∈ traceFamily F, (fiber F Y).card :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert h0_notZD, Finset.sum_insert hZ_notD, hfib0, hfib_Zmax] at hle
    have h2 : (baseMin 3).card = 2 := by decide
    have h8 : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
    have hD_ge : 3 * D.card ≤ ∑ Y ∈ D, (fiber F Y).card := by
      calc
        3 * D.card = ∑ _Y ∈ D, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ Y ∈ D, (fiber F Y).card := Finset.sum_le_sum fun Y hY => (hD_props Y hY).2
    omega
  exact ⟨hfib0, hZmax_mem, hZmax_ne0, hfib_Zmax, hD_card, hcard19⟩

/-! ### Sharpness Witness `F_19` (`charter.md` Hand Case 2) & Boundary Witnesses `F_21`, `F_29` -/

/-- Helper building a union-closed extension from explicit `(fiber_A, trace_Y)` pairs. -/
def familyOfFibers {k m : ℕ} (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m))) :
    Finset (Finset (Fin k ⊕ Fin m)) :=
  pairs.foldl (fun acc p => acc ∪ p.1.image (fun S => S.disjSum p.2)) ∅

private theorem mem_familyOfFibers_foldl {k m : ℕ}
    (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m)))
    (init : Finset (Finset (Fin k ⊕ Fin m))) (X : Finset (Fin k ⊕ Fin m)) :
    X ∈ pairs.foldl (fun acc p => acc ∪ p.1.image (fun S => S.disjSum p.2)) init ↔
      X ∈ init ∨ ∃ p ∈ pairs, ∃ S ∈ p.1, S.disjSum p.2 = X := by
  induction pairs generalizing init with
  | nil => simp
  | cons hd tl ih =>
    rw [List.foldl_cons, ih]
    simp only [Finset.mem_union, Finset.mem_image, List.mem_cons]
    constructor
    · rintro ((h | ⟨S, hS, rfl⟩) | ⟨p, hp, S, hS, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨hd, Or.inl rfl, S, hS, rfl⟩
      · exact Or.inr ⟨p, Or.inr hp, S, hS, rfl⟩
    · rintro (h | ⟨p, rfl | hp, S, hS, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨S, hS, rfl⟩)
      · exact Or.inr ⟨p, hp, S, hS, rfl⟩

private theorem mem_familyOfFibers_iff {k m : ℕ}
    (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m))) (X : Finset (Fin k ⊕ Fin m)) :
    X ∈ familyOfFibers pairs ↔ ∃ p ∈ pairs, ∃ S ∈ p.1, S.disjSum p.2 = X := by
  unfold familyOfFibers
  rw [mem_familyOfFibers_foldl]
  simp

private theorem fiber_familyOfFibers {k m : ℕ}
    (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m)))
    (hnd : (pairs.map Prod.snd).Nodup) {p : Finset (Finset (Fin k)) × Finset (Fin m)}
    (hp : p ∈ pairs) :
    fiber (familyOfFibers pairs) p.2 = p.1 := by
  ext S
  rw [mem_fiber_iff, mem_familyOfFibers_iff]
  constructor
  · rintro ⟨q, hq, T, hTq, hEq⟩
    have hYeq : q.2 = p.2 := by
      have := congrArg rightPart hEq
      simpa [rightPart_disjSum] using this
    have hqp : q = p := by
      obtain ⟨i, hi, rfl⟩ := List.get_of_mem hq
      obtain ⟨j, hj, rfl⟩ := List.get_of_mem hp
      have hij : i = j := by
        have hinj := List.nodup_iff_injective_get.mp hnd
        have hlen : (pairs.map Prod.snd).length = pairs.length := List.length_map _
        have hget : (pairs.map Prod.snd).get ⟨i.1, by omega⟩ = (pairs.map Prod.snd).get ⟨j.1, by omega⟩ := by
          simpa using hYeq
        have hval : (⟨i.1, by omega⟩ : Fin (pairs.map Prod.snd).length).val =
            (⟨j.1, by omega⟩ : Fin (pairs.map Prod.snd).length).val :=
          congrArg Fin.val (hinj hget)
        exact Fin.ext hval
      subst hij; rfl
    subst hqp
    have hSeq : T = S := by
      have := congrArg leftPart hEq
      simpa [leftPart_disjSum] using this
    exact hSeq ▸ hTq
  · intro hS; exact ⟨p, hp, S, hS, rfl⟩

private theorem traceFamily_familyOfFibers {k m : ℕ}
    (pairs : List (Finset (Finset (Fin k)) × Finset (Fin m)))
    (hne : ∀ p ∈ pairs, p.1.Nonempty) :
    traceFamily (familyOfFibers pairs) = (pairs.map Prod.snd).toFinset := by
  ext Y
  simp only [traceFamily, Finset.mem_image, mem_familyOfFibers_iff, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨X, ⟨p, hp, S, _, rfl⟩, rfl⟩
    exact ⟨p, hp, (rightPart_disjSum S p.2).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨S, hS⟩ := hne p hp
    exact ⟨S.disjSum p.2, ⟨p, hp, S, hS, rfl⟩, rightPart_disjSum S p.2⟩

/-- Pure-kernel bitmask-verified constructor for `familyOfFibers` on `Fin 3 ⊕ Fin m`:
decodes `List (ℕ × ℕ)` of `(fiber3Mask, traceMMask)` into `Finset (Finset (Fin 3)) × Finset (Fin m)`. -/
def decodeFam3 (fm : ℕ) : Finset (Finset (Fin 3)) :=
  (Finset.univ : Finset (Finset (Fin 3))).filter (fun S => Nat.testBit fm (maskOfFinset S))

private theorem mem_decodeFam3_iff (fm : ℕ) (S : Finset (Fin 3)) :
    S ∈ decodeFam3 fm ↔ Nat.testBit fm (maskOfFinset S) = true := by
  simp [decodeFam3]

private def fam3UnionClosedWith (fm1 fm2 fm3 : ℕ) : Bool :=
  (List.range 8).all (fun x =>
    !Nat.testBit fm1 x || (List.range 8).all (fun y =>
      !Nat.testBit fm2 y || Nat.testBit fm3 (x ||| y)))

private def maskFibersCheck (m : ℕ) (spec : List (ℕ × ℕ)) : Bool :=
  let ys := spec.map Prod.snd
  ys.Nodup &&
  spec.all (fun p => decide (p.1 < 256) && decide (p.2 < 2 ^ m) && decide (p.1 ≠ 0)) &&
  spec.any (fun p => decide (p.2 = 0) && Nat.testBit p.1 0 && Nat.testBit p.1 7) &&
  spec.all (fun p1 => spec.all (fun p2 =>
    spec.any (fun p3 => decide ((p1.2 ||| p2.2) = p3.2) && fam3UnionClosedWith p1.1 p2.1 p3.1)))

private def maskFibersCard (spec : List (ℕ × ℕ)) : ℕ :=
  (spec.map (fun p => fam3Card p.1)).sum

private def maskFibersFreqIn (spec : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  (spec.map (fun p => (List.range 8).countP (fun x => Nat.testBit p.1 x && Nat.testBit x i))).sum

private def maskFibersFreqOut (spec : List (ℕ × ℕ)) (j : ℕ) : ℕ :=
  (spec.map (fun p => if Nat.testBit p.2 j then fam3Card p.1 else 0)).sum

private theorem decodeFam3_card (fm : ℕ) (hfm : fm < 256) :
    (decodeFam3 fm).card = fam3Card fm := by
  have heq : fam3MaskOf (decodeFam3 fm) = fm := by
    apply Nat.eq_of_testBit_eq
    intro n
    by_cases hn : n < 8
    · rw [testBit_fam3MaskOf _ n hn]
      simp only [mem_decodeFam3_iff, maskOfFinset_finsetOfMask (k := 3) hn]
      cases Nat.testBit fm n <;> rfl
    · have h256 : 256 ≤ 2 ^ n :=
        le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : fam3MaskOf (decodeFam3 fm) < 2 ^ n := lt_of_lt_of_le (fam3MaskOf_lt _) h256
      have h2 : fm < 2 ^ n := lt_of_lt_of_le hfm h256
      rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]
  calc
    (decodeFam3 fm).card
      = ((decodeFam3 fm).image (fun S => (⟨maskOfFinset S, maskOfFinset_lt S⟩ : Fin 8))).card :=
          (Finset.card_image_of_injective _ (fun _ _ h => maskOfFinset_inj (congrArg Fin.val h))).symm
    _ = natPopcount 8 (maskOfFinset ((decodeFam3 fm).image
          (fun S => (⟨maskOfFinset S, maskOfFinset_lt S⟩ : Fin 8)))) :=
          (natPopcount_maskOfFinset _).symm
    _ = natPopcount 8 (fam3MaskOf (decodeFam3 fm)) := by rw [← fam3MaskOf_eq_maskOfFinset]
    _ = fam3Card fm := by rw [heq]; rfl

private theorem decodeFam3_freq (fm : ℕ) (i : Fin 3) :
    elementFreq (decodeFam3 fm) i =
      (List.range 8).countP (fun x => Nat.testBit fm x && Nat.testBit x i.1) := by
  have hcp : ∀ n : ℕ, (List.range n).countP (fun x => Nat.testBit fm x && Nat.testBit x i.1) =
      ((Finset.range n).filter (fun x => Nat.testBit fm x = true ∧ Nat.testBit x i.1 = true)).card := by
    intro n
    induction n with
    | zero => simp
    | succ r ih =>
      rw [List.range_succ, List.countP_append, ih, Finset.range_add_one, Finset.filter_insert]
      simp only [List.countP_cons, List.countP_nil, Bool.and_eq_true]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter]), Nat.add_comm]
      · simp
  rw [hcp 8]
  unfold elementFreq
  refine Finset.card_bij (fun S _ => maskOfFinset S) ?_ ?_ ?_
  · intro S hS
    have ⟨hSfm, hiS⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (maskOfFinset_lt S),
      (mem_decodeFam3_iff fm S).mp hSfm, ?_⟩
    rw [testBit_maskOfFinset]; simp [i.isLt, hiS]
  · intro S₁ _ S₂ _ h; exact maskOfFinset_inj h
  · intro x hx
    have ⟨hx8, hxfm, hxi⟩ := Finset.mem_filter.mp hx
    have hxlt : x < 8 := Finset.mem_range.mp hx8
    refine ⟨finsetOfMask 3 x, Finset.mem_filter.mpr ⟨?_, ?_⟩, maskOfFinset_finsetOfMask hxlt⟩
    · rw [mem_decodeFam3_iff, maskOfFinset_finsetOfMask hxlt]; exact hxfm
    · rw [mem_finsetOfMask]; exact hxi

private theorem decodeFam3_nonempty (fm : ℕ) (hfm : fm < 256) (hne : fm ≠ 0) :
    (decodeFam3 fm).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hbits : ∀ n : ℕ, Nat.testBit fm n = false := by
    intro n
    by_cases hn : n < 8
    · by_contra ht
      have htb : Nat.testBit fm n = true := Bool.eq_true_of_not_eq_false ht
      have hmem : finsetOfMask 3 n ∈ decodeFam3 fm := by
        rw [mem_decodeFam3_iff, maskOfFinset_finsetOfMask hn]; exact htb
      rw [hemp] at hmem; exact Finset.notMem_empty _ hmem
    · have h256 : 256 ≤ 2 ^ n :=
        le_trans (by decide : 256 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega))
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hfm h256)
  exact hne (Nat.eq_of_testBit_eq fun n => by rw [hbits n, Nat.zero_testBit])

private theorem familyOfFibers_of_maskSpec {m : ℕ} (spec : List (ℕ × ℕ))
    (hchk : maskFibersCheck m spec = true) :
    let pairs := spec.map (fun p => (decodeFam3 p.1, finsetOfMask m p.2))
    let F := familyOfFibers pairs
    IsFCExtension (baseMin 3) F ∧
    F.card = maskFibersCard spec ∧
    (∀ i : Fin 3, elementFreq F (Sum.inl i) = maskFibersFreqIn spec i.1) ∧
    (∀ j : Fin m, elementFreq F (Sum.inr j) = maskFibersFreqOut spec j.1) ∧
    (∀ p ∈ spec, fiber F (finsetOfMask m p.2) = decodeFam3 p.1) ∧
    traceFamily F = (spec.map (fun p => finsetOfMask m p.2)).toFinset := by
  intro pairs F
  unfold maskFibersCheck at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hnd_y, hbounds⟩, ⟨p0, hp0, ⟨hp0_y, hp0_0⟩, hp0_7⟩⟩, huc_spec⟩
  have hnd_pairs : (pairs.map Prod.snd).Nodup := by
    have hmap : pairs.map Prod.snd = (spec.map Prod.snd).map (finsetOfMask m) := by
      simp [pairs, List.map_map, Function.comp_def]
    rw [hmap]
    refine List.Nodup.map_on ?_ hnd_y
    intro y1 hy1 y2 hy2 heq
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hy1
    obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hy2
    have h1 := (hbounds p1 hp1).1.2
    have h2 := (hbounds p2 hp2).1.2
    rw [← maskOfFinset_finsetOfMask (k := m) h1, ← maskOfFinset_finsetOfMask (k := m) h2, heq]
  have hne_pairs : ∀ q ∈ pairs, q.1.Nonempty := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact decodeFam3_nonempty p.1 (hbounds p hp).1.1 (hbounds p hp).2
  have hfib : ∀ p ∈ spec, fiber F (finsetOfMask m p.2) = decodeFam3 p.1 := fun p hp =>
    fiber_familyOfFibers pairs hnd_pairs (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have htr : traceFamily F = (spec.map (fun p => finsetOfMask m p.2)).toFinset := by
    have h := traceFamily_familyOfFibers pairs hne_pairs
    simpa [pairs, List.map_map, Function.comp_def] using h
  have hUC : IsUnionClosed F := by
    intro X₁ hX₁ X₂ hX₂
    rw [mem_familyOfFibers_iff] at hX₁ hX₂ ⊢
    obtain ⟨q1, hq1, S1, hS1, rfl⟩ := hX₁
    obtain ⟨q2, hq2, S2, hS2, rfl⟩ := hX₂
    obtain ⟨p1, hp1, rfl⟩ := List.mem_map.mp hq1
    obtain ⟨p2, hp2, rfl⟩ := List.mem_map.mp hq2
    obtain ⟨p3, hp3, hy3, hcl3⟩ := huc_spec p1 hp1 p2 hp2
    have hS1b := (mem_decodeFam3_iff p1.1 S1).mp hS1
    have hS2b := (mem_decodeFam3_iff p2.1 S2).mp hS2
    unfold fam3UnionClosedWith at hcl3
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hcl3
    have hS12b : Nat.testBit p3.1 (maskOfFinset (S1 ∪ S2)) = true := by
      rw [maskOfFinset_union]
      have hstep := hcl3 (maskOfFinset S1) (maskOfFinset_lt S1)
      rcases hstep with hf | hall
      · exact absurd (hS1b.symm.trans hf) (by decide)
      · rcases hall (maskOfFinset S2) (maskOfFinset_lt S2) with hf | ht
        · exact absurd (hS2b.symm.trans hf) (by decide)
        · exact ht
    have hY12 : finsetOfMask m p1.2 ∪ finsetOfMask m p2.2 = finsetOfMask m p3.2 := by
      apply maskOfFinset_inj
      rw [maskOfFinset_union, maskOfFinset_finsetOfMask (hbounds p1 hp1).1.2,
        maskOfFinset_finsetOfMask (hbounds p2 hp2).1.2, hy3,
        maskOfFinset_finsetOfMask (hbounds p3 hp3).1.2]
    refine ⟨(decodeFam3 p3.1, finsetOfMask m p3.2),
      List.mem_map.mpr ⟨p3, hp3, rfl⟩,
      S1 ∪ S2, (mem_decodeFam3_iff p3.1 _).mpr hS12b, ?_⟩
    rw [← hY12, disjSum_union_disjSum]
  have hExt : IsFCExtension (baseMin 3) F := by
    refine ⟨hUC, fun S hS => ?_⟩
    rw [mem_familyOfFibers_iff]
    refine ⟨(decodeFam3 p0.1, finsetOfMask m p0.2),
      List.mem_map.mpr ⟨p0, hp0, rfl⟩, S, ?_, ?_⟩
    · simp only [baseMin, Finset.mem_insert, Finset.mem_singleton] at hS
      rw [mem_decodeFam3_iff]
      rcases hS with rfl | rfl
      · simpa [maskOfFinset] using hp0_0
      · have h7 : maskOfFinset (Finset.univ : Finset (Fin 3)) = 7 := by decide
        rwa [h7]
    · have h0m : finsetOfMask m p0.2 = ∅ := by rw [hp0_y]; ext x; simp [mem_finsetOfMask]
      rw [h0m, disjSum_empty_eq_embedLeft]
  -- Helper: sum over `traceFamily F` equals list sum over `spec`!
  have hsum_tr : ∀ f : Finset (Fin m) → ℕ,
      ∑ Y ∈ traceFamily F, f Y = (spec.map (fun p => f (finsetOfMask m p.2))).sum := by
    intro f
    rw [htr]
    have hnd_f : (spec.map (fun p => finsetOfMask m p.2)).Nodup := by
      simpa [pairs, List.map_map, Function.comp_def] using hnd_pairs
    rw [List.sum_toFinset _ hnd_f, List.map_map]; rfl
  have hcard : F.card = maskFibersCard spec := by
    rw [card_eq_sum_fiber_card F, hsum_tr]
    unfold maskFibersCard
    congr 1
    refine List.map_congr_left fun p hp => ?_
    rw [hfib p hp, decodeFam3_card p.1 (hbounds p hp).1.1]
  have hfreq_in : ∀ i : Fin 3, elementFreq F (Sum.inl i) = maskFibersFreqIn spec i.1 := by
    intro i
    rw [elementFreq_inl_eq_sum_fiber, hsum_tr]
    unfold maskFibersFreqIn
    congr 1
    refine List.map_congr_left fun p hp => ?_
    rw [hfib p hp, decodeFam3_freq p.1 i]
  have hfreq_out : ∀ j : Fin m, elementFreq F (Sum.inr j) = maskFibersFreqOut spec j.1 := by
    intro j
    rw [elementFreq_inr_eq_sum_fiber, Finset.sum_filter, hsum_tr]
    unfold maskFibersFreqOut
    congr 1
    refine List.map_congr_left fun p hp => ?_
    rw [hfib p hp, decodeFam3_card p.1 (hbounds p hp).1.1]
    simp only [mem_finsetOfMask]
  exact ⟨hExt, hcard, hfreq_in, hfreq_out, hfib, htr⟩

/-- Sharp 19-set union-closed extension `F_19 ⊆ 2^{[3] ⊕ [3]}` attaining equality in Theorem 3(c)
(`9/19 < 1/2` on all three inside atoms, `14/19 > 1/2` on all three outside atoms). -/
def witnessF19Spec : List (ℕ × ℕ) :=
  [(129, 0), (131, 6), (133, 5), (145, 3), (255, 7)]

def witnessF19 : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  familyOfFibers (witnessF19Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 3 p.2)))

theorem witnessF19_certified :
    IsFCExtension (baseMin 3) witnessF19 ∧
    witnessF19.card = 19 ∧
    (∀ i : Fin 3, elementFreq witnessF19 (Sum.inl i) = 9) ∧
    (∀ j : Fin 3, elementFreq witnessF19 (Sum.inr j) = 14) := by
  have h := familyOfFibers_of_maskSpec (m := 3) witnessF19Spec (by decide)
  dsimp only at h
  unfold witnessF19
  refine ⟨h.1, h.2.1.trans (by decide), fun i => ?_, fun j => ?_⟩
  · rw [h.2.2.1 i]; fin_cases i <;> decide
  · rw [h.2.2.2.1 j]; fin_cases j <;> decide

/-- Boundary witness `F_21 ⊆ 2^{[3] ⊕ [3]}` (`m1-report.md` §3(c)): realizes a shared 5-set
negative-surplus fiber `2^{{1, 2}} ∪ {[3]}` (`Z^{(1)} = Z^{(2)}`) with all inside degrees `10/21 < 1/2`. -/
def witnessF21Spec : List (ℕ × ℕ) :=
  [(129, 0), (131, 6), (131, 5), (213, 3), (255, 7)]

def witnessF21 : Finset (Finset (Fin 3 ⊕ Fin 3)) :=
  familyOfFibers (witnessF21Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 3 p.2)))

theorem witnessF21_certified :
    IsFCExtension (baseMin 3) witnessF21 ∧
    witnessF21.card = 21 ∧
    (∀ i : Fin 3, elementFreq witnessF21 (Sum.inl i) = 10) := by
  have h := familyOfFibers_of_maskSpec (m := 3) witnessF21Spec (by decide)
  dsimp only at h
  unfold witnessF21
  refine ⟨h.1, h.2.1.trans (by decide), fun i => ?_⟩
  rw [h.2.2.1 i]; fin_cases i <;> decide

/-- Boundary witness `F_29 ⊆ 2^{[3] ⊕ [7]}` (`m1-report.md` §3(c)): realizes global top fiber
`|A_{Y_max}| = 1` (not `8`) while pure-trace maximum achieves `|A_{Z_max}| = 8`, with all
three inside degrees `14/29 < 1/2`. -/
def witnessF29Spec : List (ℕ × ℕ) :=
  [(129, 0), (131, 62), (133, 61), (145, 59), (131, 55), (133, 47), (145, 31), (255, 63), (128, 127)]

def witnessF29 : Finset (Finset (Fin 3 ⊕ Fin 7)) :=
  familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2)))

theorem witnessF29_certified :
    IsFCExtension (baseMin 3) witnessF29 ∧
    witnessF29.card = 29 ∧
    (∀ i : Fin 3, elementFreq witnessF29 (Sum.inl i) = 14) ∧
    (fiber witnessF29 Finset.univ).card = 1 ∧
    (fiber witnessF29 ((pureTrace witnessF29).biUnion id)).card = 8 := by
  have h := familyOfFibers_of_maskSpec (m := 7) witnessF29Spec (by decide)
  dsimp only at h
  unfold witnessF29
  have htop_mask : (Finset.univ : Finset (Fin 7)) = finsetOfMask 7 127 := by
    ext x; simp [mem_finsetOfMask]; fin_cases x <;> decide
  have htop_card : (fiber (familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2)))) Finset.univ).card = 1 := by
    rw [htop_mask, h.2.2.2.2.1 (128, 127) (by simp [witnessF29Spec]),
      decodeFam3_card 128 (by omega)]
    decide
  have hZmax_eq : (pureTrace (familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2))))).biUnion id = finsetOfMask 7 63 := by
    have hpt_sub : ∀ Y ∈ pureTrace (familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2)))), Y ⊆ finsetOfMask 7 63 := by
      intro Y hY
      have hYtr := (Finset.mem_filter.mp hY).1
      have h0Y := (Finset.mem_filter.mp hY).2
      rw [h.2.2.2.2.2] at hYtr
      simp only [List.mem_toFinset, List.mem_map] at hYtr
      obtain ⟨p, hp, rfl⟩ := hYtr
      rw [h.2.2.2.2.1 p hp, mem_decodeFam3_iff] at h0Y
      simp only [maskOfFinset, Finset.sum_empty] at h0Y
      have hp63 : (p.2 &&& 63) = p.2 := by
        simp only [witnessF29Spec, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | decide | (simp at h0Y)
      intro x hx
      rw [mem_finsetOfMask] at hx ⊢
      have hbit := congrArg (fun n => Nat.testBit n x.1) hp63
      rw [Nat.testBit_and, hx, Bool.true_and] at hbit
      exact hbit
    have h63_mem : finsetOfMask 7 63 ∈ pureTrace (familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2)))) := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · rw [h.2.2.2.2.2, List.mem_toFinset]
        exact List.mem_map_of_mem (f := fun p : ℕ × ℕ => finsetOfMask 7 p.2)
          (by simp [witnessF29Spec] : (255, 63) ∈ witnessF29Spec)
      · rw [h.2.2.2.2.1 (255, 63) (by simp [witnessF29Spec]), mem_decodeFam3_iff]
        simp only [maskOfFinset, Finset.sum_empty]
        decide
    refine Finset.Subset.antisymm ?_ (Finset.subset_biUnion_of_mem id h63_mem)
    intro x hx
    obtain ⟨Y, hY, hxY⟩ := Finset.mem_biUnion.mp hx
    exact hpt_sub Y hY hxY
  have hZmax_card : (fiber (familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2))))
      ((pureTrace (familyOfFibers (witnessF29Spec.map (fun p => (decodeFam3 p.1, finsetOfMask 7 p.2))))).biUnion id)).card = 8 := by
    rw [hZmax_eq, h.2.2.2.2.1 (255, 63) (by simp [witnessF29Spec]),
      decodeFam3_card 255 (by omega)]
    decide
  refine ⟨h.1, h.2.1.trans (by decide), fun i => ?_, htop_card, hZmax_card⟩
  rw [h.2.2.1 i]; fin_cases i <;> decide

end FranklUnionClosed
