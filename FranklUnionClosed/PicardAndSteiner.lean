/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FranklUnionClosed.Basic
public import Mathlib.Data.Nat.Choose.Sum

import Mathlib.Tactic

/-!
# Theorem 1: Picard Directed-Closure `FC` Theory, Quadratic 3-Set Separation, & Steiner Phase Transition

Pure-kernel Lean 4 formalization of Theorem 1 (`m1-report.md` §1):

1. **Theorem 1(a) — All-$k$ Picard Upper-Layer Dichotomy & Explicit Bipartite Flow:**
   For every $k \ge 2$ and $1 \le r \le k$, the upper-layer family
   $\mathcal{U}_{r, k} = \{\emptyset\} \cup \{S \subseteq [k] : |S| \ge r\}$ satisfies
   $c_{\operatorname{Mod}}(\mathcal{U}_{r, k}) \ge \frac{1}{2} \iff r \le \lfloor k / 2 \rfloor + 1$
   (`upperLayer_picard_dichotomy`), certified constructively by the closed-form rational
   Picard flow `upperLayerFlow` pairing level $s$ with level $k - s$ (refining Gao & Yu 1998
   within the directed-closure cone $\operatorname{Mod}$) and refuted strictly for
   $r \ge \lfloor k / 2 \rfloor + 2$ by the $S_k$-invariant cut `upperLayerCut`.
2. **Theorem 1(b) — All-$k$ Quadratic 3-Set Separation & Exact $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$:**
   For every $k \ge 4$ ($d = k - 1 \ge 3$), the 3-set star $\mathcal{S}_k$ of cardinality
   $\binom{k - 1}{2}$ has exact minimax value
   $c_{\operatorname{Mod}}(\mathcal{S}_k) = \frac{(d - 1) 2^d - d^2 + d}{(d - 1) 2^{d + 1} - 2 d^2 + 2 d + 1} < \frac{1}{2}$
   (`star3_hasExactModValue`, proved unconditionally for all $k \ge 4$ via dual closures
   `star3ALow`/`star3AHigh` and the closed-form upward chain Picard flow `star3Flow`,
   specializing to `10/21, 36/73, 108/217, 290/581, 726/1453, 1736/3473` at $k = 4..9$).
   Hence $\operatorname{FC}_{\operatorname{Mod}}(3, k) \ge \binom{k - 1}{2} + 1$ for all $k \ge 3$
   (`fcMod_3_quadratic_separation`), with exact $\operatorname{FC}_{\operatorname{Mod}}(3, 4) = 4$
   (`fcMod_3_4_exact`) and $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$ (`fcMod_3_5_exact`,
   combining exact $c_{\operatorname{Mod}}(b_7) = 41/83$ via primal flow + dual
   $\mathbf{1}_{\mathcal{C}_{25}} + 2 \mathbf{1}_{\mathcal{C}_{29}}$ with a conceptual
   untouched-vertex Picard flow proof covering every 8-triple subset of $[5]$).
3. **Theorem 1(c) — Sparse Steiner Triple System Phase Transition (`STS(7)` vs `STS(9)`):**
   - **Fano Plane $\operatorname{STS}(7)$ (`7` blocks, closure size `37`, `0` 4-sets):**
     exact $c_{\operatorname{Mod}}(\operatorname{STS}(7)) = 60/121 < 1/2$ (`fano_hasExactModValue`,
     121-set hyperoval-complement cut + 125-arc pure-kernel `BTree` flow) whereas
     $c_{\text{Poonen}}(\operatorname{STS}(7)) = 1/2$ (`fano_hasExactUCMValue`, `fano_isFC`,
     proved via the hyperoval-pair union-closure inequality $3 m_H \le 2 m_2$ + 123-arc
     pure-kernel `BTree` integer flow).
   - **Affine Plane $\operatorname{AG}(2, 3) = \operatorname{STS}(9)$ (`12` blocks on `512` vertices,
     closure size `197`):** exact $c_{\operatorname{Mod}}(\operatorname{AG}(2, 3)) = 1/2$
     and `IsFC` (`ag23_hasExactModValue`, `ag23_isFC`), certified by a 452-arc pure-kernel
     `BTree 9` integer Picard flow!

Generated and checked by AI systems.
-/

@[expose] public section

namespace FranklUnionClosed

open scoped BigOperators

/-! ## 1. Theorem 1(a): Exact All-$k$ Picard Upper-Layer Dichotomy & Closed-Form Flow -/

/-- The upper-layer union-closed family `U_{r, k} = {∅} ∪ {S ⊆ Fin k | r ≤ |S|}`. -/
def upperLayer (k r : ℕ) : Finset (Finset (Fin k)) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin k) => r ≤ S.card))

theorem empty_mem_upperLayer (k r : ℕ) : (∅ : Finset (Fin k)) ∈ upperLayer k r :=
  Finset.mem_insert_self _ _

theorem mem_upperLayer_iff {k r : ℕ} {S : Finset (Fin k)} :
    S ∈ upperLayer k r ↔ S = ∅ ∨ r ≤ S.card := by
  simp [upperLayer]

theorem upperLayer_isUnionClosed (k r : ℕ) : IsUnionClosed (upperLayer k r) := by
  intro A hA B hB
  rw [mem_upperLayer_iff] at hA hB ⊢
  rcases hA with rfl | hAr
  · simpa using hB
  · right
    exact le_trans hAr (Finset.card_le_card Finset.subset_union_left)

/-- Closed-form bipartite Picard flow on `Finset (Fin k)` pairing every negative-excess set
`S` (`|S| = s < k / 2`) with all supersets `T ⊇ S` of complementary size `|T| = k - s`. -/
def upperLayerFlow (k : ℕ) (S T : Finset (Fin k)) : ℚ :=
  if 2 * S.card < k ∧ S ⊆ T ∧ T.card = k - S.card then
    ((k : ℚ) - 2 * (S.card : ℚ)) / (2 * (k : ℚ) * (Nat.choose (k - S.card) S.card : ℚ))
  else 0

private theorem card_supersets_of_card {k : ℕ} (S : Finset (Fin k)) (t : ℕ) (hst : S.card ≤ t) :
    (Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T ∧ T.card = t)).card =
      Nat.choose (k - S.card) (t - S.card) := by
  have hbij : (Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T ∧ T.card = t)).card =
      ((Sᶜ).powersetCard (t - S.card)).card := by
    refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
    · intro T hT
      have hT' := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      · rw [Finset.card_sdiff_of_subset hT'.1, hT'.2]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := (Finset.mem_filter.mp hT₁).2.1
      have h2 := (Finset.mem_filter.mp hT₂).2.1
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have hdisj : Disjoint S U := by
        rw [Finset.disjoint_right]
        intro x hxU
        exact Finset.mem_compl.mp (hU.1 hxU)
      refine ⟨S ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hU.2]
        omega
      · exact Finset.union_sdiff_cancel_left hdisj
  rw [hbij, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]

private theorem card_subsets_of_card {k : ℕ} (T : Finset (Fin k)) (s : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin k) => S ⊆ T ∧ S.card = s)).card =
      Nat.choose T.card s := by
  have heq : Finset.univ.filter (fun S : Finset (Fin k) => S ⊆ T ∧ S.card = s) =
      T.powersetCard s := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [heq, Finset.card_powersetCard]

/-- **Theorem 1(a), Uniform-Weight Sufficiency ($\Leftarrow$):** For all $k \ge 2$ and
$r \le \lfloor k/2 \rfloor + 1$, the closed-form bipartite Picard flow certifies the uniform
weight bound `(1 / 2) * |A| ≤ weightedFreqSum (uniformWeight k) A` for every `A ∈ Mod(U_{r, k})`. -/
theorem upperLayer_uniform_modLowerBound_half {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k / 2 + 1)
    {A : Finset (Finset (Fin k))} (hA : IsMod (upperLayer k r) A) :
    (1 / 2 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum (uniformWeight k) A := by
  have hkpos : 0 < k := by omega
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hflow : 0 ≤ ∑ S ∈ A, (setWeight (uniformWeight k) S - 1 / 2) := by
    refine sum_excess_nonneg_of_picardFlow (fun S => setWeight (uniformWeight k) S - 1 / 2)
      (upperLayerFlow k) ?_ ?_ ?_ hA
    · intro S T
      unfold upperLayerFlow
      split_ifs with h
      · have hnum : (0 : ℚ) ≤ (k : ℚ) - 2 * (S.card : ℚ) := by
          have hnat : 2 * S.card ≤ k := le_of_lt h.1
          have hq : (2 : ℚ) * (S.card : ℚ) ≤ (k : ℚ) := by exact_mod_cast hnat
          linarith
        have hden : (0 : ℚ) ≤ 2 * (k : ℚ) * (Nat.choose (k - S.card) S.card : ℚ) := by positivity
        exact div_nonneg hnum hden
      · exact le_rfl
    · intro S T hne M hM hSM
      unfold upperLayerFlow at hne
      have hcond : 2 * S.card < k ∧ S ⊆ T ∧ T.card = k - S.card := by
        by_contra hnot
        simp [hnot] at hne
      have hT_card : r ≤ T.card := by omega
      have hT_mem : T ∈ upperLayer k r := mem_upperLayer_iff.mpr (Or.inr hT_card)
      have hu : S ∪ T = T := Finset.union_eq_right.mpr hcond.2.1
      rw [← hu]
      exact hM.2 S hSM T hT_mem
    · intro S
      rw [setWeight_uniformWeight]
      by_cases hlt : 2 * S.card < k
      · have hin0 : ∑ R : Finset (Fin k), upperLayerFlow k R S = 0 := by
          refine Finset.sum_eq_zero fun R _ => ?_
          unfold upperLayerFlow
          split_ifs with h
          · omega
          · rfl
        have hout : ∑ T : Finset (Fin k), upperLayerFlow k S T =
            ((k : ℚ) - 2 * (S.card : ℚ)) / (2 * (k : ℚ)) := by
          have hfilt : ∑ T : Finset (Fin k), upperLayerFlow k S T =
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin k) => S ⊆ T ∧ T.card = k - S.card),
                ((k : ℚ) - 2 * (S.card : ℚ)) /
                  (2 * (k : ℚ) * (Nat.choose (k - S.card) S.card : ℚ)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            unfold upperLayerFlow
            by_cases hST : S ⊆ T ∧ T.card = k - S.card
            · simp [hlt, hST]
            · simp [hST]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_supersets_of_card S (k - S.card) (by omega)]
          have hsymm : Nat.choose (k - S.card) (k - S.card - S.card) =
              Nat.choose (k - S.card) S.card :=
            Nat.choose_symm (by omega)
          rw [hsymm]
          have hch_pos : 0 < Nat.choose (k - S.card) S.card := Nat.choose_pos (by omega)
          have hch0 : (Nat.choose (k - S.card) S.card : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)
          field_simp [hk0, hch0]
        rw [hout, hin0, sub_zero]
        have heq : (S.card : ℚ) / (k : ℚ) - 1 / 2 + ((k : ℚ) - 2 * (S.card : ℚ)) / (2 * (k : ℚ)) = 0 := by
          field_simp [hk0]
          ring
        linarith
      · by_cases hgt : k < 2 * S.card
        · have hout0 : ∑ T : Finset (Fin k), upperLayerFlow k S T = 0 := by
            refine Finset.sum_eq_zero fun T _ => ?_
            unfold upperLayerFlow
            split_ifs with h
            · omega
            · rfl
          let s : ℕ := k - S.card
          have hs_lt : 2 * s < k := by omega
          have hS_le : S.card ≤ k := by simpa using Finset.card_le_univ S
          have hS_eq : S.card = k - s := by omega
          have hin : ∑ R : Finset (Fin k), upperLayerFlow k R S =
              (2 * (S.card : ℚ) - (k : ℚ)) / (2 * (k : ℚ)) := by
            have hfilt : ∑ R : Finset (Fin k), upperLayerFlow k R S =
                ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin k) => R ⊆ S ∧ R.card = s),
                  ((k : ℚ) - 2 * (s : ℚ)) /
                    (2 * (k : ℚ) * (Nat.choose (k - s) s : ℚ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun R _ => ?_
              unfold upperLayerFlow
              by_cases hRS : R ⊆ S ∧ R.card = s
              · rw [hRS.2]
                simp [hs_lt, hRS.1, hS_eq]
              · split_ifs with h
                · exfalso
                  apply hRS
                  exact ⟨h.2.1, by omega⟩
                · rfl
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_subsets_of_card S s,
              show Nat.choose S.card s = Nat.choose (k - s) s by rw [hS_eq]]
            have hch_pos : 0 < Nat.choose (k - s) s := Nat.choose_pos (by omega)
            have hch0 : (Nat.choose (k - s) s : ℚ) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.ne_of_gt hch_pos)
            have hnum_eq : (k : ℚ) - 2 * (s : ℚ) = 2 * (S.card : ℚ) - (k : ℚ) := by
              have hs_q : (s : ℚ) = (k : ℚ) - (S.card : ℚ) := by
                rw [Nat.cast_sub hS_le]
              linarith
            rw [hnum_eq]
            field_simp [hk0, hch0]
          rw [hout0, hin, add_zero]
          have heq : (S.card : ℚ) / (k : ℚ) - 1 / 2 - (2 * (S.card : ℚ) - (k : ℚ)) / (2 * (k : ℚ)) = 0 := by
            field_simp [hk0]
            ring
          linarith
        · have heq_card : 2 * S.card = k := by omega
          have hout0 : ∑ T : Finset (Fin k), upperLayerFlow k S T = 0 := by
            refine Finset.sum_eq_zero fun T _ => ?_
            unfold upperLayerFlow
            split_ifs with h
            · omega
            · rfl
          have hin0 : ∑ R : Finset (Fin k), upperLayerFlow k R S = 0 := by
            refine Finset.sum_eq_zero fun R _ => ?_
            unfold upperLayerFlow
            split_ifs with h
            · omega
            · rfl
          rw [hout0, hin0, add_zero, sub_zero]
          have hq : (2 : ℚ) * (S.card : ℚ) = (k : ℚ) := by exact_mod_cast heq_card
          have hzero : (S.card : ℚ) / (k : ℚ) - 1 / 2 = 0 := by
            field_simp [hk0]
            linarith
          linarith
  rw [Finset.sum_sub_distrib, ← weightedFreqSum_eq_sum_setWeight, Finset.sum_const,
    nsmul_eq_mul] at hflow
  linarith

/-- **Theorem 1(a), Sufficiency ($\Leftarrow$):** For all $k \ge 2$ and $r \le \lfloor k/2 \rfloor + 1$,
the closed-form bipartite Picard flow certifies $c_{\operatorname{Mod}}(\mathcal{U}_{r, k}) \ge 1/2$. -/
theorem upperLayer_modLowerBound_half {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k / 2 + 1) :
    ModLowerBound (upperLayer k r) (1 / 2) :=
  ⟨uniformWeight k, isWeightSimplex_uniformWeight (by omega),
    fun _ hA => upperLayer_uniform_modLowerBound_half hk hr hA⟩

/-- Constructive Picard-flow proof of Gao & Yu (1998) `FC` sufficiency for upper layers. -/
theorem upperLayer_isFC {k r : ℕ} (hk : 2 ≤ k) (hr : r ≤ k / 2 + 1) :
    IsFC (upperLayer k r) :=
  isFC_of_modLowerBound_half (upperLayer_modLowerBound_half hk hr)

/-- The $S_k$-invariant refuting closure `A_cut = {S | 2|S| < k ∨ r ≤ |S|}` in `Mod(U_{r, k})`. -/
def upperLayerCut (k r : ℕ) : Finset (Finset (Fin k)) :=
  Finset.univ.filter (fun S : Finset (Fin k) => 2 * S.card < k ∨ r ≤ S.card)

theorem upperLayerCut_isMod {k r : ℕ} (hrk : r ≤ k) :
    IsMod (upperLayer k r) (upperLayerCut k r) := by
  refine ⟨⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by simpa using hrk)⟩⟩,
    fun X hX Y hY => ?_⟩
  rw [mem_upperLayer_iff] at hY
  rcases hY with rfl | hYr
  · simpa using hX
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (le_trans hYr (Finset.card_le_card Finset.subset_union_right))⟩

theorem upperLayerCut_freq_symm {k r : ℕ} (i j : Fin k) :
    elementFreq (upperLayerCut k r) i = elementFreq (upperLayerCut k r) j := by
  let σ : Equiv.Perm (Fin k) := Equiv.swap i j
  have hinv : permFamily σ (upperLayerCut k r) = upperLayerCut k r := by
    ext S
    rw [mem_permFamily_iff]
    simp only [upperLayerCut, Finset.mem_filter, Finset.mem_univ, true_and, permSet_card]
  have h := elementFreq_permFamily σ (upperLayerCut k r) i
  rw [hinv] at h
  simpa [σ] using h.symm

/-- **Theorem 1(a), Necessity ($\Rightarrow$):** For $k \ge 2$ and $\lfloor k/2 \rfloor + 2 \le r \le k$,
the $S_k$-invariant cut `upperLayerCut k r` strictly refutes `ModLowerBound (upperLayer k r) (1/2)`. -/
theorem upperLayer_not_modLowerBound_half {k r : ℕ} (hk : 2 ≤ k)
    (hr : k / 2 + 2 ≤ r) (hrk : r ≤ k) :
    ¬ ModLowerBound (upperLayer k r) (1 / 2) := by
  intro ⟨w, hw, hlo⟩
  have hcut := hlo (upperLayerCut k r) (upperLayerCut_isMod hrk)
  -- Since upperLayerCut is S_k-invariant, weightedFreqSum w = (∑ S ∈ cut, |S|) / k
  have hkpos : 0 < k := by omega
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i0 : Fin k := ⟨0, hkpos⟩
  have hsum_deg : ∑ i : Fin k, elementFreq (upperLayerCut k r) i =
      k * elementFreq (upperLayerCut k r) i0 := by
    have hconst : ∀ i : Fin k, elementFreq (upperLayerCut k r) i =
        elementFreq (upperLayerCut k r) i0 := fun i => upperLayerCut_freq_symm i i0
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hw_eq : weightedFreqSum w (upperLayerCut k r) =
      (∑ S ∈ upperLayerCut k r, (S.card : ℚ)) / (k : ℚ) := by
    have hconst : ∀ i : Fin k, (elementFreq (upperLayerCut k r) i : ℚ) =
        (elementFreq (upperLayerCut k r) i0 : ℚ) := by
      intro i; exact_mod_cast upperLayerCut_freq_symm i i0
    unfold weightedFreqSum
    simp_rw [hconst, ← Finset.sum_mul, hw.2, one_mul]
    have hsum_q : (k : ℚ) * (elementFreq (upperLayerCut k r) i0 : ℚ) =
        ∑ S ∈ upperLayerCut k r, (S.card : ℚ) := by
      rw [← Nat.cast_sum, ← sum_elementFreq_eq_sum_card, hsum_deg, Nat.cast_mul]
    field_simp [hk0]
    linarith
  -- Show ∑_{S ∈ cut} (2|S| - k) < 0 via complement involution on 2^{[k]}!
  have huniv_zero : ∑ S : Finset (Fin k), ((2 * (S.card : ℤ)) - (k : ℤ)) = 0 := by
    let eCompl : Finset (Fin k) ≃ Finset (Fin k) :=
      { toFun := compl, invFun := compl, left_inv := compl_compl, right_inv := compl_compl }
    have hbij : ∑ S : Finset (Fin k), ((2 * (S.card : ℤ)) - (k : ℤ)) =
        ∑ S : Finset (Fin k), ((2 * ((Sᶜ).card : ℤ)) - (k : ℤ)) :=
      (Fintype.sum_equiv eCompl (fun S => (2 * ((Sᶜ).card : ℤ)) - (k : ℤ))
        (fun S => (2 * (S.card : ℤ)) - (k : ℤ)) (fun S => by simp [eCompl])).symm
    have hcomp : ∀ S : Finset (Fin k),
        (2 * ((Sᶜ).card : ℤ) - (k : ℤ)) = -(2 * (S.card : ℤ) - (k : ℤ)) := by
      intro S
      have hcard : S.card + (Sᶜ).card = k := by
        simp [Fintype.card_fin]
      omega
    simp_rw [hcomp, Finset.sum_neg_distrib] at hbij
    linarith
  let A_mid : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun S : Finset (Fin k) => k < 2 * S.card ∧ S.card < r)
  let A_eq : Finset (Finset (Fin k)) :=
    Finset.univ.filter (fun S : Finset (Fin k) => 2 * S.card = k)
  have hpart : (Finset.univ : Finset (Finset (Fin k))) =
      upperLayerCut k r ∪ A_mid ∪ A_eq := by
    ext S
    simp only [Finset.mem_univ, Finset.mem_union, upperLayerCut, A_mid, A_eq,
      Finset.mem_filter, true_and, true_iff]
    omega
  have hd1 : Disjoint (upperLayerCut k r) A_mid := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [upperLayerCut, A_mid, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hd2 : Disjoint (upperLayerCut k r ∪ A_mid) A_eq := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    simp only [Finset.mem_union, upperLayerCut, A_mid, A_eq, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    omega
  have hsplit_sum :
      (∑ S ∈ upperLayerCut k r, (2 * (S.card : ℤ) - (k : ℤ))) +
      (∑ S ∈ A_mid, (2 * (S.card : ℤ) - (k : ℤ))) +
      (∑ S ∈ A_eq, (2 * (S.card : ℤ) - (k : ℤ))) = 0 := by
    rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, ← hpart]
    exact huniv_zero
  have heq_zero : ∑ S ∈ A_eq, (2 * (S.card : ℤ) - (k : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun S hS => ?_
    have h2S : 2 * S.card = k := (Finset.mem_filter.mp hS).2
    omega
  have hmid_pos : 0 < ∑ S ∈ A_mid, (2 * (S.card : ℤ) - (k : ℤ)) := by
    have hmid_ne : A_mid.Nonempty := by
      have hm_le : k / 2 + 1 ≤ (Finset.univ : Finset (Fin k)).card := by
        simp [Fintype.card_fin]; omega
      obtain ⟨S0, _, hS0card⟩ := Finset.exists_subset_card_eq hm_le
      exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩⟩
    refine Finset.sum_pos (fun S hS => ?_) hmid_ne
    have hgt := (Finset.mem_filter.mp hS).2.1
    omega
  have hcut_neg : ∑ S ∈ upperLayerCut k r, (2 * (S.card : ℤ) - (k : ℤ)) < 0 := by linarith
  have hcut_q : 2 * (∑ S ∈ upperLayerCut k r, (S.card : ℚ)) <
      (k : ℚ) * ((upperLayerCut k r).card : ℚ) := by
    have hint : 2 * (∑ S ∈ upperLayerCut k r, (S.card : ℤ)) <
        (k : ℤ) * ((upperLayerCut k r).card : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hcut_neg
      linarith
    have hq : ((2 * ∑ S ∈ upperLayerCut k r, (S.card : ℤ) : ℤ) : ℚ) <
        (((k : ℤ) * ((upperLayerCut k r).card : ℤ) : ℤ) : ℚ) := by exact_mod_cast hint
    push_cast at hq
    exact hq
  rw [hw_eq] at hcut
  have hmul : (1 / 2 : ℚ) * ((upperLayerCut k r).card : ℚ) * (k : ℚ) ≤
      (∑ S ∈ upperLayerCut k r, (S.card : ℚ)) := by
    have hkpos_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hkpos
    have h1 := mul_le_mul_of_nonneg_right hcut (le_of_lt hkpos_q)
    rwa [div_mul_cancel₀ _ hk0] at h1
  linarith

/-- **Theorem 1(a) (Exact All-$k$ Picard Upper-Layer Dichotomy):**
For all $k \ge 2$ and $1 \le r \le k$,
$c_{\operatorname{Mod}}(\mathcal{U}_{r, k}) \ge \frac{1}{2} \iff r \le \lfloor k / 2 \rfloor + 1$. -/
theorem upperLayer_picard_dichotomy {k r : ℕ} (hk : 2 ≤ k) (_hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ModLowerBound (upperLayer k r) (1 / 2) ↔ r ≤ k / 2 + 1 := by
  constructor
  · intro hlo
    by_contra hgt
    exact upperLayer_not_modLowerBound_half hk (by omega) hrk hlo
  · exact upperLayer_modLowerBound_half hk

/-- Corollary of Theorem 1(a): any union-closed family containing all `⌊k/2⌋ + 1`-subsets of
`Fin k` has exact `c_Mod = 1/2` and is `FC`. -/
theorem picard_fc_of_contains_middle_layer {k : ℕ} (hk : 2 ≤ k)
    {B : Finset (Finset (Fin k))} (hUC : IsUnionClosed B) (h0 : ∅ ∈ B)
    (hmid : ∀ S : Finset (Fin k), S.card = k / 2 + 1 → S ∈ B) :
    HasExactModValue B (1 / 2) ∧ IsFC B := by
  have hsub : upperLayer k (k / 2 + 1) ⊆ B := by
    intro S hS
    rw [mem_upperLayer_iff] at hS
    rcases hS with rfl | hcard
    · exact h0
    · -- S is the union of all its (k/2 + 1)-subsets!
      let T : Finset (Finset (Fin k)) := S.powersetCard (k / 2 + 1)
      have hTsub : T ⊆ B := fun U hU => hmid U (Finset.mem_powersetCard.mp hU).2
      have hTne : T.Nonempty := by
        obtain ⟨U, hUS, hUcard⟩ := Finset.exists_subset_card_eq hcard
        exact ⟨U, Finset.mem_powersetCard.mpr ⟨hUS, hUcard⟩⟩
      have hbi : T.biUnion id = S := by
        ext x
        simp only [Finset.mem_biUnion, id_eq, T, Finset.mem_powersetCard]
        constructor
        · rintro ⟨U, ⟨hUS, _⟩, hxU⟩; exact hUS hxU
        · intro hxS
          have hcard' : k / 2 ≤ (S.erase x).card := by
            rw [Finset.card_erase_of_mem hxS]; omega
          obtain ⟨V, hVS, hVcard⟩ := Finset.exists_subset_card_eq hcard'
          have hxV : x ∉ V := fun h => (Finset.notMem_erase x S) (hVS h)
          refine ⟨insert x V, ⟨?_, ?_⟩, Finset.mem_insert_self x V⟩
          · intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyV
            · exact hxS
            · exact (Finset.mem_erase.mp (hVS hyV)).2
          · rw [Finset.card_insert_of_notMem hxV, hVcard]
      rw [← hbi]
      exact biUnion_subset_mem_of_isUnionClosed hUC T hTsub hTne
  have hlo : ModLowerBound B (1 / 2) := (upperLayer_modLowerBound_half hk le_rfl).mono hsub
  exact ⟨⟨hlo, modUpperBound_half B⟩, isFC_of_modLowerBound_half hlo⟩

/-! ## 2. Theorem 1(b): All-$k$ Quadratic 3-Set Separation & Exact $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$ -/

/-- The 3-set star `S_{d+1} = {T ∈ C([d+1], 3) : 0 ∈ T}` of cardinality `C(d, 2)` on `Fin (d + 1)`. -/
def star3 (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  Finset.univ.filter (fun T : Finset (Fin (d + 1)) => T.card = 3 ∧ (0 : Fin (d + 1)) ∈ T)

/-- Union-closure (with `∅`) of the 3-set star `star3 d`: `{∅} ∪ {S : 0 ∈ S ∧ 3 ≤ |S|}`. -/
def star3Closure (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ 3 ≤ S.card))

theorem star3_card (d : ℕ) : (star3 d).card = Nat.choose d 2 := by
  have hbij : (star3 d).card = ((Finset.univ.erase (0 : Fin (d + 1))).powersetCard 2).card := by
    refine Finset.card_bij (fun T _ => T.erase 0) ?_ ?_ ?_
    · intro T hT
      have hT' := (Finset.mem_filter.mp hT).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
      rw [Finset.card_erase_of_mem hT'.2, hT'.1]
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := (Finset.mem_filter.mp hT₁).2.2
      have h2 := (Finset.mem_filter.mp hT₂).2.2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have h0U : (0 : Fin (d + 1)) ∉ U := fun h => (Finset.notMem_erase 0 Finset.univ) (hU.1 h)
      refine ⟨insert 0 U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert h0U⟩
      rw [Finset.card_insert_of_notMem h0U, hU.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  simp

theorem star3_subset_star3Closure (d : ℕ) : star3 d ⊆ star3Closure d := by
  intro T hT
  have hT' := (Finset.mem_filter.mp hT).2
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'.2, by omega⟩)

theorem star3Closure_isUnionClosed (d : ℕ) : IsUnionClosed (star3Closure d) := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · simpa using hB
  · have hA'' := (Finset.mem_filter.mp hA').2
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_union_left B hA''.1, le_trans hA''.2 (Finset.card_le_card Finset.subset_union_left)⟩)

theorem star3Closure_generated (d : ℕ) (F : Finset (Finset (Fin (d + 1))))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : star3 d ⊆ F) :
    star3Closure d ⊆ F := by
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS'
  · exact h0
  · have ⟨h0S, hcard⟩ := (Finset.mem_filter.mp hS').2
    let T : Finset (Finset (Fin (d + 1))) :=
      S.powerset.filter (fun U => U.card = 3 ∧ (0 : Fin (d + 1)) ∈ U)
    have hTsub : T ⊆ F := fun U hU =>
      hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2⟩)
    have hcard_er : 2 ≤ (S.erase 0).card := by rw [Finset.card_erase_of_mem h0S]; omega
    have hTne : T.Nonempty := by
      obtain ⟨V, hVS, hVcard⟩ := Finset.exists_subset_card_eq hcard_er
      have h0V : (0 : Fin (d + 1)) ∉ V := fun h => (Finset.notMem_erase 0 S) (hVS h)
      refine ⟨insert 0 V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_,
        Finset.mem_insert_self _ _⟩⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxV
        · exact h0S
        · exact (Finset.mem_erase.mp (hVS hxV)).2
      · rw [Finset.card_insert_of_notMem h0V, hVcard]
    have hbi : T.biUnion id = S := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, T, Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨U, ⟨hUS, _, _⟩, hxU⟩; exact hUS hxU
      · intro hxS
        by_cases hx0 : x = 0
        · subst hx0
          obtain ⟨U, hUT⟩ := hTne
          have hU' := Finset.mem_filter.mp hUT
          exact ⟨U, ⟨Finset.mem_powerset.mp hU'.1, hU'.2⟩, hU'.2.2⟩
        · have hcard2 : 1 ≤ ((S.erase 0).erase x).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx0, hxS⟩)]
            omega
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard2
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hy0 : y ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
          have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
          let U : Finset (Fin (d + 1)) := {0, x, y}
          have hUcard : U.card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hyx)]
            simp [Ne.symm hx0, Ne.symm hy0]
          refine ⟨U, ⟨?_, hUcard, by simp [U]⟩, by simp [U]⟩
          intro z hz
          simp only [U, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
    rw [← hbi]
    exact biUnion_subset_mem_of_isUnionClosed hUC T hTsub hTne

/-- Exact numerator `(d - 1) 2^d - d^2 + d` of `c_Mod(S_{d+1})`. -/
def star3Num (d : ℕ) : ℚ :=
  ((d : ℚ) - 1) * (2 : ℚ) ^ d - (d : ℚ) ^ 2 + (d : ℚ)

/-- Exact denominator `(d - 1) 2^{d+1} - 2d^2 + 2d + 1` of `c_Mod(S_{d+1})`. -/
def star3Denom (d : ℕ) : ℚ :=
  ((d : ℚ) - 1) * (2 : ℚ) ^ (d + 1) - 2 * (d : ℚ) ^ 2 + 2 * (d : ℚ) + 1

/-- Exact minimax Picard value `c^*(d + 1) = c_Mod(S_{d+1})`. -/
def cStar (d : ℕ) : ℚ :=
  star3Num d / star3Denom d

theorem two_pow_gt_sq_sub {d : ℕ} (hd : 3 ≤ d) : d ^ 2 < 2 ^ d + d := by
  have hge : ∀ n : ℕ, 3 ≤ n → 2 * n ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ r hr ihr =>
      rw [pow_succ']
      linarith
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
    have hlin : 2 * m + 1 ≤ 2 ^ m + 1 := by
      have := hge m hm
      omega
    nlinarith

theorem star3Denom_pos {d : ℕ} (hd : 3 ≤ d) : 0 < star3Denom d := by
  unfold star3Denom
  have hgt : (d : ℚ) ^ 2 < (2 : ℚ) ^ d + (d : ℚ) := by
    have := two_pow_gt_sq_sub hd
    exact_mod_cast this
  have hd3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hpow : (2 : ℚ) ^ (d + 1) = 2 * (2 : ℚ) ^ d := by rw [pow_succ']
  rw [hpow]
  nlinarith

theorem cStar_lt_half {d : ℕ} (hd : 3 ≤ d) : cStar d < 1 / 2 := by
  unfold cStar
  have hD : 0 < star3Denom d := star3Denom_pos hd
  rw [div_lt_div_iff₀ hD (by norm_num : (0 : ℚ) < 2)]
  unfold star3Num star3Denom
  rw [pow_succ']
  ring_nf
  linarith

/-- Dual witness closure `A_low` for the 3-set star `S_{d+1}`. -/
def star3ALow (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  Finset.univ.filter (fun S : Finset (Fin (d + 1)) =>
    ((0 : Fin (d + 1)) ∉ S ∧ S.card ≤ d - 2) ∨
    S = {0} ∨
    ((0 : Fin (d + 1)) ∈ S ∧ 3 ≤ S.card))

/-- Dual witness closure `A_high` for the 3-set star `S_{d+1}`. -/
def star3AHigh (d : ℕ) : Finset (Finset (Fin (d + 1))) :=
  Finset.univ.filter (fun S : Finset (Fin (d + 1)) =>
    ((0 : Fin (d + 1)) ∉ S ∧ S.card ≤ d - 1) ∨
    S = {0} ∨
    ((0 : Fin (d + 1)) ∈ S ∧ 3 ≤ S.card))

theorem star3ALow_isMod {d : ℕ} : IsMod (star3Closure d) (star3ALow d) := by
  refine ⟨⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl rfl)⟩⟩,
    fun X hX Y hY => ?_⟩
  rcases Finset.mem_insert.mp hY with rfl | hY'
  · simpa using hX
  · have ⟨h0Y, hcardY⟩ := (Finset.mem_filter.mp hY').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr
      ⟨Finset.mem_union_right X h0Y, le_trans hcardY (Finset.card_le_card Finset.subset_union_right)⟩)⟩

theorem star3AHigh_isMod {d : ℕ} : IsMod (star3Closure d) (star3AHigh d) := by
  refine ⟨⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl rfl)⟩⟩,
    fun X hX Y hY => ?_⟩
  rcases Finset.mem_insert.mp hY with rfl | hY'
  · simpa using hX
  · have ⟨h0Y, hcardY⟩ := (Finset.mem_filter.mp hY').2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr
      ⟨Finset.mem_union_right X h0Y, le_trans hcardY (Finset.card_le_card Finset.subset_union_right)⟩)⟩

private theorem card_filter_zero_not_mem_card {d : ℕ} (m : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∉ S ∧ S.card = m)).card =
      Nat.choose d m := by
  have heq : Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∉ S ∧ S.card = m) =
      (Finset.univ.erase (0 : Fin (d + 1))).powersetCard m := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨h0, hc⟩
      exact ⟨fun x hx hx0 => h0 (hx0 ▸ hx), hc⟩
    · rintro ⟨hsub, hc⟩
      exact ⟨fun h0 => hsub h0 rfl, hc⟩
  rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  simp

private theorem card_filter_zero_mem_card {d : ℕ} (m : ℕ) :
    (Finset.univ.filter (fun S : Finset (Fin (d + 1)) =>
      (0 : Fin (d + 1)) ∈ S ∧ S.card = m + 1)).card = Nat.choose d m := by
  have hbij : (Finset.univ.filter (fun S : Finset (Fin (d + 1)) =>
      (0 : Fin (d + 1)) ∈ S ∧ S.card = m + 1)).card =
      ((Finset.univ.erase (0 : Fin (d + 1))).powersetCard m).card := by
    refine Finset.card_bij (fun S _ => S.erase 0) ?_ ?_ ?_
    · intro S hS
      have hS' := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩, ?_⟩
      rw [Finset.card_erase_of_mem hS'.1, hS'.2]; simp
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2.1
      have h2 := (Finset.mem_filter.mp hS₂).2.1
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      have h0U : (0 : Fin (d + 1)) ∉ U := fun h => (Finset.notMem_erase 0 Finset.univ) (hU.1 h)
      refine ⟨insert 0 U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩,
        Finset.erase_insert h0U⟩
      rw [Finset.card_insert_of_notMem h0U, hU.2]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]
  simp

private theorem card_star3ALow_compl {d : ℕ} (hd : 3 ≤ d) :
    ((star3ALow d)ᶜ).card = 2 * d + 1 := by
  let C1 := Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∉ S ∧ S.card = d)
  let C2 := Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∉ S ∧ S.card = d - 1)
  let C3 := Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ S.card = 2)
  have heq : (star3ALow d)ᶜ = C1 ∪ C2 ∪ C3 := by
    ext S
    simp only [Finset.mem_compl, star3ALow, C1, C2, C3, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h0 : (0 : Fin (d + 1)) ∈ S
    · have hle : S.card ≤ d + 1 := by simpa using Finset.card_le_univ S
      have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hsing : S = {0} ↔ S.card = 1 := by
        constructor
        · rintro rfl; simp
        · intro hc
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
          have : (0 : Fin (d + 1)) = a := by simpa [ha] using h0
          rw [ha, this]
      simp only [h0, not_true_eq_false, false_and, false_or, true_and, hsing]
      omega
    · have hle : S.card ≤ d := by
        have hsub : S ⊆ Finset.univ.erase (0 : Fin (d + 1)) := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hx0 => h0 (hx0 ▸ hx), Finset.mem_univ x⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        simpa using hc
      have hne0 : S ≠ {0} := fun h => h0 (by simp [h])
      simp only [h0, not_false_eq_true, true_and, hne0, false_and, or_false]
      omega
  have hd12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [C1, C2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint (C1 ∪ C2) C3 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [Finset.mem_union, C1, C2, C3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact h0 h2.1
  rw [heq, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12]
  have h1 : C1.card = 1 := by
    simpa [C1] using card_filter_zero_not_mem_card (d := d) d
  have h2 : C2.card = d := by
    rw [show C2.card = Nat.choose d (d - 1) from card_filter_zero_not_mem_card (d := d) (d - 1)]
    rw [Nat.choose_symm (by omega : 1 ≤ d), Nat.choose_one_right]
  have h3 : C3.card = d := by
    simpa [C3] using card_filter_zero_mem_card (d := d) 1
  omega

private theorem card_star3AHigh_compl {d : ℕ} (hd : 3 ≤ d) :
    ((star3AHigh d)ᶜ).card = d + 1 := by
  let C1 := Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∉ S ∧ S.card = d)
  let C3 := Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ S.card = 2)
  have heq : (star3AHigh d)ᶜ = C1 ∪ C3 := by
    ext S
    simp only [Finset.mem_compl, star3AHigh, C1, C3, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases h0 : (0 : Fin (d + 1)) ∈ S
    · have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      have hsing : S = {0} ↔ S.card = 1 := by
        constructor
        · rintro rfl; simp
        · intro hc
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
          have : (0 : Fin (d + 1)) = a := by simpa [ha] using h0
          rw [ha, this]
      simp only [h0, not_true_eq_false, false_and, false_or, true_and, hsing]
      omega
    · have hle : S.card ≤ d := by
        have hsub : S ⊆ Finset.univ.erase (0 : Fin (d + 1)) := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hx0 => h0 (hx0 ▸ hx), Finset.mem_univ x⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc
        simpa using hc
      have hne0 : S ≠ {0} := fun h => h0 (by simp [h])
      simp only [h0, not_false_eq_true, true_and, hne0, false_and, or_false]
      omega
  have hd13 : Disjoint C1 C3 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [C1, C3, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact h1.1 h2.1
  rw [heq, Finset.card_union_of_disjoint hd13]
  have h1 : C1.card = 1 := by simpa [C1] using card_filter_zero_not_mem_card (d := d) d
  have h3 : C3.card = d := by simpa [C3] using card_filter_zero_mem_card (d := d) 1
  omega

theorem star3ALow_card {d : ℕ} (hd : 3 ≤ d) :
    (star3ALow d).card = 2 ^ (d + 1) - 2 * d - 1 := by
  have htot := Finset.card_add_card_compl (star3ALow d)
  rw [card_star3ALow_compl hd, Fintype.card_finset, Fintype.card_fin] at htot
  omega

theorem star3AHigh_card {d : ℕ} (hd : 3 ≤ d) :
    (star3AHigh d).card = 2 ^ (d + 1) - d - 1 := by
  have htot := Finset.card_add_card_compl (star3AHigh d)
  rw [card_star3AHigh_compl hd, Fintype.card_finset, Fintype.card_fin] at htot
  omega

private theorem elementFreq_compl_add {k : ℕ} (A : Finset (Finset (Fin k))) (i : Fin k) :
    elementFreq A i + elementFreq Aᶜ i = 2 ^ (k - 1) := by
  unfold elementFreq
  rw [← Finset.card_union_of_disjoint, ← Finset.filter_union, Finset.union_compl]
  · exact elementFreq_univ i
  · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_right

theorem star3ALow_freq_apex {d : ℕ} (_hd : 3 ≤ d) :
    elementFreq (star3ALow d) 0 = 2 ^ d - d := by
  have htot := elementFreq_compl_add (star3ALow d) 0
  have hcompl : elementFreq (star3ALow d)ᶜ 0 = d := by
    have heq : (star3ALow d)ᶜ.filter (fun S => (0 : Fin (d + 1)) ∈ S) =
        Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ S.card = 2) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_compl, star3ALow, Finset.mem_univ, true_and]
      by_cases h0 : (0 : Fin (d + 1)) ∈ S
      · have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
        have hsing : S = {0} ↔ S.card = 1 := by
          constructor
          · rintro rfl; simp
          · intro hc
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
            have : (0 : Fin (d + 1)) = a := by simpa [ha] using h0
            rw [ha, this]
        simp only [h0, not_true_eq_false, false_and, false_or, true_and, hsing, and_true]
        omega
      · simp [h0]
    unfold elementFreq
    rw [heq]
    simpa using card_filter_zero_mem_card (d := d) 1
  simp only [Nat.add_sub_cancel] at htot
  omega

theorem star3AHigh_freq_apex {d : ℕ} (_hd : 3 ≤ d) :
    elementFreq (star3AHigh d) 0 = 2 ^ d - d := by
  have htot := elementFreq_compl_add (star3AHigh d) 0
  have hcompl : elementFreq (star3AHigh d)ᶜ 0 = d := by
    have heq : (star3AHigh d)ᶜ.filter (fun S => (0 : Fin (d + 1)) ∈ S) =
        Finset.univ.filter (fun S : Finset (Fin (d + 1)) => (0 : Fin (d + 1)) ∈ S ∧ S.card = 2) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_compl, star3AHigh, Finset.mem_univ, true_and]
      by_cases h0 : (0 : Fin (d + 1)) ∈ S
      · have hge : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
        have hsing : S = {0} ↔ S.card = 1 := by
          constructor
          · rintro rfl; simp
          · intro hc
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc
            have : (0 : Fin (d + 1)) = a := by simpa [ha] using h0
            rw [ha, this]
        simp only [h0, not_true_eq_false, false_and, false_or, true_and, hsing, and_true]
        omega
      · simp [h0]
    unfold elementFreq
    rw [heq]
    simpa using card_filter_zero_mem_card (d := d) 1
  simp only [Nat.add_sub_cancel] at htot
  omega

theorem star3ALow_freq_leaf {d : ℕ} (hd : 3 ≤ d) {j : Fin (d + 1)} (hj : j ≠ 0) :
    elementFreq (star3ALow d) j = 2 ^ d - d - 1 := by
  have htot := elementFreq_compl_add (star3ALow d) j
  let L : Finset (Fin (d + 1)) := Finset.univ.erase 0
  let B1 : Finset (Finset (Fin (d + 1))) := {L}
  let B2 : Finset (Finset (Fin (d + 1))) := (L.erase j).image (fun l => L.erase l)
  let B3 : Finset (Finset (Fin (d + 1))) := {{0, j}}
  have hcompl : (star3ALow d)ᶜ.filter (fun S => j ∈ S) = B1 ∪ B2 ∪ B3 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_compl, star3ALow, Finset.mem_univ, true_and,
      Finset.mem_union, B1, B2, B3, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hnot, hjS⟩
      by_cases h0 : (0 : Fin (d + 1)) ∈ S
      · right
        have hcard2 : S.card = 2 := by
          have hge2 : 2 ≤ S.card := by
            have hsub : ({0, j} : Finset (Fin (d + 1))) ⊆ S := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact h0
              · rw [Finset.mem_singleton.mp hx']; exact hjS
            simpa [Finset.card_pair hj.symm] using Finset.card_le_card hsub
          by_contra hne2
          exact hnot (Or.inr (Or.inr ⟨h0, by omega⟩))
        have hsub : ({0, j} : Finset (Fin (d + 1))) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · rw [Finset.mem_singleton.mp hx']; exact hjS
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hj.symm]; omega)).symm
      · left
        have hSL : S ⊆ L := fun x hx => Finset.mem_erase.mpr ⟨fun hx0 => h0 (hx0 ▸ hx), Finset.mem_univ _⟩
        have hLcard : L.card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
        have hSle : S.card ≤ d := le_trans (Finset.card_le_card hSL) (le_of_eq hLcard)
        have hSge : d - 1 ≤ S.card := by
          by_contra hlt
          exact hnot (Or.inl ⟨h0, by omega⟩)
        by_cases hSd : S.card = d
        · left
          exact Finset.eq_of_subset_of_card_le hSL (by omega)
        · right
          have hSd1 : S.card = d - 1 := by omega
          have hsdiff : (L \ S).card = 1 := by rw [Finset.card_sdiff_of_subset hSL, hLcard, hSd1]; omega
          obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hsdiff
          have hlL : l ∈ L := (Finset.mem_sdiff.mp (hl ▸ Finset.mem_singleton_self l)).1
          have hlS : l ∉ S := (Finset.mem_sdiff.mp (hl ▸ Finset.mem_singleton_self l)).2
          have hlj : l ≠ j := fun h => hlS (h ▸ hjS)
          refine ⟨l, Finset.mem_erase.mpr ⟨hlj, hlL⟩, ?_⟩
          ext x
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hxl, hxL⟩
            by_contra hxS
            have : x ∈ L \ S := Finset.mem_sdiff.mpr ⟨hxL, hxS⟩
            rw [hl, Finset.mem_singleton] at this
            exact hxl this
          · intro hxS
            exact ⟨fun hxl => hlS (hxl ▸ hxS), hSL hxS⟩
    · rintro ((rfl | ⟨l, hl, rfl⟩) | rfl)
      · refine ⟨?_, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
        have hL0 : (0 : Fin (d + 1)) ∉ L := Finset.notMem_erase _ _
        have hLcard : L.card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
        have hLne : L ≠ {0} := fun h => hL0 (by simp [h])
        simp only [hL0, not_false_eq_true, true_and, hLne, false_and, or_false]
        omega
      · have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hlL : l ∈ L := (Finset.mem_erase.mp hl).2
        have h0not : (0 : Fin (d + 1)) ∉ L.erase l := fun h =>
          (Finset.notMem_erase 0 Finset.univ) (Finset.mem_erase.mp h).2
        have hcard : (L.erase l).card = d - 1 := by
          rw [Finset.card_erase_of_mem hlL, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
          simp
        refine ⟨?_, Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩⟩
        have hne0 : L.erase l ≠ {0} := fun h => h0not (by simp [h])
        simp only [h0not, not_false_eq_true, true_and, hne0, false_and, or_false]
        omega
      · refine ⟨?_, by simp⟩
        have h0in : (0 : Fin (d + 1)) ∈ ({0, j} : Finset (Fin (d + 1))) := by simp
        have hne0 : ({0, j} : Finset (Fin (d + 1))) ≠ {0} := by
          intro h
          have : j ∈ ({0} : Finset (Fin (d + 1))) := h ▸ by simp
          exact hj (Finset.mem_singleton.mp this)
        have hcard2 : ({0, j} : Finset (Fin (d + 1))).card = 2 := Finset.card_pair hj.symm
        simp [h0in, hne0, hcard2]
  have hB1 : B1.card = 1 := Finset.card_singleton _
  have hB2 : B2.card = d - 1 := by
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      simp
    · intro l₁ hl₁ l₂ hl₂ heq
      dsimp only at heq
      by_contra hne
      have : l₁ ∈ L.erase l₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp hl₁).2⟩
      rw [← heq] at this
      exact (Finset.notMem_erase l₁ L) this
  have hB3 : B3.card = 1 := Finset.card_singleton _
  have hd12 : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    rw [Finset.mem_singleton.mp h1] at h2
    obtain ⟨l, hl, hle⟩ := Finset.mem_image.mp h2
    have : l ∈ L.erase l := hle.symm ▸ (Finset.mem_erase.mp hl).2
    exact (Finset.notMem_erase l L) this
  have hd123 : Disjoint (B1 ∪ B2) B3 := by
    rw [Finset.disjoint_right]
    intro S h3 h12
    rw [Finset.mem_singleton.mp h3] at h12
    have h0in : (0 : Fin (d + 1)) ∈ ({0, j} : Finset (Fin (d + 1))) := by simp
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rw [Finset.mem_singleton.mp h1] at h0in
      exact (Finset.notMem_erase 0 Finset.univ) h0in
    · obtain ⟨l, _, hle⟩ := Finset.mem_image.mp h2
      rw [← hle] at h0in
      exact (Finset.notMem_erase 0 Finset.univ) (Finset.mem_erase.mp h0in).2
  have hfreq_compl : elementFreq (star3ALow d)ᶜ j = d + 1 := by
    unfold elementFreq
    rw [hcompl, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hB1, hB2, hB3]
    omega
  simp only [Nat.add_sub_cancel] at htot
  omega

theorem star3AHigh_freq_leaf {d : ℕ} (hd : 3 ≤ d) {j : Fin (d + 1)} (hj : j ≠ 0) :
    elementFreq (star3AHigh d) j = 2 ^ d - 2 := by
  have htot := elementFreq_compl_add (star3AHigh d) j
  let L : Finset (Fin (d + 1)) := Finset.univ.erase 0
  have hcompl : (star3AHigh d)ᶜ.filter (fun S => j ∈ S) = {L, {0, j}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_compl, star3AHigh, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hnot, hjS⟩
      by_cases h0 : (0 : Fin (d + 1)) ∈ S
      · right
        have hsub : ({0, j} : Finset (Fin (d + 1))) ⊆ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h0
          · rw [Finset.mem_singleton.mp hx']; exact hjS
        have hcard2 : S.card = 2 := by
          have hge2 : 2 ≤ S.card := by
            simpa [Finset.card_pair hj.symm] using Finset.card_le_card hsub
          by_contra hne2
          exact hnot (Or.inr (Or.inr ⟨h0, by omega⟩))
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hj.symm]; omega)).symm
      · left
        have hSL : S ⊆ L := fun x hx => Finset.mem_erase.mpr ⟨fun hx0 => h0 (hx0 ▸ hx), Finset.mem_univ _⟩
        have hLcard : L.card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
        have hSd : S.card = d := by
          have hle : S.card ≤ d := le_trans (Finset.card_le_card hSL) (le_of_eq hLcard)
          by_contra hne
          exact hnot (Or.inl ⟨h0, by omega⟩)
        exact Finset.eq_of_subset_of_card_le hSL (by omega)
    · rintro (rfl | rfl)
      · refine ⟨?_, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
        have hL0 : (0 : Fin (d + 1)) ∉ L := Finset.notMem_erase _ _
        have hLcard : L.card = d := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
        have hLne : L ≠ {0} := fun h => hL0 (by simp [h])
        simp only [hL0, not_false_eq_true, true_and, hLne, false_and, or_false]
        omega
      · refine ⟨?_, by simp⟩
        have h0in : (0 : Fin (d + 1)) ∈ ({0, j} : Finset (Fin (d + 1))) := by simp
        have hne0 : ({0, j} : Finset (Fin (d + 1))) ≠ {0} := by
          intro h
          have : j ∈ ({0} : Finset (Fin (d + 1))) := h ▸ by simp
          exact hj (Finset.mem_singleton.mp this)
        have hcard2 : ({0, j} : Finset (Fin (d + 1))).card = 2 := Finset.card_pair hj.symm
        simp [h0in, hne0, hcard2]
  have hLne : L ≠ {0, j} := by
    intro h
    have : (0 : Fin (d + 1)) ∈ L := h ▸ by simp
    exact (Finset.notMem_erase 0 Finset.univ) this
  have hfreq_compl : elementFreq (star3AHigh d)ᶜ j = 2 := by
    unfold elementFreq
    rw [hcompl, Finset.card_pair hLne]
  simp only [Nat.add_sub_cancel] at htot
  omega

/-- **Theorem 1(b), Dual Upper Bound (`∀ k ≥ 4`):**
For every $d = k - 1 \ge 3$, the 2-closure combination `(d - 2) * 1_{A_low} + 1_{A_high}` proves
$c_{\operatorname{Mod}}(\mathcal{S}_{d + 1}) \le c^*(d + 1) < 1/2$. -/
theorem star3_modUpperBound {d : ℕ} (hd : 3 ≤ d) :
    ModUpperBound (star3Closure d) (cStar d) := by
  let M : Fin 2 → Finset (Finset (Fin (d + 1))) := fun r =>
    if r = 0 then star3ALow d else star3AHigh d
  let lam : Fin 2 → ℕ := fun r => if r = 0 then d - 2 else 1
  refine modUpperBound_of_farkas Finset.univ M lam ?_ ⟨1, Finset.mem_univ _, by simp [lam]⟩ ?_
  · intro r _ _
    fin_cases r
    · exact star3ALow_isMod
    · exact star3AHigh_isMod
  · intro i
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [M, lam, ↓reduceIte, h10, one_mul, Nat.cast_one]
    have h2d_le : 2 * d + 1 ≤ 2 ^ (d + 1) := by
      have hsq := two_pow_gt_sq_sub hd
      rw [pow_succ']; nlinarith
    have hd_le_2d : d + 1 ≤ 2 ^ d := by
      have hsq := two_pow_gt_sq_sub hd; nlinarith
    have hd_ge2 : 2 ≤ d := by omega
    have hlow_c : ((star3ALow d).card : ℚ) = (2 : ℚ) ^ (d + 1) - 2 * (d : ℚ) - 1 := by
      rw [star3ALow_card hd]
      have h1 : 2 * d + 1 ≤ 2 ^ (d + 1) := h2d_le
      have hnat : (2 ^ (d + 1) - 2 * d - 1) + (2 * d + 1) = 2 ^ (d + 1) := by omega
      have hq : ((2 ^ (d + 1) - 2 * d - 1 : ℕ) : ℚ) + ((2 * d + 1 : ℕ) : ℚ) =
          ((2 ^ (d + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq; linarith
    have hhigh_c : ((star3AHigh d).card : ℚ) = (2 : ℚ) ^ (d + 1) - (d : ℚ) - 1 := by
      rw [star3AHigh_card hd]
      have hnat : (2 ^ (d + 1) - d - 1) + (d + 1) = 2 ^ (d + 1) := by omega
      have hq : ((2 ^ (d + 1) - d - 1 : ℕ) : ℚ) + ((d + 1 : ℕ) : ℚ) =
          ((2 ^ (d + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq; linarith
    have hdm2 : ((d - 2 : ℕ) : ℚ) = (d : ℚ) - 2 := by rw [Nat.cast_sub hd_ge2]; norm_num
    have htot_eq : ((d - 2 : ℕ) : ℚ) * ((star3ALow d).card : ℚ) + ((star3AHigh d).card : ℚ) =
        star3Denom d := by
      rw [hdm2, hlow_c, hhigh_c, star3Denom]; ring
    rw [htot_eq, cStar, div_mul_cancel₀ _ (ne_of_gt (star3Denom_pos hd))]
    by_cases hi0 : i = 0
    · subst hi0
      have hfl : (elementFreq (star3ALow d) 0 : ℚ) = (2 : ℚ) ^ d - (d : ℚ) := by
        rw [star3ALow_freq_apex hd]
        have hnat : (2 ^ d - d) + d = 2 ^ d := by omega
        have hq : ((2 ^ d - d : ℕ) : ℚ) + (d : ℚ) = ((2 ^ d : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hq; linarith
      have hfh : (elementFreq (star3AHigh d) 0 : ℚ) = (2 : ℚ) ^ d - (d : ℚ) := by
        rw [star3AHigh_freq_apex hd]
        have hnat : (2 ^ d - d) + d = 2 ^ d := by omega
        have hq : ((2 ^ d - d : ℕ) : ℚ) + (d : ℚ) = ((2 ^ d : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hq; linarith
      rw [hdm2, hfl, hfh, star3Num]
      linarith
    · have hfl : (elementFreq (star3ALow d) i : ℚ) = (2 : ℚ) ^ d - (d : ℚ) - 1 := by
        rw [star3ALow_freq_leaf hd hi0]
        have hnat : (2 ^ d - d - 1) + (d + 1) = 2 ^ d := by omega
        have hq : ((2 ^ d - d - 1 : ℕ) : ℚ) + ((d + 1 : ℕ) : ℚ) = ((2 ^ d : ℕ) : ℚ) := by
          exact_mod_cast hnat
        push_cast at hq; linarith
      have hfh : (elementFreq (star3AHigh d) i : ℚ) = (2 : ℚ) ^ d - 2 := by
        rw [star3AHigh_freq_leaf hd hi0]
        have hnat : (2 ^ d - 2) + 2 = 2 ^ d := by omega
        have hq : ((2 ^ d - 2 : ℕ) : ℚ) + 2 = ((2 ^ d : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast at hq; linarith
      rw [hdm2, hfl, hfh, star3Num]
      linarith

/-- Optimal leaf weight `w_leaf^*(d + 1) = (2^d - d) / D` for the 3-set star `S_{d+1}`. -/
def star3LeafWeight (d : ℕ) : ℚ :=
  ((2 : ℚ) ^ d - (d : ℚ)) / star3Denom d

/-- Optimal apex weight `w_0^*(d + 1) = 1 - d * w_leaf^*` for the 3-set star `S_{d+1}`. -/
def star3ApexWeight (d : ℕ) : ℚ :=
  1 - (d : ℚ) * star3LeafWeight d

/-- Optimal weight vector `w^*(d + 1)` on `Fin (d + 1)` achieving `c_Mod(S_{d+1}) = c^*(d + 1)`. -/
def star3Weight (d : ℕ) : Fin (d + 1) → ℚ :=
  fun i => if i = 0 then star3ApexWeight d else star3LeafWeight d

theorem isWeightSimplex_star3Weight {d : ℕ} (hd : 3 ≤ d) :
    IsWeightSimplex (star3Weight d) := by
  have hD : 0 < star3Denom d := star3Denom_pos hd
  have hsq : (d : ℚ) ^ 2 < (2 : ℚ) ^ d + (d : ℚ) := by exact_mod_cast two_pow_gt_sq_sub hd
  have hd3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hwl_nonneg : 0 ≤ star3LeafWeight d := by
    unfold star3LeafWeight
    exact div_nonneg (by nlinarith) (le_of_lt hD)
  have hw0_nonneg : 0 ≤ star3ApexWeight d := by
    unfold star3ApexWeight star3LeafWeight
    rw [sub_nonneg, mul_div_assoc', div_le_iff₀ hD]
    unfold star3Denom
    rw [pow_succ']
    have hmul : (1 : ℚ) * (2 : ℚ) ^ d ≤ ((d : ℚ) - 2) * (2 : ℚ) ^ d :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  refine ⟨fun i => by unfold star3Weight; split_ifs; exacts [hw0_nonneg, hwl_nonneg], ?_⟩
  rw [Fin.sum_univ_succ]
  simp only [star3Weight, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, star3ApexWeight]
  ring

/-- Closed-form upward chain Picard flow surplus `R(d, t)` pushed from layer `(1, t)` to
`(1, t + 1)` in the exact all-$k$ Picard flow proof of `c_Mod(S_{d+1}) = c^*(d + 1)`. -/
def star3ChainResidual (d t : ℕ) : ℚ :=
  (((t + 1) * Nat.choose d (t + 1) : ℚ) - 1) * star3LeafWeight d +
    (∑ j ∈ Finset.Icc (t + 1) d, (Nat.choose d j : ℚ)) / star3Denom d

/-- Exact closed-form Picard flow certifying `c_Mod(S_{d+1}) ≥ c^*(d + 1)` for ALL `d ≥ 3`. -/
def star3Flow (d : ℕ) (S T : Finset (Fin (d + 1))) : ℚ :=
  let wl := star3LeafWeight d
  let invD := 1 / star3Denom d
  if S = ∅ ∧ (0 : Fin (d + 1)) ∈ T ∧ T.card = 3 then
    (((d : ℚ) - 1) * wl) / (Nat.choose d 2 : ℚ)
  else if S = {0} ∧ (0 : Fin (d + 1)) ∈ T ∧ T.card = 3 then
    (wl - invD) / (Nat.choose d 2 : ℚ)
  else if (0 : Fin (d + 1)) ∉ S ∧ S.card = 1 ∧ (0 : Fin (d + 1)) ∈ T ∧ S ⊆ T ∧ T.card = 3 then
    (((d : ℚ) - 2) * wl) / ((d : ℚ) - 1)
  else if (0 : Fin (d + 1)) ∉ S ∧ 2 ≤ S.card ∧ S.card ≤ d - 2 ∧ T = insert 0 S then
    ((d : ℚ) - 1 - (S.card : ℚ)) * wl
  else if (0 : Fin (d + 1)) ∈ S ∧ 3 ≤ S.card ∧ S.card ≤ d ∧ S ⊆ T ∧ T.card = S.card + 1 then
    star3ChainResidual d (S.card - 1) /
      ((Nat.choose d (S.card - 1) : ℚ) * ((d : ℚ) - ((S.card - 1 : ℕ) : ℚ)))
  else 0

private theorem star3Weight_relations {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℚ) - 1) * star3LeafWeight d = cStar d ∧
    star3ApexWeight d + star3LeafWeight d - cStar d = 1 / star3Denom d := by
  have hD : star3Denom d ≠ 0 := ne_of_gt (star3Denom_pos hd)
  constructor
  · unfold star3LeafWeight cStar star3Num
    field_simp [hD]; ring
  · unfold star3ApexWeight star3LeafWeight cStar star3Num
    field_simp [hD]
    unfold star3Denom
    rw [pow_succ']
    ring

private theorem star3ChainResidual_nonneg {d t : ℕ} (hd : 3 ≤ d) (_ht1 : 2 ≤ t) (ht2 : t ≤ d - 1) :
    0 ≤ star3ChainResidual d t := by
  unfold star3ChainResidual
  have hD : 0 < star3Denom d := star3Denom_pos hd
  have hsq : (d : ℚ) ^ 2 < (2 : ℚ) ^ d + (d : ℚ) := by exact_mod_cast two_pow_gt_sq_sub hd
  have hd3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hwl : 0 ≤ star3LeafWeight d := div_nonneg (by nlinarith) (le_of_lt hD)
  have hch_pos : 1 ≤ Nat.choose d (t + 1) := Nat.choose_pos (by omega)
  have hcoef : (0 : ℚ) ≤ ((t + 1) * Nat.choose d (t + 1) : ℚ) - 1 := by
    have hnat : 1 ≤ (t + 1) * Nat.choose d (t + 1) := by nlinarith
    have hq : (1 : ℚ) ≤ ((t + 1) * Nat.choose d (t + 1) : ℚ) := by exact_mod_cast hnat
    linarith
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc (t + 1) d, (Nat.choose d j : ℚ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  exact add_nonneg (mul_nonneg hcoef hwl) (div_nonneg hsum (le_of_lt hD))

private theorem star3ChainResidual_step {d t : ℕ} (hd : 3 ≤ d) (ht1 : 3 ≤ t) (ht2 : t ≤ d) :
    star3ChainResidual d (t - 1) - (if t < d then star3ChainResidual d t else 0) +
      (if t ≤ d - 2 then (Nat.choose d t : ℚ) * (((d : ℚ) - 1 - (t : ℚ)) * star3LeafWeight d)
       else 0) =
    (Nat.choose d t : ℚ) * ((((t : ℚ) - 1) * star3LeafWeight d) + 1 / star3Denom d) := by
  have htm1 : t - 1 + 1 = t := by omega
  have htm1_q : ((t - 1 : ℕ) : ℚ) + 1 = (t : ℚ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]; ring
  have hIcc : Finset.Icc t d = insert t (Finset.Icc (t + 1) d) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have ht_not : t ∉ Finset.Icc (t + 1) d := by simp
  have hpascal : (t + 1) * Nat.choose d (t + 1) = (d - t) * Nat.choose d t := by
    have h2 := Nat.choose_succ_right_eq d t
    linarith
  have hpascal_q : ((t + 1 : ℚ) * (Nat.choose d (t + 1) : ℚ)) =
      ((d : ℚ) - (t : ℚ)) * (Nat.choose d t : ℚ) := by
    have hq : (((t + 1) * Nat.choose d (t + 1) : ℕ) : ℚ) =
        (((d - t) * Nat.choose d t : ℕ) : ℚ) := by exact_mod_cast hpascal
    push_cast [Nat.cast_sub ht2] at hq
    exact hq
  by_cases hlt : t < d
  · have htd2 : t ≤ d - 2 ∨ t = d - 1 := by omega
    unfold star3ChainResidual
    rw [htm1, htm1_q, hIcc, Finset.sum_insert ht_not, add_div]
    simp only [hlt, ↓reduceIte]
    rcases htd2 with hle2 | heq1
    · simp only [hle2, ↓reduceIte]
      have hsub : (((t : ℚ) * (Nat.choose d t : ℚ) - 1) -
          (((t + 1 : ℚ) * (Nat.choose d (t + 1) : ℚ)) - 1)) =
          (2 * (t : ℚ) - (d : ℚ)) * (Nat.choose d t : ℚ) := by
        rw [hpascal_q]; ring
      linear_combination (star3LeafWeight d) * hsub
    · have hnot : ¬ t ≤ d - 2 := by omega
      simp only [hnot, ↓reduceIte, add_zero]
      have ht_q : (t : ℚ) = (d : ℚ) - 1 := by
        have : t + 1 = d := by omega
        have hq : (t : ℚ) + 1 = (d : ℚ) := by exact_mod_cast this
        linarith
      have hsub : (((t : ℚ) * (Nat.choose d t : ℚ) - 1) -
          (((t + 1 : ℚ) * (Nat.choose d (t + 1) : ℚ)) - 1)) =
          ((t : ℚ) - 1) * (Nat.choose d t : ℚ) := by
        rw [hpascal_q, ht_q]; ring
      linear_combination (star3LeafWeight d) * hsub
  · have hteq : t = d := by omega
    subst hteq
    have hnot1 : ¬ t < t := lt_irrefl t
    have hnot2 : ¬ t ≤ t - 2 := by omega
    unfold star3ChainResidual
    rw [htm1, htm1_q]
    simp only [hnot1, hnot2, ↓reduceIte, sub_zero, add_zero, Finset.Icc_self,
      Finset.sum_singleton, Nat.choose_self, Nat.cast_one]
    ring

private theorem star3ChainResidual_base {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℚ) - 1) * star3LeafWeight d + (star3LeafWeight d - 1 / star3Denom d) +
      (d : ℚ) * (((d : ℚ) - 2) * star3LeafWeight d) +
      (if 2 ≤ d - 2 then (Nat.choose d 2 : ℚ) * (((d : ℚ) - 1 - 2) * star3LeafWeight d) else 0) -
      (Nat.choose d 2 : ℚ) * (star3LeafWeight d + 1 / star3Denom d) =
    if 3 ≤ d - 1 then star3ChainResidual d 2 else star3ChainResidual d 2 := by
  rw [ite_self]
  unfold star3ChainResidual
  have hsum_Icc : ∑ j ∈ Finset.Icc 3 d, (Nat.choose d j : ℚ) =
      (2 : ℚ) ^ d - 1 - (d : ℚ) - (Nat.choose d 2 : ℚ) := by
    have htot : ∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℚ) = (2 : ℚ) ^ d := by
      have hnat := Nat.sum_range_choose d
      exact_mod_cast hnat
    have hsplit : Finset.range (d + 1) = ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 d := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 d) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hj1 hj2
      omega
    rw [hsplit, Finset.sum_union hdisj] at htot
    have h012 : ∑ j ∈ ({0, 1, 2} : Finset ℕ), (Nat.choose d j : ℚ) =
        1 + (d : ℚ) + (Nat.choose d 2 : ℚ) := by
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp [Nat.choose_zero_right, Nat.choose_one_right]
      ring
    linarith
  have hch2 : (Nat.choose d 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
    have hnat : 2 * Nat.choose d 2 = d * (d - 1) := by
      rw [Nat.choose_two_right]
      have heven : 2 ∣ d * (d - 1) := Nat.even_mul_pred_self d |>.two_dvd
      exact Nat.mul_div_cancel' heven
    have hq : (2 : ℚ) * (Nat.choose d 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) := by
      have hq' : ((2 * Nat.choose d 2 : ℕ) : ℚ) = ((d * (d - 1) : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hq'
      exact hq'
    linarith
  have hch3 : 3 * (Nat.choose d 3 : ℚ) = ((d : ℚ) - 2) * (Nat.choose d 2 : ℚ) := by
    have h := Nat.choose_succ_right_eq d 2
    have hq : ((Nat.choose d 3 * 3 : ℕ) : ℚ) = ((Nat.choose d 2 * (d - 2) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (by omega : 2 ≤ d)] at hq
    linarith
  have hD0 : star3Denom d ≠ 0 := ne_of_gt (star3Denom_pos hd)
  rw [hsum_Icc]
  by_cases hd4 : 2 ≤ d - 2
  · simp only [hd4, ↓reduceIte]
    have hwl_def : star3LeafWeight d = ((2 : ℚ) ^ d - (d : ℚ)) / star3Denom d := rfl
    rw [hwl_def]
    field_simp [hD0]
    have h3eq : (((2 : ℕ) : ℚ) + 1) * (Nat.choose d (2 + 1) : ℚ) =
        ((d : ℚ) - 2) * (Nat.choose d 2 : ℚ) := by
      norm_num; exact hch3
    rw [h3eq, hch2]
    ring
  · have hd3 : d = 3 := by omega
    subst hd3
    norm_num [star3LeafWeight, star3Denom]

/-- **Theorem 1(b), Primal All-$k$ Exact Equality (`∀ k ≥ 4`):**
For every $d = k - 1 \ge 3$, the closed-form upward chain flow `star3Flow d` certifies
$c_{\operatorname{Mod}}(\mathcal{S}_{d + 1}) \ge c^*(d + 1)$. -/
theorem star3_modLowerBound {d : ℕ} (hd : 3 ≤ d) :
    ModLowerBound (star3Closure d) (cStar d) := by
  have hDpos : 0 < star3Denom d := star3Denom_pos hd
  have hD0 : star3Denom d ≠ 0 := ne_of_gt hDpos
  have hsq : (d : ℚ) ^ 2 < (2 : ℚ) ^ d + (d : ℚ) := by exact_mod_cast two_pow_gt_sq_sub hd
  have hd3 : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hwl_nonneg : 0 ≤ star3LeafWeight d := by
    unfold star3LeafWeight; exact div_nonneg (by nlinarith) (le_of_lt hDpos)
  have hwl_ge_invD : 1 / star3Denom d ≤ star3LeafWeight d := by
    unfold star3LeafWeight
    rw [div_le_div_iff_of_pos_right hDpos]
    nlinarith
  have ⟨hwl_c, hw0_rel⟩ := star3Weight_relations hd
  refine modLowerBound_of_picardFlow (star3Weight d) (isWeightSimplex_star3Weight hd)
    (cStar d) (star3Flow d) ?_ ?_ ?_
  · -- Nonnegativity of star3Flow d S T
    intro S T
    unfold star3Flow
    dsimp only
    split_ifs with h1 h2 h3 h4 h5
    · exact div_nonneg (mul_nonneg (by linarith) hwl_nonneg) (Nat.cast_nonneg _)
    · exact div_nonneg (by linarith) (Nat.cast_nonneg _)
    · exact div_nonneg (mul_nonneg (by linarith) hwl_nonneg) (by linarith)
    · have hSc : (S.card : ℚ) ≤ (d : ℚ) - 2 := by
        have hnat : S.card + 2 ≤ d := by omega
        have hq : (S.card : ℚ) + 2 ≤ (d : ℚ) := by exact_mod_cast hnat
        linarith
      exact mul_nonneg (by linarith) hwl_nonneg
    · have hR := star3ChainResidual_nonneg hd (t := S.card - 1) (by omega) (by omega)
      have hden : 0 ≤ (Nat.choose d (S.card - 1) : ℚ) * ((d : ℚ) - ((S.card - 1 : ℕ) : ℚ)) := by
        have hlt : S.card - 1 ≤ d := by omega
        have hq : ((S.card - 1 : ℕ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hlt
        exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
      exact div_nonneg hR hden
    · exact le_rfl
  · -- Closure-arc support: every nonzero arc goes to T ∈ star3Closure d with S ⊆ T!
    intro S T hne A hA hSA
    unfold star3Flow at hne
    dsimp only at hne
    have hT_mem : T ∈ star3Closure d ∧ S ⊆ T := by
      split_ifs at hne with h1 h2 h3 h4 h5
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2.1, by omega⟩),
          by rw [h1.1]; exact Finset.empty_subset _⟩
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.1, by omega⟩),
          by rw [h2.1, Finset.singleton_subset_iff]; exact h2.2.1⟩
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3.2.2.1, by omega⟩),
          h3.2.2.2.1⟩
      · have hTcard : 3 ≤ T.card := by
          rw [h4.2.2.2, Finset.card_insert_of_notMem h4.1]; omega
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by rw [h4.2.2.2]; exact Finset.mem_insert_self _ _, hTcard⟩),
          by rw [h4.2.2.2]; exact Finset.subset_insert _ _⟩
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            h5.2.2.2.1 h5.1, by omega⟩), h5.2.2.2.1⟩
      · exact absurd rfl hne
    have hu : S ∪ T = T := Finset.union_eq_right.mpr hT_mem.2
    rw [← hu]
    exact hA.2 S hSA T hT_mem.1
  · -- Flow balance at every vertex S : Finset (Fin (d + 1))
    intro S
    -- Compute setWeight (star3Weight d) S cleanly
    have hsw : setWeight (star3Weight d) S =
        if (0 : Fin (d + 1)) ∈ S then
          star3ApexWeight d + ((S.card - 1 : ℕ) : ℚ) * star3LeafWeight d
        else (S.card : ℚ) * star3LeafWeight d := by
      unfold setWeight star3Weight
      by_cases h0 : (0 : Fin (d + 1)) ∈ S
      · simp only [h0, ↓reduceIte]
        rw [← Finset.add_sum_erase S _ h0]
        simp only [↓reduceIte]
        congr 1
        have hconst : ∀ i ∈ S.erase 0,
            (if i = 0 then star3ApexWeight d else star3LeafWeight d) = star3LeafWeight d := by
          intro i hi; simp [(Finset.mem_erase.mp hi).1]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h0]
      · simp only [h0, ↓reduceIte]
        have hconst : ∀ i ∈ S,
            (if i = 0 then star3ApexWeight d else star3LeafWeight d) = star3LeafWeight d := by
          intro i hi
          have hi0 : i ≠ 0 := fun h => h0 (h ▸ hi)
          simp [hi0]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hsw]
    -- Helper: for any T with 0 ∉ T, incoming flow to T is 0!
    have hin_zero_of_not0 : (0 : Fin (d + 1)) ∉ S →
        ∑ R : Finset (Fin (d + 1)), star3Flow d R S = 0 := by
      intro h0S
      refine Finset.sum_eq_zero fun R _ => ?_
      unfold star3Flow; dsimp only
      split_ifs with h1 h2 h3 h4 h5
      · exact absurd h1.2.1 h0S
      · exact absurd h2.2.1 h0S
      · exact absurd h3.2.2.1 h0S
      · exact absurd (h4.2.2.2 ▸ Finset.mem_insert_self 0 R) h0S
      · exact absurd (h5.2.2.2.1 h5.1) h0S
      · rfl
    have hch2_ne : (Nat.choose d 2 : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    by_cases h0 : (0 : Fin (d + 1)) ∈ S
    · -- Case 0 ∈ S
      simp only [h0, ↓reduceIte]
      have hcard_ge1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
      by_cases hS1 : S.card = 1
      · -- S = {0}: outgoing = wl - invD, incoming = 0
        have hSeq : S = {0} := by
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hS1
          have : (0 : Fin (d + 1)) = a := by simpa [ha] using h0
          rw [ha, this]
        have hin0 : ∑ R : Finset (Fin (d + 1)), star3Flow d R S = 0 := by
          refine Finset.sum_eq_zero fun R _ => ?_
          unfold star3Flow; dsimp only
          split_ifs with h1 h2 h3 h4 h5
          · omega
          · omega
          · omega
          · have : 3 ≤ S.card := by rw [h4.2.2.2, Finset.card_insert_of_notMem h4.1]; omega
            omega
          · omega
          · rfl
        have hout : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
            star3LeafWeight d - 1 / star3Denom d := by
          have hfilt : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                (0 : Fin (d + 1)) ∈ T ∧ T.card = 3),
                (star3LeafWeight d - 1 / star3Denom d) / (Nat.choose d 2 : ℚ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            unfold star3Flow; dsimp only
            by_cases hT : (0 : Fin (d + 1)) ∈ T ∧ T.card = 3
            · simp [hSeq, hT]
            · simp [hSeq, hT]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_filter_zero_mem_card (d := d) 2]
          field_simp [hch2_ne]
        rw [hS1, hin0, hout]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, sub_zero]
        linarith [hw0_rel]
      · by_cases hS2 : S.card = 2
        · -- S = {0, j}: excess = +1/D > 0, outgoing = 0, incoming = 0!
          have hout0 : ∑ T : Finset (Fin (d + 1)), star3Flow d S T = 0 := by
            refine Finset.sum_eq_zero fun T _ => ?_
            unfold star3Flow; dsimp only
            have hSne0 : S ≠ ∅ := by intro h; rw [h] at hS2; simp at hS2
            have hSnes : S ≠ {0} := by intro h; rw [h] at hS2; simp at hS2
            simp [hSne0, hSnes, h0, hS2]
          have hin0 : ∑ R : Finset (Fin (d + 1)), star3Flow d R S = 0 := by
            refine Finset.sum_eq_zero fun R _ => ?_
            unfold star3Flow; dsimp only
            split_ifs with h1 h2 h3 h4 h5
            · omega
            · omega
            · omega
            · have : 3 ≤ S.card := by rw [h4.2.2.2, Finset.card_insert_of_notMem h4.1]; omega
              omega
            · omega
            · rfl
          rw [hS2, hout0, hin0]
          simp only [Nat.reduceSub, Nat.cast_one, one_mul, add_zero, sub_zero]
          rw [hw0_rel]
          exact div_nonneg zero_le_one (le_of_lt hDpos)
        · -- 3 ≤ S.card ≤ d + 1! Write t = S.card - 1 (2 ≤ t ≤ d).
          have hS3 : 3 ≤ S.card := by omega
          have hSle : S.card ≤ d + 1 := by simpa using Finset.card_le_univ S
          let t : ℕ := S.card - 1
          have ht2 : 2 ≤ t := by omega
          have htd : t ≤ d := by omega
          have hScard_eq : S.card = t + 1 := by omega
          -- Compute outgoing flow from S (only case 5 fires when t < d!)
          have hout : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
              if t < d then star3ChainResidual d t / (Nat.choose d t : ℚ) else 0 := by
            have hSne0 : S ≠ ∅ := by intro h; rw [h] at hS3; simp at hS3
            have hSnes : S ≠ {0} := by intro h; rw [h] at hS3; simp at hS3
            by_cases hlt : t < d
            · simp only [hlt, ↓reduceIte]
              have hSled : S.card ≤ d := by omega
              have hfilt : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
                  ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                    S ⊆ T ∧ T.card = S.card + 1),
                    star3ChainResidual d t /
                      ((Nat.choose d t : ℚ) * ((d : ℚ) - (t : ℚ))) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun T _ => ?_
                unfold star3Flow; dsimp only
                simp only [hSne0, hSnes, h0, not_true_eq_false, false_and, ↓reduceIte,
                  hS3, hSled, true_and, t]
              rw [hfilt, Finset.sum_const, nsmul_eq_mul,
                card_supersets_of_card S (S.card + 1) (by omega)]
              have hsub1 : S.card + 1 - S.card = 1 := by omega
              have hsub2 : d + 1 - S.card = d - t := by omega
              rw [hsub1, hsub2, Nat.choose_one_right]
              have hdt_q : ((d - t : ℕ) : ℚ) = (d : ℚ) - (t : ℚ) := by
                rw [Nat.cast_sub (le_of_lt hlt)]
              have hdt0 : (d : ℚ) - (t : ℚ) ≠ 0 := by
                have hq : (t : ℚ) < (d : ℚ) := by exact_mod_cast hlt
                linarith
              have hcht0 : (Nat.choose d t : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos htd))
              rw [hdt_q]
              field_simp [hdt0, hcht0]
            · simp only [hlt, ↓reduceIte]
              refine Finset.sum_eq_zero fun T _ => ?_
              unfold star3Flow; dsimp only
              have hnotle : ¬ S.card ≤ d := by omega
              simp [hSne0, hSnes, h0, hnotle]
          -- Compute incoming flow to S, splitting t = 2 vs t ≥ 3!
          have hexcess : star3ApexWeight d + (t : ℚ) * star3LeafWeight d - cStar d =
              ((t : ℚ) - 1) * star3LeafWeight d + 1 / star3Denom d := by
            linarith [hw0_rel]
          have hcht_pos : 0 < (Nat.choose d t : ℚ) :=
            Nat.cast_pos.mpr (Nat.choose_pos htd)
          have hcht0 : (Nat.choose d t : ℚ) ≠ 0 := ne_of_gt hcht_pos
          by_cases ht_eq2 : t = 2
          · -- Layer (1, 2): S = {0, a, b}, S.card = 3
            have hS_eq3 : S.card = 3 := by omega
            -- Incoming comes from: ∅, {0}, the 2 leaves {a}, {b} ⊂ S\{0}, and (if d≥4) S\{0}!
            let leafSing : Finset (Finset (Fin (d + 1))) :=
              (S.erase 0).image (fun a => {a})
            have hin_eq : ∑ R : Finset (Fin (d + 1)), star3Flow d R S =
                (((d : ℚ) - 1) * star3LeafWeight d) / (Nat.choose d 2 : ℚ) +
                (star3LeafWeight d - 1 / star3Denom d) / (Nat.choose d 2 : ℚ) +
                2 * (((d : ℚ) - 2) * star3LeafWeight d / ((d : ℚ) - 1)) +
                (if 2 ≤ d - 2 then ((d : ℚ) - 1 - 2) * star3LeafWeight d else 0) := by
              -- Split univ into {∅}, {{0}}, leafSing, {S.erase 0}, and the rest (where flow = 0)!
              let K : Finset (Finset (Fin (d + 1))) :=
                insert ∅ (insert {0} (insert (S.erase 0) leafSing))
              have hzero_out : ∀ R : Finset (Fin (d + 1)), R ∉ K → star3Flow d R S = 0 := by
                intro R hRK
                unfold star3Flow; dsimp only
                split_ifs with h1 h2 h3 h4 h5
                · exfalso; apply hRK; rw [h1.1]; exact Finset.mem_insert_self _ _
                · exfalso; apply hRK; rw [h2.1]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                · exfalso; apply hRK
                  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h3.2.1
                  have haS : a ∈ S := h3.2.2.2.1 (by simp [ha])
                  have ha0 : a ≠ 0 := fun h => h3.1 (by simp [ha, h])
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_insert_of_mem (Finset.mem_image.mpr
                      ⟨a, Finset.mem_erase.mpr ⟨ha0, haS⟩, ha.symm⟩)))
                · exfalso; apply hRK
                  have hReq : R = S.erase 0 := by
                    rw [h4.2.2.2, Finset.erase_insert h4.1]
                  rw [hReq]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                · omega
                · rfl
              rw [← Finset.sum_subset (Finset.subset_univ K) (fun R _ hRK => hzero_out R hRK)]
              have hleaf_card : ∀ R ∈ leafSing, R.card = 1 := by
                intro R hR; obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hR; simp
              have hSer_card : (S.erase 0).card = 2 := by
                rw [Finset.card_erase_of_mem h0, hS_eq3]
              have hnot0 : (∅ : Finset (Fin (d + 1))) ∉ insert {0} (insert (S.erase 0) leafSing) := by
                simp only [Finset.mem_insert, not_or]
                refine ⟨by simp, ?_, ?_⟩
                · intro h; rw [← h] at hSer_card; simp at hSer_card
                · intro h; have := hleaf_card ∅ h; simp at this
              have hnot1 : ({0} : Finset (Fin (d + 1))) ∉ insert (S.erase 0) leafSing := by
                simp only [Finset.mem_insert, not_or]
                refine ⟨?_, ?_⟩
                · intro h; rw [← h] at hSer_card; simp at hSer_card
                · intro h
                  obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp h
                  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
                  have : a ∈ ({0} : Finset (Fin (d + 1))) := haeq ▸ Finset.mem_singleton_self a
                  exact ha0 (Finset.mem_singleton.mp this)
              have hnot2 : S.erase 0 ∉ leafSing := by
                intro h; have := hleaf_card _ h; omega
              rw [Finset.sum_insert hnot0, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
              have hv0 : star3Flow d ∅ S = (((d : ℚ) - 1) * star3LeafWeight d) / (Nat.choose d 2 : ℚ) := by
                unfold star3Flow; dsimp only; simp [h0, hS_eq3]
              have hv1 : star3Flow d {0} S = (star3LeafWeight d - 1 / star3Denom d) / (Nat.choose d 2 : ℚ) := by
                unfold star3Flow; dsimp only; simp [h0, hS_eq3]
              have hv2 : star3Flow d (S.erase 0) S =
                  if 2 ≤ d - 2 then ((d : ℚ) - 1 - 2) * star3LeafWeight d else 0 := by
                unfold star3Flow; dsimp only
                have hne0 : S.erase 0 ≠ ∅ := by intro h; rw [h] at hSer_card; simp at hSer_card
                have hnes : S.erase 0 ≠ {0} := by intro h; rw [h] at hSer_card; simp at hSer_card
                have h0not : (0 : Fin (d + 1)) ∉ S.erase 0 := Finset.notMem_erase _ _
                have hins : insert 0 (S.erase 0) = S := Finset.insert_erase h0
                simp only [hne0, hnes, h0not, not_false_eq_true, hSer_card, OfNat.ofNat_ne_one,
                  le_refl, hins, true_and, and_true, false_and, ↓reduceIte]
                split_ifs <;> norm_num
              have hv_leaf : ∑ R ∈ leafSing, star3Flow d R S =
                  2 * (((d : ℚ) - 2) * star3LeafWeight d / ((d : ℚ) - 1)) := by
                have hterm : ∀ R ∈ leafSing, star3Flow d R S =
                    ((d : ℚ) - 2) * star3LeafWeight d / ((d : ℚ) - 1) := by
                  intro R hR
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hR
                  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
                  have haS : a ∈ S := (Finset.mem_erase.mp ha).2
                  unfold star3Flow; dsimp only
                  have hne0 : ({a} : Finset (Fin (d + 1))) ≠ ∅ := by simp
                  have hnes : ({a} : Finset (Fin (d + 1))) ≠ {0} := by
                    intro h; exact ha0 (Finset.mem_singleton.mp (h ▸ Finset.mem_singleton_self a))
                  have h0not : (0 : Fin (d + 1)) ∉ ({a} : Finset (Fin (d + 1))) := by simp [ha0.symm]
                  simp [hne0, hnes, h0not, h0, haS, hS_eq3]
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
                have hcard_l : leafSing.card = 2 := by
                  rw [Finset.card_image_of_injective _ Finset.singleton_injective, hSer_card]
                rw [hcard_l]; norm_num
              rw [hv0, hv1, hv2, hv_leaf]; ring
            have hlt2 : t < d := by omega
            rw [hout, hin_eq, hexcess]
            simp only [hlt2, ↓reduceIte]
            have hbase := star3ChainResidual_base hd
            rw [ite_self] at hbase
            have hd1_ne : (d : ℚ) - 1 ≠ 0 := by linarith
            have hch2_eq : (Nat.choose d 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) / 2 := by
              have hnat : 2 * Nat.choose d 2 = d * (d - 1) := by
                rw [Nat.choose_two_right]
                exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
              have hq : (2 : ℚ) * (Nat.choose d 2 : ℚ) = (d : ℚ) * ((d : ℚ) - 1) := by
                have hq' : ((2 * Nat.choose d 2 : ℕ) : ℚ) = ((d * (d - 1) : ℕ) : ℚ) := by
                  exact_mod_cast hnat
                push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at hq'
                exact hq'
              linarith
            have hmul_eq : (Nat.choose d 2 : ℚ) *
                ((((t : ℚ) - 1) * star3LeafWeight d + 1 / star3Denom d) +
                  star3ChainResidual d t / (Nat.choose d t : ℚ) -
                  ((((d : ℚ) - 1) * star3LeafWeight d) / (Nat.choose d 2 : ℚ) +
                    (star3LeafWeight d - 1 / star3Denom d) / (Nat.choose d 2 : ℚ) +
                    2 * (((d : ℚ) - 2) * star3LeafWeight d / ((d : ℚ) - 1)) +
                    (if 2 ≤ d - 2 then ((d : ℚ) - 1 - 2) * star3LeafWeight d else 0))) = 0 := by
              rw [ht_eq2]
              have hterm3 : (Nat.choose d 2 : ℚ) * (2 * (((d : ℚ) - 2) * star3LeafWeight d / ((d : ℚ) - 1))) =
                  (d : ℚ) * (((d : ℚ) - 2) * star3LeafWeight d) := by
                rw [hch2_eq]; field_simp [hd1_ne]
              have hterm_if : (Nat.choose d 2 : ℚ) *
                  (if 2 ≤ d - 2 then ((d : ℚ) - 1 - 2) * star3LeafWeight d else 0) =
                  if 2 ≤ d - 2 then (Nat.choose d 2 : ℚ) * (((d : ℚ) - 1 - 2) * star3LeafWeight d) else 0 := by
                split_ifs <;> ring
              have h1 : (Nat.choose d 2 : ℚ) * (star3ChainResidual d 2 / (Nat.choose d 2 : ℚ)) =
                  star3ChainResidual d 2 := mul_div_cancel₀ _ hch2_ne
              have h2 : (Nat.choose d 2 : ℚ) * ((((d : ℚ) - 1) * star3LeafWeight d) / (Nat.choose d 2 : ℚ)) =
                  ((d : ℚ) - 1) * star3LeafWeight d := mul_div_cancel₀ _ hch2_ne
              have h3 : (Nat.choose d 2 : ℚ) * ((star3LeafWeight d - 1 / star3Denom d) / (Nat.choose d 2 : ℚ)) =
                  star3LeafWeight d - 1 / star3Denom d := mul_div_cancel₀ _ hch2_ne
              rw [show (((2 : ℕ) : ℚ) - 1) = 1 from by norm_num]
              linear_combination h1 - h2 - h3 - hterm3 - hterm_if - hbase
            have hzero := (mul_eq_zero.mp hmul_eq).resolve_left hch2_ne
            linarith
          · -- Layer (1, t) with 3 ≤ t ≤ d (S.card = t + 1 ≥ 4)
            have ht3 : 3 ≤ t := by omega
            have hS_ge4 : 4 ≤ S.card := by omega
            -- Incoming comes from: (if t ≤ d - 2) S.erase 0, plus the t predecessors S.erase a (a ∈ S.erase 0)!
            let prevSet : Finset (Finset (Fin (d + 1))) :=
              (S.erase 0).image (fun a => S.erase a)
            have hin_eq : ∑ R : Finset (Fin (d + 1)), star3Flow d R S =
                star3ChainResidual d (t - 1) / (Nat.choose d t : ℚ) +
                (if t ≤ d - 2 then ((d : ℚ) - 1 - (t : ℚ)) * star3LeafWeight d else 0) := by
              let K : Finset (Finset (Fin (d + 1))) := insert (S.erase 0) prevSet
              have hzero_out : ∀ R : Finset (Fin (d + 1)), R ∉ K → star3Flow d R S = 0 := by
                intro R hRK
                unfold star3Flow; dsimp only
                split_ifs with h1 h2 h3 h4 h5
                · omega
                · omega
                · omega
                · exfalso; apply hRK
                  have hReq : R = S.erase 0 := by rw [h4.2.2.2, Finset.erase_insert h4.1]
                  rw [hReq]; exact Finset.mem_insert_self _ _
                · exfalso; apply hRK
                  have hsdiff : (S \ R).card = 1 := by
                    rw [Finset.card_sdiff_of_subset h5.2.2.2.1, h5.2.2.2.2]; omega
                  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsdiff
                  have haS : a ∈ S := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
                  have haR : a ∉ R := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
                  have ha0 : a ≠ 0 := fun h => haR (h ▸ h5.1)
                  have hReq : R = S.erase a := by
                    ext x
                    simp only [Finset.mem_erase]
                    constructor
                    · intro hxR; exact ⟨fun h => haR (h ▸ hxR), h5.2.2.2.1 hxR⟩
                    · rintro ⟨hxa, hxS⟩
                      by_contra hxR
                      have : x ∈ S \ R := Finset.mem_sdiff.mpr ⟨hxS, hxR⟩
                      rw [ha, Finset.mem_singleton] at this
                      exact hxa this
                  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨a, Finset.mem_erase.mpr ⟨ha0, haS⟩, hReq.symm⟩)
                · rfl
              rw [← Finset.sum_subset (Finset.subset_univ K) (fun R _ hRK => hzero_out R hRK)]
              have hnot_prev : S.erase 0 ∉ prevSet := by
                intro h
                obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp h
                have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
                have : (0 : Fin (d + 1)) ∈ S.erase a := Finset.mem_erase.mpr ⟨ha0.symm, h0⟩
                rw [haeq] at this
                exact (Finset.notMem_erase 0 S) this
              rw [Finset.sum_insert hnot_prev]
              have hSer_card : (S.erase 0).card = t := Finset.card_erase_of_mem h0
              have hv_er : star3Flow d (S.erase 0) S =
                  if t ≤ d - 2 then ((d : ℚ) - 1 - (t : ℚ)) * star3LeafWeight d else 0 := by
                unfold star3Flow; dsimp only
                have hne0 : S.erase 0 ≠ ∅ := by intro h; rw [h] at hSer_card; simp at hSer_card; omega
                have hnes : S.erase 0 ≠ {0} := by intro h; rw [h] at hSer_card; simp at hSer_card; omega
                have h0not : (0 : Fin (d + 1)) ∉ S.erase 0 := Finset.notMem_erase _ _
                have hins : insert 0 (S.erase 0) = S := Finset.insert_erase h0
                have hne1 : t ≠ 1 := by omega
                simp only [hne0, hnes, h0not, not_false_eq_true, hSer_card, hne1, ht2, hins,
                  true_and, and_true, false_and, ↓reduceIte]
              have hv_prev : ∑ R ∈ prevSet, star3Flow d R S =
                  star3ChainResidual d (t - 1) / (Nat.choose d t : ℚ) := by
                have hterm : ∀ R ∈ prevSet, star3Flow d R S =
                    star3ChainResidual d (t - 1) /
                      ((Nat.choose d (t - 1) : ℚ) * ((d : ℚ) - ((t - 1 : ℕ) : ℚ))) := by
                  intro R hR
                  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hR
                  have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
                  have haS : a ∈ S := (Finset.mem_erase.mp ha).2
                  have h0in : (0 : Fin (d + 1)) ∈ S.erase a := Finset.mem_erase.mpr ⟨ha0.symm, h0⟩
                  have hRcard : (S.erase a).card = t := Finset.card_erase_of_mem haS
                  have hRne0 : S.erase a ≠ ∅ := by intro h; rw [h] at hRcard; simp at hRcard; omega
                  have hRnes : S.erase a ≠ {0} := by intro h; rw [h] at hRcard; simp at hRcard; omega
                  have hRsub : S.erase a ⊆ S := Finset.erase_subset a S
                  have hS_eq : S.card = t + 1 := hScard_eq
                  unfold star3Flow; dsimp only
                  simp only [hRne0, hRnes, h0in, not_true_eq_false, false_and, ↓reduceIte,
                    hRcard, ht3, htd, hRsub, hS_eq, true_and]
                rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
                have hcard_p : prevSet.card = t := by
                  rw [Finset.card_image_of_injOn, hSer_card]
                  intro a ha b hb heq
                  dsimp only at heq
                  by_contra hne
                  have : a ∈ S.erase b := Finset.mem_erase.mpr ⟨hne, (Finset.mem_erase.mp ha).2⟩
                  rw [← heq] at this
                  exact (Finset.notMem_erase a S) this
                rw [hcard_p]
                have hpas : t * Nat.choose d t = (d - (t - 1)) * Nat.choose d (t - 1) := by
                  have h := Nat.choose_succ_right_eq d (t - 1)
                  have htm : t - 1 + 1 = t := by omega
                  rw [htm] at h
                  linarith
                have hpas_q : (t : ℚ) * (Nat.choose d t : ℚ) =
                    ((d : ℚ) - ((t - 1 : ℕ) : ℚ)) * (Nat.choose d (t - 1) : ℚ) := by
                  have hq : ((t * Nat.choose d t : ℕ) : ℚ) =
                      (((d - (t - 1)) * Nat.choose d (t - 1) : ℕ) : ℚ) := by exact_mod_cast hpas
                  push_cast [Nat.cast_sub (by omega : t - 1 ≤ d)] at hq
                  exact hq
                have hch_prev_ne : (Nat.choose d (t - 1) : ℚ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
                have hdt_ne : (d : ℚ) - ((t - 1 : ℕ) : ℚ) ≠ 0 := by
                  have hq : ((t - 1 : ℕ) : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : t - 1 < d)
                  linarith
                field_simp [hcht0, hch_prev_ne, hdt_ne]
                linear_combination star3ChainResidual d (t - 1) * hpas_q
              rw [hv_er, hv_prev]; ring
            rw [hout, hin_eq, hexcess]
            have hstep := star3ChainResidual_step hd ht3 htd
            have hmul : (Nat.choose d t : ℚ) *
                ((((t : ℚ) - 1) * star3LeafWeight d + 1 / star3Denom d) +
                  (if t < d then star3ChainResidual d t / (Nat.choose d t : ℚ) else 0) -
                  (star3ChainResidual d (t - 1) / (Nat.choose d t : ℚ) +
                    if t ≤ d - 2 then ((d : ℚ) - 1 - (t : ℚ)) * star3LeafWeight d else 0)) = 0 := by
              have h1 : (Nat.choose d t : ℚ) *
                  (if t < d then star3ChainResidual d t / (Nat.choose d t : ℚ) else 0) =
                  if t < d then star3ChainResidual d t else 0 := by
                split_ifs <;> [exact mul_div_cancel₀ _ hcht0; ring]
              have h2 : (Nat.choose d t : ℚ) *
                  (star3ChainResidual d (t - 1) / (Nat.choose d t : ℚ)) =
                  star3ChainResidual d (t - 1) := mul_div_cancel₀ _ hcht0
              have h3 : (Nat.choose d t : ℚ) *
                  (if t ≤ d - 2 then ((d : ℚ) - 1 - (t : ℚ)) * star3LeafWeight d else 0) =
                  if t ≤ d - 2 then (Nat.choose d t : ℚ) * (((d : ℚ) - 1 - (t : ℚ)) * star3LeafWeight d)
                  else 0 := by
                split_ifs <;> ring
              linear_combination h1 - h2 - h3 - hstep
            have hzero := (mul_eq_zero.mp hmul).resolve_left hcht0
            linarith
    · -- Case 0 ∉ S
      simp only [h0, ↓reduceIte]
      rw [hin_zero_of_not0 h0, sub_zero]
      have hSne_sing : S ≠ {0} := fun h => h0 (by simp [h])
      by_cases hS0 : S = ∅
      · subst hS0
        have hout : ∑ T : Finset (Fin (d + 1)), star3Flow d ∅ T =
            ((d : ℚ) - 1) * star3LeafWeight d := by
          have hfilt : ∑ T : Finset (Fin (d + 1)), star3Flow d ∅ T =
              ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                (0 : Fin (d + 1)) ∈ T ∧ T.card = 3),
                (((d : ℚ) - 1) * star3LeafWeight d) / (Nat.choose d 2 : ℚ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ => ?_
            unfold star3Flow; dsimp only
            by_cases hT : (0 : Fin (d + 1)) ∈ T ∧ T.card = 3
            · simp [hT]
            · simp [hT]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_filter_zero_mem_card (d := d) 2]
          field_simp [hch2_ne]
        rw [hout]; simp [hwl_c]
      · by_cases hS1 : S.card = 1
        · -- Single leaf S = {j}: outgoing = (d - 2) * wl
          have hout : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
              ((d : ℚ) - 2) * star3LeafWeight d := by
            have hfilt : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
                ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                  (0 : Fin (d + 1)) ∈ T ∧ S ⊆ T ∧ T.card = 3),
                  (((d : ℚ) - 2) * star3LeafWeight d) / ((d : ℚ) - 1) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun T _ => ?_
              unfold star3Flow; dsimp only
              by_cases hT : (0 : Fin (d + 1)) ∈ T ∧ S ⊆ T ∧ T.card = 3
              · simp [hS0, hSne_sing, h0, hS1, hT]
              · simp [hS0, hSne_sing, h0, hS1, hT]
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
            have hTcard : (Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                (0 : Fin (d + 1)) ∈ T ∧ S ⊆ T ∧ T.card = 3)).card = d - 1 := by
              have hSins : (insert 0 S).card = 2 := by rw [Finset.card_insert_of_notMem h0, hS1]
              have heq : Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                  (0 : Fin (d + 1)) ∈ T ∧ S ⊆ T ∧ T.card = 3) =
                  Finset.univ.filter (fun T : Finset (Fin (d + 1)) =>
                    insert 0 S ⊆ T ∧ T.card = 3) := by
                ext T
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.insert_subset_iff,
                  and_assoc]
              rw [heq, card_supersets_of_card (insert 0 S) 3 (by omega), hSins]
              have : d + 1 - 2 = d - 1 := by omega
              rw [this, show 3 - 2 = 1 by rfl, Nat.choose_one_right]
            rw [hTcard, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
            have hd1_ne : (d : ℚ) - 1 ≠ 0 := by linarith
            field_simp [hd1_ne]
          rw [hS1, hout]
          simp only [Nat.cast_one, one_mul]
          linarith [hwl_c]
        · by_cases hSle : S.card ≤ d - 2
          · -- 2 ≤ |S| ≤ d - 2: single arc S → insert 0 S of value (d - 1 - |S|) * wl!
            have hS2 : 2 ≤ S.card := by
              have hpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
              omega
            have hout : ∑ T : Finset (Fin (d + 1)), star3Flow d S T =
                ((d : ℚ) - 1 - (S.card : ℚ)) * star3LeafWeight d := by
              rw [Finset.sum_eq_single (insert 0 S)]
              · unfold star3Flow; dsimp only
                simp [hS0, hSne_sing, h0, hS1, hS2, hSle]
              · intro T _ hTne
                unfold star3Flow; dsimp only
                simp [hS0, hSne_sing, h0, hS1, hS2, hSle, hTne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hout]
            linarith [hwl_c]
          · -- |S| ∈ {d - 1, d}: outgoing = 0, excess = (|S| - (d - 1)) * wl ≥ 0!
            have hout0 : ∑ T : Finset (Fin (d + 1)), star3Flow d S T = 0 := by
              refine Finset.sum_eq_zero fun T _ => ?_
              unfold star3Flow; dsimp only
              simp [hS0, hSne_sing, h0, hS1, hSle]
            rw [hout0, add_zero]
            have hge : (d : ℚ) - 1 ≤ (S.card : ℚ) := by
              have hnat : d - 1 ≤ S.card := by omega
              have hq : ((d - 1 : ℕ) : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hnat
              rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hq
              exact hq
            have hmul : ((d : ℚ) - 1) * star3LeafWeight d ≤ (S.card : ℚ) * star3LeafWeight d :=
              mul_le_mul_of_nonneg_right hge hwl_nonneg
            linarith [hwl_c]

/-- **Theorem 1(b), Exact All-$k$ Star Minimax Theorem (`∀ k ≥ 4`):**
For every $d = k - 1 \ge 3$, $c_{\operatorname{Mod}}(\mathcal{S}_{d + 1}) = c^*(d + 1) < 1/2$. -/
theorem star3_hasExactModValue {d : ℕ} (hd : 3 ≤ d) :
    HasExactModValue (star3Closure d) (cStar d) :=
  ⟨star3_modLowerBound hd, star3_modUpperBound hd⟩

/-- Certified table values of `c_Mod(S_k)` for $k = 4, 5, 6, 7, 8, 9$ (`m1-report.md` §1). -/
theorem star3_exact_values_k4_to_k9 :
    HasExactModValue (star3Closure 3) (10 / 21) ∧
    HasExactModValue (star3Closure 4) (36 / 73) ∧
    HasExactModValue (star3Closure 5) (108 / 217) ∧
    HasExactModValue (star3Closure 6) (290 / 581) ∧
    HasExactModValue (star3Closure 7) (726 / 1453) ∧
    HasExactModValue (star3Closure 8) (1736 / 3473) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert star3_hasExactModValue (d := 3) (by omega) using 1
    norm_num [cStar, star3Num, star3Denom]
  · convert star3_hasExactModValue (d := 4) (by omega) using 1
    norm_num [cStar, star3Num, star3Denom]
  · convert star3_hasExactModValue (d := 5) (by omega) using 1
    norm_num [cStar, star3Num, star3Denom]
  · convert star3_hasExactModValue (d := 6) (by omega) using 1
    norm_num [cStar, star3Num, star3Denom]
  · convert star3_hasExactModValue (d := 7) (by omega) using 1
    norm_num [cStar, star3Num, star3Denom]
  · convert star3_hasExactModValue (d := 8) (by omega) using 1
    norm_num [cStar, star3Num, star3Denom]

/-- **Theorem 1(b) — All-$k$ Quadratic 3-Set Separation (`∀ k ≥ 3`):**
For every $k \ge 3$, there exists a family of $\binom{k - 1}{2}$ triples on `Fin k` whose
union-closure with $\emptyset$ fails Picard `FC` (`¬ ModLowerBound · (1 / 2)`), proving
$\operatorname{FC}_{\operatorname{Mod}}(3, k) \ge \binom{k - 1}{2} + 1$. -/
theorem fcMod_3_quadratic_separation {k : ℕ} (hk : 3 ≤ k) :
    ∃ (T B : Finset (Finset (Fin k))),
      (∀ S ∈ T, S.card = 3) ∧
      T.card = Nat.choose (k - 1) 2 ∧
      T ⊆ B ∧ ∅ ∈ B ∧ IsUnionClosed B ∧
      (∀ F, IsUnionClosed F → ∅ ∈ F → T ⊆ F → B ⊆ F) ∧
      ¬ ModLowerBound B (1 / 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases hd : 3 ≤ d
  · refine ⟨star3 d, star3Closure d,
      fun S hS => (Finset.mem_filter.mp hS).2.1,
      star3_card d,
      star3_subset_star3Closure d,
      Finset.mem_insert_self _ _,
      star3Closure_isUnionClosed d,
      star3Closure_generated d,
      not_modLowerBound_of_upperBound_lt (star3_modUpperBound hd) (cStar_lt_half hd)⟩
  · have hd2 : d = 2 := by omega
    subst hd2
    -- At k = 3, C(2, 2) = 1: T = {[3]}, B = {∅, [3]} = upperLayer 3 3 fails Picard (3 ≥ 3/2 + 2)!
    refine ⟨{Finset.univ}, upperLayer 3 3, ?_, by simp, ?_, empty_mem_upperLayer 3 3,
      upperLayer_isUnionClosed 3 3, ?_,
      upperLayer_not_modLowerBound_half (k := 3) (r := 3) (by omega) (by omega) (by omega)⟩
    · intro S hS; rw [Finset.mem_singleton.mp hS]; simp
    · intro S hS; rw [Finset.mem_singleton.mp hS]; simp [upperLayer]
    · intro F _ h0 hsub S hS
      rw [mem_upperLayer_iff] at hS
      rcases hS with rfl | hcard
      · exact h0
      · have hSu : S = Finset.univ :=
          Finset.eq_univ_of_card S (le_antisymm (by simpa using Finset.card_le_univ S) hcard)
        rw [hSu]; exact hsub (Finset.mem_singleton_self _)

/-- Exact `FC_Mod(3, 4) = 4`: 3 triples (`star3 3`) fail Picard, whereas any 4 triples on `Fin 4`
exhaust all 3-subsets and satisfy `ModLowerBound · (1 / 2)`. -/
theorem fcMod_3_4_exact :
    (∃ T B : Finset (Finset (Fin 4)), (∀ S ∈ T, S.card = 3) ∧ T.card = 3 ∧ T ⊆ B ∧ ∅ ∈ B ∧
      IsUnionClosed B ∧ (∀ F, IsUnionClosed F → ∅ ∈ F → T ⊆ F → B ⊆ F) ∧
      ¬ ModLowerBound B (1 / 2)) ∧
    (∀ T B : Finset (Finset (Fin 4)), (∀ S ∈ T, S.card = 3) → T.card = 4 → T ⊆ B → ∅ ∈ B →
      IsUnionClosed B → ModLowerBound B (1 / 2)) := by
  constructor
  · simpa using fcMod_3_quadratic_separation (k := 4) (by omega)
  · intro T B hT3 hTcard hTB h0 hUC
    have hTall : ∀ S : Finset (Fin 4), S.card = 3 → S ∈ T := by
      let all3 : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 3
      have hsub : T ⊆ all3 := fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3 S hS⟩
      have hall_card : all3.card = 4 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
      have heq : T = all3 := Finset.eq_of_subset_of_card_le hsub (by omega)
      intro S hS
      rw [heq]
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
    exact (picard_fc_of_contains_middle_layer (k := 4) (by omega) hUC h0
      (fun S hS => hTB (hTall S hS))).1.1

/-! ### Exact $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$ -/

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

/-- Dual closure `C_29 = 2^{[5]} \ M ∈ Mod(b_7)`. -/
def b7DualC29 : Finset (Finset (Fin 5)) :=
  Finset.univ \ b7Missing

/-- Dual closure `C_25 = C_29 \ {{0,1}, {0,2}, {0,3}, {0,4}} ∈ Mod(b_7)`. -/
def b7DualC25 : Finset (Finset (Fin 5)) :=
  b7DualC29.filter (fun S : Finset (Fin 5) => ¬ ((0 : Fin 5) ∈ S ∧ S.card = 2))

theorem b7Triples_card : b7Triples.card = 7 := by decide

theorem b7Closure_isUnionClosed : IsUnionClosed b7Closure := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · simpa using hB
  · have ⟨hAc, hAm⟩ := (Finset.mem_filter.mp hA').2
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans hAc (Finset.card_le_card Finset.subset_union_left), ?_⟩)
    intro hmem
    have hcard3 : (A ∪ B).card = 3 := by
      simp only [b7Missing, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h <;> rw [h] <;> decide
    have hAeq : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact hAm (hAeq.symm ▸ hmem)

theorem b7Triples_subset_b7Closure : b7Triples ⊆ b7Closure := by
  intro T hT
  have ⟨hTp, hTm⟩ := Finset.mem_sdiff.mp hT
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_of_eq (Finset.mem_powersetCard.mp hTp).2.symm, hTm⟩)

theorem b7Closure_generated (F : Finset (Finset (Fin 5)))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : b7Triples ⊆ F) :
    b7Closure ⊆ F := by
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS'
  · exact h0
  · have ⟨hcard, hnotm⟩ := (Finset.mem_filter.mp hS').2
    by_cases h3 : S.card = 3
    · exact hsub (Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h3⟩, hnotm⟩)
    · -- Every 4-set and [5] is the union of two triples in b7Triples!
      have h45 : ∀ X : Finset (Fin 5), 4 ≤ X.card →
          ∃ T₁ ∈ b7Triples, ∃ T₂ ∈ b7Triples, T₁ ∪ T₂ = X := by decide
      obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := h45 S (by omega)
      exact hUC T₁ (hsub hT₁) T₂ (hsub hT₂)

theorem b7Dual_isMod : IsMod b7Closure b7DualC25 ∧ IsMod b7Closure b7DualC29 := by
  have h29 : IsMod b7Closure b7DualC29 := by
    refine ⟨⟨Finset.univ, by decide⟩, fun X hX Y hY => ?_⟩
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · simpa using hX
    · have ⟨hYc, hYm⟩ := (Finset.mem_filter.mp hY').2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      have hcard3 : (X ∪ Y).card = 3 := by
        simp only [b7Missing, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> rw [h] <;> decide
      have hYeq : Y = X ∪ Y := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
      exact hYm (hYeq.symm ▸ hmem)
  have h25 : IsMod b7Closure b7DualC25 := by
    refine ⟨⟨Finset.univ, by decide⟩, fun X hX Y hY => ?_⟩
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · simpa using hX
    · have ⟨hYc, _⟩ := (Finset.mem_filter.mp hY').2
      refine Finset.mem_filter.mpr ⟨h29.2 X (Finset.mem_filter.mp hX).1 Y
        (Finset.mem_insert_of_mem hY'), ?_⟩
      have hge3 : 3 ≤ (X ∪ Y).card := le_trans hYc (Finset.card_le_card Finset.subset_union_right)
      omega
  exact ⟨h25, h29⟩

/-- Dual upper bound `c_Mod(b_7) ≤ 41 / 83 < 1 / 2` via `1_{C_25} + 2 * 1_{C_29}`. -/
theorem b7_modUpperBound : ModUpperBound b7Closure (41 / 83) := by
  let M : Fin 2 → Finset (Finset (Fin 5)) := fun r => if r = 0 then b7DualC25 else b7DualC29
  let lam : Fin 2 → ℕ := fun r => if r = 0 then 1 else 2
  refine modUpperBound_of_farkas Finset.univ M lam ?_ ⟨0, Finset.mem_univ _, by simp [lam]⟩ ?_
  · intro r _ _
    fin_cases r
    · exact b7Dual_isMod.1
    · exact b7Dual_isMod.2
  · intro i
    have hnat : elementFreq b7DualC25 i + 2 * elementFreq b7DualC29 i = 41 := by
      revert i; decide
    have hcard : b7DualC25.card + 2 * b7DualC29.card = 83 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [M, lam, ↓reduceIte, h10, one_mul, Nat.cast_one, Nat.cast_ofNat]
    have hq1 : (elementFreq b7DualC25 i : ℚ) + 2 * (elementFreq b7DualC29 i : ℚ) = 41 := by
      exact_mod_cast hnat
    have hq2 : (b7DualC25.card : ℚ) + 2 * (b7DualC29.card : ℚ) = 83 := by
      exact_mod_cast hcard
    rw [hq1, hq2]
    norm_num

/-- Sparse 25-arc integer Picard flow certificate for `b_7` at `w_7 = (27,14,14,14,14)/83, τ = 41/83`. -/
def b7GensMasks : List ℕ := [7, 11, 19, 13, 21, 26, 28]

def b7FlowArcs : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 14), (0, 1, 14), (0, 2, 13), (1, 2, 1), (1, 3, 13), (2, 3, 27), (4, 1, 1), (4, 2, 26),
   (6, 2, 2), (6, 5, 11), (8, 2, 27), (10, 2, 1), (10, 4, 12), (12, 2, 12), (12, 3, 1),
   (16, 3, 25), (16, 4, 2), (18, 3, 13), (20, 3, 1), (20, 4, 12), (24, 0, 5), (24, 3, 2),
   (24, 5, 5), (24, 6, 1), (26, 6, 4)]

def b7ExcessInt (m : ℕ) : ℤ :=
  (if Nat.testBit m 0 then 27 else 0) +
  (if Nat.testBit m 1 then 14 else 0) +
  (if Nat.testBit m 2 then 14 else 0) +
  (if Nat.testBit m 3 then 14 else 0) +
  (if Nat.testBit m 4 then 14 else 0) - 41

theorem b7_flow_verified : verifySparsePicardFlow 5 b7ExcessInt b7GensMasks b7FlowArcs = true := by
  decide

/-- Primal lower bound `c_Mod(b_7) ≥ 41 / 83` certified by the 25-arc pure-kernel `BTree` flow. -/
theorem b7_modLowerBound : ModLowerBound b7Closure (41 / 83) := by
  let w7 : Fin 5 → ℚ := fun i => if i = 0 then 27 / 83 else 14 / 83
  have hw7 : IsWeightSimplex w7 := by
    refine ⟨fun i => by fin_cases i <;> norm_num [w7], ?_⟩
    rw [Fin.sum_univ_five]
    norm_num [w7]
  refine ⟨w7, hw7, fun A hA => ?_⟩
  have hgens_in : ∀ g ∈ b7GensMasks, finsetOfMask 5 g ∈ b7Closure := by decide
  have hclosed : ∀ g ∈ b7GensMasks, ∀ S ∈ A, S ∪ finsetOfMask 5 g ∈ A :=
    fun g hg S hS => hA.2 S hS _ (hgens_in g hg)
  have hint := sum_eInt_nonneg_of_verifySparsePicardFlow b7ExcessInt b7GensMasks b7FlowArcs
    b7_flow_verified hclosed
  have hterm : ∀ S : Finset (Fin 5),
      (b7ExcessInt (maskOfFinset S) : ℚ) = 83 * (setWeight w7 S - 41 / 83) := by
    intro S
    unfold b7ExcessInt setWeight w7
    have hsumS : ∑ i ∈ S, (if i = 0 then (27 / 83 : ℚ) else 14 / 83) =
        ∑ i : Fin 5, if i ∈ S then (if i = 0 then (27 / 83 : ℚ) else 14 / 83) else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [hsumS]
    have hbit0 : Nat.testBit (maskOfFinset S) 0 = decide ((0 : Fin 5) ∈ S) := by
      rw [testBit_maskOfFinset]; simp
    have hbit1 : Nat.testBit (maskOfFinset S) 1 = decide ((1 : Fin 5) ∈ S) := by
      rw [testBit_maskOfFinset]; simp
    have hbit2 : Nat.testBit (maskOfFinset S) 2 = decide ((2 : Fin 5) ∈ S) := by
      rw [testBit_maskOfFinset]; simp
    have hbit3 : Nat.testBit (maskOfFinset S) 3 = decide ((3 : Fin 5) ∈ S) := by
      rw [testBit_maskOfFinset]; simp
    have hbit4 : Nat.testBit (maskOfFinset S) 4 = decide ((4 : Fin 5) ∈ S) := by
      rw [testBit_maskOfFinset]; simp
    rw [hbit0, hbit1, hbit2, hbit3, hbit4, Fin.sum_univ_five]
    have h10 : (1 : Fin 5) ≠ 0 := by decide
    have h20 : (2 : Fin 5) ≠ 0 := by decide
    have h30 : (3 : Fin 5) ≠ 0 := by decide
    have h40 : (4 : Fin 5) ≠ 0 := by decide
    simp only [decide_eq_true_eq, ↓reduceIte, h10, h20, h30, h40]
    split_ifs <;> norm_num
  have hq : (0 : ℚ) ≤ ∑ S ∈ A, (b7ExcessInt (maskOfFinset S) : ℚ) := by
    rw [← Int.cast_sum]
    exact_mod_cast hint
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← weightedFreqSum_eq_sum_setWeight,
    Finset.sum_const, nsmul_eq_mul] at hq
  linarith

/-- Exact Picard minimax value `c_Mod(b_7) = 41 / 83`. -/
theorem b7_hasExactModValue : HasExactModValue b7Closure (41 / 83) :=
  ⟨b7_modLowerBound, b7_modUpperBound⟩

/-- Conceptual untouched-vertex Picard flow proof that EVERY 8-triple family on `Fin 5` has
`c_Mod ≥ 1 / 2` (covering all `C(10, 8) = 45` families uniformly). -/
theorem eight_triples_fin5_modLowerBound_half {T B : Finset (Finset (Fin 5))}
    (hT3 : ∀ S ∈ T, S.card = 3) (hTcard : T.card = 8) (hTB : T ⊆ B) (hUC : IsUnionClosed B) :
    ModLowerBound B (1 / 2) := by
  let all3 : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 3
  have hTsub : T ⊆ all3 := fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT3 S hS⟩
  have hall_card : all3.card = 10 := by decide
  let miss : Finset (Finset (Fin 5)) := all3 \ T
  have hmiss_card : miss.card = 2 := by rw [Finset.card_sdiff_of_subset hTsub, hall_card, hTcard]
  let covered : Finset (Fin 5) := miss.biUnion (fun M => Mᶜ)
  have hcov_card : covered.card ≤ 4 := by
    calc
      covered.card ≤ ∑ M ∈ miss, (Mᶜ).card := Finset.card_biUnion_le
      _ = ∑ M ∈ miss, 2 := by
        refine Finset.sum_congr rfl fun M hM => ?_
        have hM3 : M.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hM).1).2
        rw [Finset.card_compl, Fintype.card_fin, hM3]
      _ = 4 := by rw [Finset.sum_const, hmiss_card]; rfl
  have hex_v : ∃ v : Fin 5, v ∉ covered := by
    by_contra hall
    push Not at hall
    have : covered = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [this, Finset.card_univ, Fintype.card_fin] at hcov_card
    omega
  obtain ⟨v, hv⟩ := hex_v
  have h3_in_B : ∀ U : Finset (Fin 5), v ∉ U → U.card = 3 → U ∈ B := by
    intro U hvU hU3
    apply hTB
    by_contra hnotT
    have hUmiss : U ∈ miss :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hU3⟩, hnotT⟩
    exact hv (Finset.mem_biUnion.mpr ⟨U, hUmiss, Finset.mem_compl.mpr hvU⟩)
  have h4_in_B : Finset.univ.erase v ∈ B := by
    have hcard4 : (Finset.univ.erase v).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase v).card)
    have hU1 : ((Finset.univ.erase v).erase a) ∈ B :=
      h3_in_B _ (fun h => (Finset.notMem_erase v Finset.univ) (Finset.mem_erase.mp h).2)
        (by rw [Finset.card_erase_of_mem ha, hcard4])
    have hU2 : ((Finset.univ.erase v).erase b) ∈ B :=
      h3_in_B _ (fun h => (Finset.notMem_erase v Finset.univ) (Finset.mem_erase.mp h).2)
        (by rw [Finset.card_erase_of_mem hb, hcard4])
    have hunion : ((Finset.univ.erase v).erase a) ∪ ((Finset.univ.erase v).erase b) =
        Finset.univ.erase v := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (⟨_, hxv⟩ | ⟨_, hxv⟩) <;> exact hxv
      · intro hxv
        by_cases hxa : x = a
        · right; exact ⟨hxa ▸ hab, hxv⟩
        · left; exact ⟨hxa, hxv⟩
    rw [← hunion]
    exact hUC _ hU1 _ hU2
  let wv : Fin 5 → ℚ := fun u => if u = v then 0 else 1 / 4
  have hwv : IsWeightSimplex wv := by
    refine ⟨fun u => by unfold wv; split_ifs <;> norm_num, ?_⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    simp only [wv, ↓reduceIte, zero_add]
    have hconst : ∀ u ∈ Finset.univ.erase v, (if u = v then (0 : ℚ) else 1 / 4) = 1 / 4 :=
      fun u hu => by simp [(Finset.mem_erase.mp hu).1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
    norm_num
  let e4 : {u : Fin 5 // u ≠ v} ≃ Fin 4 :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique])).trans (Equiv.refl _)
  refine ⟨wv, hwv, fun A hA => ?_⟩
  let embed4 : Finset (Fin 4) → Finset (Fin 5) := fun U =>
    U.map ⟨fun i => (e4.symm i).1, fun a b h => e4.symm.injective (Subtype.ext h)⟩
  have hcard_emb : ∀ U : Finset (Fin 4), (embed4 U).card = U.card := fun U => Finset.card_map _
  have hv_not_emb : ∀ U : Finset (Fin 4), v ∉ embed4 U := by
    intro U h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    exact (e4.symm i).2 hi
  have hemb_inj : Function.Injective embed4 := by
    intro U₁ U₂ heq
    ext i
    have h := Finset.ext_iff.mp heq (e4.symm i).1
    simp only [embed4, Finset.mem_map] at h
    constructor
    · intro hi1
      obtain ⟨j, hj2, hjeq⟩ := h.mp ⟨i, hi1, rfl⟩
      have : j = i := e4.symm.injective (Subtype.ext hjeq)
      rwa [← this]
    · intro hi2
      obtain ⟨j, hj1, hjeq⟩ := h.mpr ⟨i, hi2, rfl⟩
      have : j = i := e4.symm.injective (Subtype.ext hjeq)
      rwa [← this]
  have hemb_union : ∀ U₁ U₂ : Finset (Fin 4), embed4 (U₁ ∪ U₂) = embed4 U₁ ∪ embed4 U₂ := by
    intro U₁ U₂
    ext x
    simp only [embed4, Finset.mem_map, Finset.mem_union]
    constructor
    · rintro ⟨a, h1 | h2, rfl⟩
      · exact Or.inl ⟨a, h1, rfl⟩
      · exact Or.inr ⟨a, h2, rfl⟩
    · rintro (⟨a, h, rfl⟩ | ⟨a, h, rfl⟩)
      · exact ⟨a, Or.inl h, rfl⟩
      · exact ⟨a, Or.inr h, rfl⟩
  have hemb_upper : ∀ U ∈ upperLayer 4 3, U = ∅ ∨ embed4 U ∈ B := by
    intro U hU
    rw [mem_upperLayer_iff] at hU
    rcases hU with rfl | hcard3
    · left; rfl
    · right
      have hle4 : U.card ≤ 4 := by simpa using Finset.card_le_univ U
      by_cases h3 : U.card = 3
      · exact h3_in_B (embed4 U) (hv_not_emb U) (by rw [hcard_emb, h3])
      · have h4 : U.card = 4 := by omega
        have heq_er : embed4 U = Finset.univ.erase v := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxv => hv_not_emb U (hxv ▸ hx), Finset.mem_univ _⟩
          · rw [hcard_emb, h4, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
              Fintype.card_fin]
        rw [heq_er]
        exact h4_in_B
  let A_no : Finset (Finset (Fin 4)) := Finset.univ.filter (fun U => embed4 U ∈ A)
  let A_yes : Finset (Finset (Fin 4)) := Finset.univ.filter (fun U => insert v (embed4 U) ∈ A)
  have hpart_A : ∀ S : Finset (Fin 5), ∃ U : Finset (Fin 4),
      (v ∉ S ∧ S = embed4 U) ∨ (v ∈ S ∧ S = insert v (embed4 U)) := by
    intro S
    let U : Finset (Fin 4) := Finset.univ.filter (fun i => (e4.symm i).1 ∈ S)
    have hUeq : embed4 U = S.erase v := by
      ext x
      simp only [embed4, U, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase]
      constructor
      · rintro ⟨i, hiS, rfl⟩; exact ⟨(e4.symm i).2, hiS⟩
      · rintro ⟨hxv, hxS⟩
        refine ⟨e4 ⟨x, hxv⟩, ?_, ?_⟩
        · simpa using hxS
        · exact congrArg Subtype.val (e4.symm_apply_apply ⟨x, hxv⟩)
    refine ⟨U, ?_⟩
    by_cases hvS : v ∈ S
    · right; exact ⟨hvS, by rw [hUeq, Finset.insert_erase hvS]⟩
    · left; exact ⟨hvS, by rw [hUeq, Finset.erase_eq_of_notMem hvS]⟩
  have hA_split : A = A_no.image embed4 ∪ A_yes.image (fun U => insert v (embed4 U)) := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, A_no, A_yes, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hSA
      obtain ⟨U, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := hpart_A S
      · left; exact ⟨U, hSA, rfl⟩
      · right; exact ⟨U, hSA, rfl⟩
    · rintro (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩) <;> exact hU
  have hdisj_ny : Disjoint (A_no.image embed4) (A_yes.image (fun U => insert v (embed4 U))) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨U₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨U₂, _, h2eq⟩ := Finset.mem_image.mp h2
    exact hv_not_emb U₁ (h2eq ▸ Finset.mem_insert_self v _)
  have hinj_yes : Function.Injective (fun U : Finset (Fin 4) => insert v (embed4 U)) := by
    intro U₁ U₂ heq
    apply hemb_inj
    have h1 := congrArg (fun S => S.erase v) heq
    simpa [Finset.erase_insert (hv_not_emb U₁), Finset.erase_insert (hv_not_emb U₂)] using h1
  have h4_nonneg : ∀ C : Finset (Finset (Fin 4)),
      (∀ X ∈ C, ∀ Y ∈ upperLayer 4 3, X ∪ Y ∈ C) →
      (1 / 2 : ℚ) * (C.card : ℚ) ≤ (∑ U ∈ C, (U.card : ℚ)) / 4 := by
    intro C hCclosed
    by_cases hCne : C.Nonempty
    · have h := upperLayer_uniform_modLowerBound_half (k := 4) (r := 3) (by omega) (by omega)
        ⟨hCne, hCclosed⟩
      rw [weightedFreqSum_uniformWeight] at h
      simpa using h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hCne]; simp
  have hno_closed : ∀ X ∈ A_no, ∀ Y ∈ upperLayer 4 3, X ∪ Y ∈ A_no := by
    intro X hX Y hY
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hemb_upper Y hY with rfl | hYB
    · simpa using hX.2
    · rw [hemb_union]; exact hA.2 _ hX.2 _ hYB
  have hyes_closed : ∀ X ∈ A_yes, ∀ Y ∈ upperLayer 4 3, X ∪ Y ∈ A_yes := by
    intro X hX Y hY
    rw [Finset.mem_filter] at hX ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hemb_upper Y hY with rfl | hYB
    · simpa using hX.2
    · have hu : insert v (embed4 (X ∪ Y)) = insert v (embed4 X) ∪ embed4 Y := by
        rw [hemb_union, Finset.insert_union]
      rw [hu]
      exact hA.2 _ hX.2 _ hYB
  have hno_bound := h4_nonneg A_no hno_closed
  have hyes_bound := h4_nonneg A_yes hyes_closed
  have hsw_no : ∀ U : Finset (Fin 4), setWeight wv (embed4 U) = (U.card : ℚ) / 4 := by
    intro U
    unfold setWeight wv
    have hconst : ∀ x ∈ embed4 U, (if x = v then (0 : ℚ) else 1 / 4) = 1 / 4 := by
      intro x hx
      have hxv : x ≠ v := fun h => hv_not_emb U (h ▸ hx)
      simp [hxv]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard_emb]; ring
  have hsw_yes : ∀ U : Finset (Fin 4), setWeight wv (insert v (embed4 U)) = (U.card : ℚ) / 4 := by
    intro U
    unfold setWeight
    rw [Finset.sum_insert (hv_not_emb U)]
    have hwv0 : wv v = 0 := by simp [wv]
    rw [hwv0, zero_add]
    exact hsw_no U
  rw [weightedFreqSum_eq_sum_setWeight, hA_split, Finset.card_union_of_disjoint hdisj_ny,
    Finset.sum_union hdisj_ny,
    Finset.card_image_of_injective _ hemb_inj, Finset.card_image_of_injective _ hinj_yes,
    Finset.sum_image (fun _ _ _ _ h => hemb_inj h),
    Finset.sum_image (fun _ _ _ _ h => hinj_yes h)]
  simp_rw [hsw_no, hsw_yes, ← Finset.sum_div]
  push_cast
  linarith

/-- **Theorem 1(b), Exact $\operatorname{FC}_{\operatorname{Mod}}(3, 5) = 8$:**
7 triples (`b7Triples`) achieve exact $c_{\operatorname{Mod}}(b_7) = 41/83 < 1/2$, while every
8-triple family on `Fin 5` satisfies $c_{\operatorname{Mod}} \ge 1/2$. -/
theorem fcMod_3_5_exact :
    (b7Triples.card = 7 ∧ (∀ S ∈ b7Triples, S.card = 3) ∧
      HasExactModValue b7Closure (41 / 83) ∧ ¬ ModLowerBound b7Closure (1 / 2)) ∧
    (∀ T B : Finset (Finset (Fin 5)), (∀ S ∈ T, S.card = 3) → T.card = 8 → T ⊆ B →
      IsUnionClosed B → ModLowerBound B (1 / 2)) :=
  ⟨⟨b7Triples_card,
    fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2,
    b7_hasExactModValue,
    not_modLowerBound_of_upperBound_lt b7_modUpperBound (by norm_num)⟩,
   fun _ _ hT3 hTc hTB hUC => eight_triples_fin5_modLowerBound_half hT3 hTc hTB hUC⟩

/-! ## 3. Theorem 1(c): Sparse Steiner Triple System Phase Transition (`STS(7)` vs `STS(9)`) -/

/-! ### Part 3A: Fano Plane $\operatorname{STS}(7)$ (`c_Mod = 60/121 < 1/2`, `c_Poonen = 1/2`) -/

/-- The 7 line bitmasks of the Fano plane `STS(7) = PG(2, 2)` on `Fin 7`. -/
def fanoGensMasks : List ℕ := [11, 22, 44, 88, 49, 98, 69]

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

private theorem fanoBlocks_eq_image :
    fanoBlocks = fanoGensMasks.toFinset.image (finsetOfMask 7) := by
  have h0 : finsetOfMask 7 11 = {0, 1, 3} := by decide
  have h1 : finsetOfMask 7 22 = {1, 2, 4} := by decide
  have h2 : finsetOfMask 7 44 = {2, 3, 5} := by decide
  have h3 : finsetOfMask 7 88 = {3, 4, 6} := by decide
  have h4 : finsetOfMask 7 49 = {4, 5, 0} := by decide
  have h5 : finsetOfMask 7 98 = {5, 6, 1} := by decide
  have h6 : finsetOfMask 7 69 = {6, 0, 2} := by decide
  ext S
  simp only [fanoBlocks, fanoGensMasks, Finset.mem_image, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨11, Or.inl rfl, h0⟩
    · exact ⟨22, Or.inr (Or.inl rfl), h1⟩
    · exact ⟨44, Or.inr (Or.inr (Or.inl rfl)), h2⟩
    · exact ⟨88, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h3⟩
    · exact ⟨49, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h4⟩
    · exact ⟨98, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h5⟩
    · exact ⟨69, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), h6⟩
  · rintro ⟨g, rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))

private theorem fanoGens_lt : ∀ g ∈ fanoGensMasks, g < 128 := by decide

private theorem fanoBlocks_card : fanoBlocks.card = 7 := by
  rw [fanoBlocks_eq_image, Finset.card_image_of_injOn]
  · decide
  · intro g₁ hg₁ g₂ hg₂ heq
    have h1 := fanoGens_lt g₁ (List.mem_toFinset.mp hg₁)
    have h2 := fanoGens_lt g₂ (List.mem_toFinset.mp hg₂)
    have := congrArg maskOfFinset heq
    rwa [maskOfFinset_finsetOfMask h1, maskOfFinset_finsetOfMask h2] at this

private theorem fanoBlocks_card3 : ∀ L ∈ fanoBlocks, L.card = 3 := by
  have hall : fanoGensMasks.all (fun g => natPopcount 7 g == 3) = true := by decide
  intro L hL
  rw [fanoBlocks_eq_image] at hL
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hL
  have hp : natPopcount 7 g = 3 := by
    have := (List.all_eq_true.mp hall) g (List.mem_toFinset.mp hg)
    simpa using this
  rw [← natPopcount_eq_card_finsetOfMask, hp]

private theorem fanoBlocks_inter_nonempty :
    ∀ L₁ ∈ fanoBlocks, ∀ L₂ ∈ fanoBlocks, (L₁ ∩ L₂).Nonempty := by
  have hall : fanoGensMasks.all (fun g₁ => fanoGensMasks.all (fun g₂ =>
      (List.range 7).any (fun i => Nat.testBit g₁ i && Nat.testBit g₂ i))) = true := by decide
  intro L₁ hL₁ L₂ hL₂
  rw [fanoBlocks_eq_image] at hL₁ hL₂
  obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hL₁
  obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp hL₂
  have h1 := List.all_eq_true.mp hall g₁ (List.mem_toFinset.mp hg₁)
  have h2 := List.all_eq_true.mp h1 g₂ (List.mem_toFinset.mp hg₂)
  obtain ⟨i, hi_mem, hi_bit⟩ := List.any_eq_true.mp h2
  have hi_lt : i < 7 := List.mem_range.mp hi_mem
  rw [Bool.and_eq_true] at hi_bit
  exact ⟨⟨i, hi_lt⟩, Finset.mem_inter.mpr ⟨mem_finsetOfMask.mpr hi_bit.1, mem_finsetOfMask.mpr hi_bit.2⟩⟩

private theorem fanoBlocks_pair_union :
    ∀ L₁ ∈ fanoBlocks, ∀ L₂ ∈ fanoBlocks, L₁ ≠ L₂ → (L₁ ∪ L₂).card = 5 := by
  have hall : fanoGensMasks.all (fun g₁ => fanoGensMasks.all (fun g₂ =>
      (g₁ == g₂) || (natPopcount 7 (g₁ ||| g₂) == 5))) = true := by decide
  intro L₁ hL₁ L₂ hL₂ hne
  rw [fanoBlocks_eq_image] at hL₁ hL₂
  obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hL₁
  obtain ⟨g₂, hg₂, rfl⟩ := Finset.mem_image.mp hL₂
  have hg₁m := List.mem_toFinset.mp hg₁
  have hg₂m := List.mem_toFinset.mp hg₂
  have hne_g : g₁ ≠ g₂ := fun h => hne (by rw [h])
  have h1 := List.all_eq_true.mp hall g₁ hg₁m
  have h2 := List.all_eq_true.mp h1 g₂ hg₂m
  simp only [Bool.or_eq_true, beq_iff_eq, hne_g, false_or] at h2
  have hor_eq : finsetOfMask 7 g₁ ∪ finsetOfMask 7 g₂ = finsetOfMask 7 (g₁ ||| g₂) := by
    apply maskOfFinset_inj
    rw [maskOfFinset_union, maskOfFinset_finsetOfMask (fanoGens_lt g₁ hg₁m),
      maskOfFinset_finsetOfMask (fanoGens_lt g₂ hg₂m),
      maskOfFinset_finsetOfMask (or_lt_two_pow (fanoGens_lt g₁ hg₁m) (fanoGens_lt g₂ hg₂m))]
  rw [hor_eq, ← natPopcount_eq_card_finsetOfMask, h2]

theorem fanoHyperovals_card : fanoHyperovals.card = 7 := by
  unfold fanoHyperovals
  rw [Finset.card_image_of_injective _ compl_injective, fanoBlocks_card]

theorem fano_basic_counts :
    fanoBlocks.card = 7 ∧
    fanoClosure.card = 37 ∧
    (fanoClosure.filter (fun S => S.card = 4)).card = 0 ∧
    fanoCut121.card = 121 := by
  have hcut : fanoCut121.card = 121 := by
    unfold fanoCut121
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin, fanoHyperovals_card]
    norm_num
  have hno4 : (fanoClosure.filter (fun S => S.card = 4)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hSf, hS4⟩ := Finset.mem_filter.mp hS
    rcases Finset.mem_insert.mp hSf with rfl | hSf'
    · simp at hS4
    · rcases Finset.mem_union.mp hSf' with hblk | h5
      · have := fanoBlocks_card3 S hblk; omega
      · have := (Finset.mem_filter.mp h5).2; omega
  have hclos : fanoClosure.card = 37 := by
    let U5 : Finset (Finset (Fin 7)) := Finset.univ.filter (fun S : Finset (Fin 7) => 5 ≤ S.card)
    have hU5_eq : U5 = (Finset.univ : Finset (Fin 7)).powersetCard 5 ∪
        (Finset.univ : Finset (Fin 7)).powersetCard 6 ∪
        (Finset.univ : Finset (Fin 7)).powersetCard 7 := by
      ext S
      simp only [U5, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_powersetCard, Finset.subset_univ]
      have hle : S.card ≤ 7 := by simpa using Finset.card_le_univ S
      omega
    have hd56 : Disjoint ((Finset.univ : Finset (Fin 7)).powersetCard 5)
        ((Finset.univ : Finset (Fin 7)).powersetCard 6) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_powersetCard.mp h1).2
      have := (Finset.mem_powersetCard.mp h2).2; omega
    have hd567 : Disjoint ((Finset.univ : Finset (Fin 7)).powersetCard 5 ∪
        (Finset.univ : Finset (Fin 7)).powersetCard 6)
        ((Finset.univ : Finset (Fin 7)).powersetCard 7) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have h7 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h1 with h5 | h6
      · have := (Finset.mem_powersetCard.mp h5).2; omega
      · have := (Finset.mem_powersetCard.mp h6).2; omega
    have hU5_card : U5.card = 29 := by
      rw [hU5_eq, Finset.card_union_of_disjoint hd567, Finset.card_union_of_disjoint hd56,
        Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      decide
    have hdisj_b5 : Disjoint fanoBlocks U5 := by
      rw [Finset.disjoint_left]; intro S hb h5
      have := fanoBlocks_card3 S hb
      have := (Finset.mem_filter.mp h5).2; omega
    have h0_not : (∅ : Finset (Fin 7)) ∉ fanoBlocks ∪ U5 := by
      simp only [Finset.mem_union, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := fanoBlocks_card3 ∅ h; simp at this
      · have := (Finset.mem_filter.mp h).2; simp at this
    unfold fanoClosure
    rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hdisj_b5,
      fanoBlocks_card, hU5_card]
  exact ⟨fanoBlocks_card, hclos, hno4, hcut⟩

theorem fanoClosure_isUnionClosed : IsUnionClosed fanoClosure := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · simpa using hB
  · rcases Finset.mem_insert.mp hB with rfl | hB'
    · rw [Finset.union_empty]; exact Finset.mem_insert_of_mem hA'
    · rcases Finset.mem_union.mp hA' with hAblk | hA5
      · rcases Finset.mem_union.mp hB' with hBblk | hB5
        · by_cases hAB : A = B
          · subst hAB; rw [Finset.union_idempotent]
            exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hAblk)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                le_of_eq (fanoBlocks_pair_union A hAblk B hBblk hAB).symm⟩))
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              le_trans (Finset.mem_filter.mp hB5).2
                (Finset.card_le_card Finset.subset_union_right)⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            le_trans (Finset.mem_filter.mp hA5).2
              (Finset.card_le_card Finset.subset_union_left)⟩))

theorem fanoBlocks_subset_fanoClosure : fanoBlocks ⊆ fanoClosure :=
  fun _ hL => Finset.mem_insert_of_mem (Finset.mem_union_left _ hL)

theorem fanoClosure_generated (F : Finset (Finset (Fin 7)))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : fanoBlocks ⊆ F) :
    fanoClosure ⊆ F := by
  have h5_gen : ∀ a b : Fin 7, a ≠ b →
      ∃ L₁ ∈ fanoBlocks, ∃ L₂ ∈ fanoBlocks, L₁ ∪ L₂ = (Finset.univ.erase a).erase b := by decide
  have hcard5 : ∀ X : Finset (Fin 7), X.card = 5 → X ∈ F := by
    intro X hX5
    have hc2 : (Xᶜ).card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hX5]
    obtain ⟨a, b, hab, hXc⟩ := Finset.card_eq_two.mp hc2
    obtain ⟨L₁, hL₁, L₂, hL₂, heq⟩ := h5_gen a b hab
    have hXeq : X = (Finset.univ.erase a).erase b := by
      ext x
      have hmem : x ∈ X ↔ x ∉ Xᶜ := by simp
      rw [hmem, hXc]
      simp [and_comm]
    rw [hXeq, ← heq]
    exact hUC L₁ (hsub hL₁) L₂ (hsub hL₂)
  have hcard6 : ∀ X : Finset (Fin 7), X.card = 6 → X ∈ F := by
    intro X hX6
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    have h1 : (X.erase a).card = 5 := by rw [Finset.card_erase_of_mem ha, hX6]
    have h2 : (X.erase b).card = 5 := by rw [Finset.card_erase_of_mem hb, hX6]
    have hu : X.erase a ∪ X.erase b = X := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (⟨_, hx⟩ | ⟨_, hx⟩) <;> exact hx
      · intro hx
        by_cases hxa : x = a
        · right; exact ⟨hxa ▸ hab, hx⟩
        · left; exact ⟨hxa, hx⟩
    rw [← hu]
    exact hUC _ (hcard5 _ h1) _ (hcard5 _ h2)
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS'
  · exact h0
  · rcases Finset.mem_union.mp hS' with hblk | h5
    · exact hsub hblk
    · have hge5 : 5 ≤ S.card := (Finset.mem_filter.mp h5).2
      have hle7 : S.card ≤ 7 := by simpa using Finset.card_le_univ S
      by_cases h5eq : S.card = 5
      · exact hcard5 S h5eq
      · by_cases h6eq : S.card = 6
        · exact hcard6 S h6eq
        · have h7eq : S.card = 7 := by omega
          have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h7eq)
          have hu : (Finset.univ : Finset (Fin 7)).erase 0 ∪
              (Finset.univ : Finset (Fin 7)).erase 1 = Finset.univ := by
            ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
            by_cases hx0 : x = 0
            · right; rw [hx0]; decide
            · left; exact hx0
          rw [hSu, ← hu]
          exact hUC _ (hcard6 _ (by decide)) _ (hcard6 _ (by decide))

theorem fanoCut121_isMod : IsMod fanoClosure fanoCut121 := by
  have huniv : (Finset.univ : Finset (Fin 7)) ∈ fanoCut121 := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩
    obtain ⟨L, hL, hLeq⟩ := Finset.mem_image.mp h
    have hc := congrArg Finset.card hLeq
    rw [Finset.card_compl, Fintype.card_fin, fanoBlocks_card3 L hL, Finset.card_univ,
      Fintype.card_fin] at hc
    omega
  refine ⟨⟨Finset.univ, huniv⟩, fun X hX Y hY => ?_⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hXY => ?_⟩
  obtain ⟨L, hL, hLeq⟩ := Finset.mem_image.mp hXY
  rcases Finset.mem_insert.mp hY with rfl | hY'
  · rw [Finset.union_empty] at hLeq
    exact (Finset.mem_sdiff.mp hX).2 (Finset.mem_image.mpr ⟨L, hL, hLeq⟩)
  · rcases Finset.mem_union.mp hY' with hYblk | hY5
    · obtain ⟨x, hx⟩ := fanoBlocks_inter_nonempty Y hYblk L hL
      have hxY : x ∈ Y := (Finset.mem_inter.mp hx).1
      have hxL : x ∈ L := (Finset.mem_inter.mp hx).2
      have hxLc : x ∈ Lᶜ := hLeq.symm ▸ Finset.mem_union_right X hxY
      exact (Finset.mem_compl.mp hxLc) hxL
    · have h5 : 5 ≤ (X ∪ Y).card :=
        le_trans (Finset.mem_filter.mp hY5).2 (Finset.card_le_card Finset.subset_union_right)
      have h4 : (X ∪ Y).card = 4 := by
        rw [← hLeq, Finset.card_compl, Fintype.card_fin, fanoBlocks_card3 L hL]
      omega

/-- Dual upper bound `c_Mod(STS(7)) ≤ 60 / 121 < 1 / 2` via `fanoCut121`. -/
theorem fano_modUpperBound_60_121 : ModUpperBound fanoClosure (60 / 121) := by
  refine modUpperBound_of_farkas (Finset.univ : Finset (Fin 1))
    (fun _ => fanoCut121) (fun _ => 1) (fun _ _ _ => fanoCut121_isMod)
    ⟨0, Finset.mem_univ _, by omega⟩ ?_
  intro i
  have hhyp_freq : elementFreq fanoHyperovals i = 4 := by
    have h4 : (fanoBlocks.filter (fun L => i ∉ L)).card = 4 := by revert i; decide
    unfold elementFreq fanoHyperovals
    rw [← h4]
    refine Finset.card_bij (fun H _ => Hᶜ) ?_ ?_ ?_
    · intro H hH
      obtain ⟨hHimg, hiH⟩ := Finset.mem_filter.mp hH
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hHimg
      rw [compl_compl]
      exact Finset.mem_filter.mpr ⟨hL, Finset.mem_compl.mp hiH⟩
    · intro H₁ _ H₂ _ heq; exact compl_injective heq
    · intro L hL
      obtain ⟨hLb, hiL⟩ := Finset.mem_filter.mp hL
      exact ⟨Lᶜ, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem compl hLb, Finset.mem_compl.mpr hiL⟩,
        compl_compl L⟩
  have hcompl_eq : fanoCut121ᶜ = fanoHyperovals := by
    ext S; simp [fanoCut121]
  have hsum := elementFreq_compl_add fanoCut121 i
  rw [hcompl_eq, hhyp_freq] at hsum
  have hfreq : elementFreq fanoCut121 i = 60 := by omega
  have hcard : fanoCut121.card = 121 := fano_basic_counts.2.2.2
  simp [hfreq, hcard]

/-- Balanced `ArcTree` encoding of the 125-arc pure-kernel integer Picard flow certifying
`c_Mod(STS(7)) ≥ 60 / 121`. -/
def fanoModFlowTree : ArcTree :=
  (.branch
    (.branch
      (.branch
        (.leaf [(0, 0, 257), (0, 1, 85), (0, 2, 78), (1, 1, 107), (1, 2, 64), (1, 3, 64), (1, 5, 64), (2, 2, 107), (2, 3, 64), (2, 4, 64), (2, 6, 64), (3, 2, 178), (4, 0, 107), (4, 3, 64), (4, 4, 64)])
        (.leaf [(4, 5, 64), (5, 3, 178), (6, 3, 178), (7, 2, 7), (7, 3, 50), (8, 1, 107), (8, 4, 64), (8, 5, 64), (8, 6, 64), (9, 1, 178), (10, 4, 178), (11, 1, 264), (11, 3, 50), (12, 4, 178), (13, 3, 7), (13, 4, 7)]))
      (.branch
        (.leaf [(13, 5, 43), (14, 3, 7), (14, 4, 50), (15, 3, 43), (16, 0, 107), (16, 2, 64), (16, 5, 64), (16, 6, 64), (17, 5, 178), (18, 2, 178), (19, 2, 57), (20, 5, 178), (21, 5, 57), (22, 2, 7), (22, 4, 135)])
        (.leaf [(23, 2, 43), (24, 5, 178), (25, 5, 57), (26, 4, 7), (26, 5, 7), (26, 6, 43), (27, 5, 43), (28, 5, 57), (30, 4, 42), (30, 5, 1), (31, 5, 257), (32, 0, 107), (32, 1, 64), (32, 3, 64), (32, 6, 64), (33, 1, 135)])))
    (.branch
      (.branch
        (.leaf [(33, 3, 43), (34, 6, 178), (35, 3, 57), (36, 3, 178), (37, 3, 57), (38, 3, 57), (40, 6, 178), (41, 1, 57), (42, 6, 57), (43, 3, 35), (43, 6, 8), (44, 3, 85), (44, 5, 50), (46, 3, 43), (48, 6, 178)])
        (.leaf [(49, 3, 57), (50, 6, 57), (52, 0, 57), (55, 5, 85), (56, 6, 57), (64, 0, 107), (64, 1, 64), (64, 2, 64), (64, 4, 64), (65, 1, 178), (66, 0, 36), (66, 2, 135), (66, 4, 7), (67, 1, 7), (67, 2, 50), (68, 0, 178)]))
      (.branch
        (.leaf [(69, 0, 36), (69, 2, 7), (69, 4, 7), (69, 5, 7), (70, 4, 57), (72, 0, 39), (72, 1, 54), (72, 4, 85), (73, 1, 57), (74, 4, 57), (75, 1, 56), (75, 2, 62), (76, 4, 57), (79, 2, 29), (80, 0, 178), (81, 2, 57)])
        (.leaf [(82, 2, 57), (84, 0, 57), (88, 0, 57), (91, 2, 100), (94, 2, 34), (94, 4, 20), (96, 0, 178), (97, 0, 7), (97, 1, 50), (98, 0, 50), (98, 1, 7), (100, 0, 57), (104, 1, 57), (107, 1, 50), (112, 0, 57), (124, 4, 78)]))))

def fanoModExcessInt (m : ℕ) : ℤ :=
  121 * (natPopcount 7 m : ℤ) - 420

theorem fanoMod_flow_verified :
    verifyArcTreePicardFlow 7 fanoModExcessInt fanoGensMasks fanoModFlowTree = true := by
  decide

theorem fano_modLowerBound_60_121 : ModLowerBound fanoClosure (60 / 121) := by
  refine ⟨uniformWeight 7, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
  have hgens_in : ∀ g ∈ fanoGensMasks, finsetOfMask 7 g ∈ fanoClosure := by
    have hblk : ∀ g ∈ fanoGensMasks, finsetOfMask 7 g ∈ fanoBlocks := by decide
    exact fun g hg => fanoBlocks_subset_fanoClosure (hblk g hg)
  have hclosed : ∀ g ∈ fanoGensMasks, ∀ S ∈ A, S ∪ finsetOfMask 7 g ∈ A :=
    fun g hg S hS => hA.2 S hS _ (hgens_in g hg)
  have hint := sum_eInt_nonneg_of_verifyArcTreePicardFlow fanoModExcessInt fanoGensMasks
    fanoModFlowTree fanoMod_flow_verified hclosed
  have hterm : ∀ S : Finset (Fin 7),
      fanoModExcessInt (maskOfFinset S) = 121 * (S.card : ℤ) - 420 := fun S => by
    unfold fanoModExcessInt
    rw [natPopcount_maskOfFinset]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hint
  have hq : (0 : ℚ) ≤ 121 * (∑ S ∈ A, (S.card : ℚ)) - 420 * (A.card : ℚ) := by
    have hq' : (0 : ℚ) ≤ ((121 * ∑ S ∈ A, (S.card : ℤ) - (A.card : ℤ) * 420 : ℤ) : ℚ) := by
      exact_mod_cast hint
    push_cast at hq'; linarith
  rw [weightedFreqSum_uniformWeight]
  linarith

/-- Exact Picard value `c_Mod(STS(7)) = 60 / 121 < 1 / 2`. -/
theorem fano_hasExactModValue : HasExactModValue fanoClosure (60 / 121) :=
  ⟨fano_modLowerBound_60_121, fano_modUpperBound_60_121⟩

/-- Hyperoval-pair union-closure inequality on the Fano plane: for EVERY union-closed
`A ⊆ 2^{[7]}`, `3 * m_H(A) ≤ 2 * m_2(A)`, i.e., `21 - 2 * |A_2| + 3 * |A_H| ≥ 0`. -/
theorem fano_hyperoval_pair_ineq {A : Finset (Finset (Fin 7))} (hUC : IsUnionClosed A) :
    0 ≤ (21 : ℤ) - 2 * ((A.filter (fun S => S.card = 2)).card : ℤ) +
      3 * ((A.filter (fun S => S ∈ fanoHyperovals)).card : ℤ) := by
  let P2 : Finset (Finset (Fin 7)) := (Finset.univ : Finset (Fin 7)).powersetCard 2
  let M2 : Finset (Finset (Fin 7)) := P2 \ A
  let MH : Finset (Finset (Fin 7)) := fanoHyperovals \ A
  -- Every missing hyperoval H ∈ MH misses at least 3 of its 6 2-subsets (3 disjoint pairs)!
  have hH_miss3 : ∀ H ∈ MH, 3 ≤ (M2.filter (fun P => P ⊆ H)).card := by
    intro H hH
    have hH_hyp : H ∈ fanoHyperovals := (Finset.mem_sdiff.mp hH).1
    have hH_notA : H ∉ A := (Finset.mem_sdiff.mp hH).2
    have hH_card : H.card = 4 := by
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hH_hyp
      rw [Finset.card_compl, Fintype.card_fin, fanoBlocks_card3 L hL]
    have h6 : (H.powersetCard 2).card = 6 := by rw [Finset.card_powersetCard, hH_card]; decide
    -- Complement map P ↦ H \ P on H.powersetCard 2 maps P ∈ A into P' ∈ M2!
    have hinj : ((H.powersetCard 2).filter (fun P => P ∈ A)).card ≤
        ((H.powersetCard 2).filter (fun P => P ∉ A)).card := by
      refine Finset.card_le_card_of_injOn (fun P => H \ P) ?_ ?_
      · intro P hP
        have ⟨hPp, hPA⟩ := Finset.mem_filter.mp hP
        have ⟨hPH, hP2⟩ := Finset.mem_powersetCard.mp hPp
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hPH, hH_card, hP2]⟩, ?_⟩
        intro hcompA
        have hu : P ∪ (H \ P) = H := Finset.union_sdiff_of_subset hPH
        exact hH_notA (hu ▸ hUC P hPA (H \ P) hcompA)
      · intro P₁ hP₁ P₂ hP₂ heq
        dsimp only at heq
        have h1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP₁).1).1
        have h2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP₂).1).1
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
    have hsum6 := card_filter_add_card_filter_not (H.powersetCard 2) (fun P => P ∈ A)
    have hsub_M2 : (H.powersetCard 2).filter (fun P => P ∉ A) = M2.filter (fun P => P ⊆ H) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_powersetCard, M2, P2, Finset.mem_sdiff,
        Finset.subset_univ, true_and]
      tauto
    rw [← hsub_M2]
    omega
  -- Every 2-subset P ∈ P2 lies in exactly 2 hyperovals!
  have hP_in2 : ∀ P ∈ P2, (fanoHyperovals.filter (fun H => P ⊆ H)).card = 2 := by
    have hpair_blks : ∀ a b : Fin 7, a ≠ b →
        (fanoBlocks.filter (fun L => a ∉ L ∧ b ∉ L)).card = 2 := by decide
    intro P hP
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2
    rw [← hpair_blks a b hab]
    refine Finset.card_bij (fun H _ => Hᶜ) ?_ ?_ ?_
    · intro H hH
      obtain ⟨hHimg, hPH⟩ := Finset.mem_filter.mp hH
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hHimg
      rw [compl_compl]
      refine Finset.mem_filter.mpr ⟨hL, ?_, ?_⟩
      · exact Finset.mem_compl.mp (hPH (by simp))
      · exact Finset.mem_compl.mp (hPH (by simp))
    · intro H₁ _ H₂ _ heq; exact compl_injective heq
    · intro L hL
      obtain ⟨hLb, haL, hbL⟩ := Finset.mem_filter.mp hL
      refine ⟨Lᶜ, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem compl hLb, ?_⟩, compl_compl L⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_compl.mpr haL
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_compl.mpr hbL
  -- Double count pairs (H, P) ∈ MH × M2 with P ⊆ H!
  have hdouble : 3 * MH.card ≤ 2 * M2.card := by
    calc
      3 * MH.card = ∑ _H ∈ MH, 3 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ H ∈ MH, (M2.filter (fun P => P ⊆ H)).card := Finset.sum_le_sum hH_miss3
      _ = ∑ H ∈ MH, ∑ P ∈ M2, if P ⊆ H then 1 else 0 := by simp_rw [Finset.card_filter]
      _ = ∑ P ∈ M2, ∑ H ∈ MH, if P ⊆ H then 1 else 0 := Finset.sum_comm
      _ = ∑ P ∈ M2, (MH.filter (fun H => P ⊆ H)).card := by simp_rw [← Finset.card_filter]
      _ ≤ ∑ P ∈ M2, (fanoHyperovals.filter (fun H => P ⊆ H)).card :=
          Finset.sum_le_sum fun P _ => Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
      _ = ∑ P ∈ M2, 2 := Finset.sum_congr rfl fun P hP => hP_in2 P (Finset.mem_sdiff.mp hP).1
      _ = 2 * M2.card := by simp [Finset.sum_const, mul_comm]
  have hP2_card : P2.card = 21 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hH_card_all : fanoHyperovals.card = 7 := fanoHyperovals_card
  have hM2_eq : M2.card + (A.filter (fun S => S.card = 2)).card = 21 := by
    have hfilt : P2.filter (fun S => S ∈ A) = A.filter (fun S => S.card = 2) := by
      ext S; simp [P2, Finset.mem_powersetCard, and_comm]
    have hsdiff : M2 = P2.filter (fun S => S ∉ A) := by ext S; simp [M2]
    rw [hsdiff, ← hfilt, add_comm, card_filter_add_card_filter_not, hP2_card]
  have hMH_eq : MH.card + (A.filter (fun S => S ∈ fanoHyperovals)).card = 7 := by
    have hfilt : fanoHyperovals.filter (fun S => S ∈ A) =
        A.filter (fun S => S ∈ fanoHyperovals) := by
      ext S; simp [and_comm]
    have hsdiff : MH = fanoHyperovals.filter (fun S => S ∉ A) := by ext S; simp [MH]
    rw [hsdiff, ← hfilt, add_comm, card_filter_add_card_filter_not, hH_card_all]
  omega

/-- Pure-kernel 123-arc integer Picard flow certifying `3 * Y(A) - Z(A) ≥ 0` on `Mod(STS(7))`. -/
def fanoHypMasks : List ℕ := [116, 105, 83, 39, 78, 29, 58]

def fanoUcmExcessInt (m : ℕ) : ℤ :=
  let bc := natPopcount 7 m
  3 * (2 * (bc : ℤ) - 7) +
    (if bc = 2 then 2 else 0) -
    (if fanoHypMasks.contains m then 3 else 0) -
    (if m = 127 then 21 else 0)

def fanoUcmFlowTree : ArcTree :=
  (.branch
    (.branch
      (.branch
        (.leaf [(0, 0, 6), (0, 1, 6), (0, 2, 2), (0, 4, 4), (0, 5, 3), (1, 1, 6), (1, 2, 3), (1, 3, 3), (1, 5, 3), (2, 2, 6), (2, 3, 3), (2, 4, 3), (2, 6, 3), (3, 2, 7), (4, 0, 6)])
        (.leaf [(4, 3, 3), (4, 4, 3), (4, 5, 3), (5, 3, 7), (6, 3, 7), (7, 2, 2), (7, 3, 1), (8, 1, 6), (8, 4, 3), (8, 5, 3), (8, 6, 3), (9, 1, 7), (10, 4, 7), (11, 1, 2), (11, 2, 6)]))
      (.branch
        (.leaf [(11, 3, 1), (12, 4, 7), (13, 3, 2), (13, 4, 1), (14, 3, 2), (14, 4, 1), (15, 3, 3), (16, 0, 6), (16, 2, 3), (16, 5, 3), (16, 6, 3), (17, 2, 1), (17, 5, 6), (18, 2, 7), (19, 2, 3)])
        (.leaf [(20, 5, 7), (21, 5, 3), (22, 2, 2), (22, 4, 7), (23, 2, 3), (24, 5, 7), (25, 5, 3), (26, 4, 2), (26, 5, 1), (27, 5, 3), (28, 5, 3), (30, 4, 2), (30, 6, 1), (32, 0, 6), (32, 1, 3), (32, 3, 3)])))
    (.branch
      (.branch
        (.leaf [(32, 6, 3), (33, 1, 7), (34, 3, 1), (34, 6, 6), (35, 1, 1), (35, 3, 2), (36, 3, 7), (37, 3, 3), (38, 3, 3), (40, 6, 7), (41, 1, 3), (42, 6, 3), (43, 3, 1), (43, 6, 2), (44, 3, 3)])
        (.leaf [(44, 5, 1), (44, 6, 1), (46, 3, 3), (47, 5, 6), (48, 6, 7), (49, 3, 3), (49, 5, 2), (49, 6, 2), (50, 6, 3), (52, 0, 3), (55, 5, 6), (56, 6, 3), (64, 0, 6), (64, 1, 3), (64, 2, 3), (64, 4, 3)]))
      (.branch
        (.leaf [(65, 1, 7), (66, 2, 7), (67, 1, 2), (67, 2, 1), (68, 0, 7), (69, 0, 2), (69, 2, 1), (70, 2, 1), (70, 4, 2), (72, 0, 1), (72, 4, 6), (73, 1, 3), (74, 4, 3), (75, 1, 4), (76, 4, 3)])
        (.leaf [(80, 0, 7), (81, 0, 1), (81, 2, 2), (82, 2, 3), (84, 0, 3), (88, 2, 3), (96, 0, 7), (97, 0, 2), (97, 1, 1), (98, 1, 2), (98, 4, 1), (98, 6, 3), (100, 0, 3), (104, 1, 3), (112, 0, 3), (124, 4, 4)]))))

theorem fanoUcm_flow_verified :
    verifyArcTreePicardFlow 7 fanoUcmExcessInt fanoGensMasks fanoUcmFlowTree = true := by
  decide

/-- **Theorem 1(c), Fano `c_Poonen = 1/2` (`IsFC`):**
Combining the hyperoval-pair union-closure inequality with the 123-arc pure-kernel Picard flow
proves $c_{\text{Poonen}}(\operatorname{STS}(7)) = 1/2$ and `IsFC fanoBlocks`. -/
theorem fano_ucmLowerBound_half : UCMLowerBound fanoClosure (1 / 2) := by
  refine ⟨uniformWeight 7, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
  have hgens_in : ∀ g ∈ fanoGensMasks, finsetOfMask 7 g ∈ fanoClosure := by
    have hblk : ∀ g ∈ fanoGensMasks, finsetOfMask 7 g ∈ fanoBlocks := by decide
    exact fun g hg => fanoBlocks_subset_fanoClosure (hblk g hg)
  have hclosed : ∀ g ∈ fanoGensMasks, ∀ S ∈ A, S ∪ finsetOfMask 7 g ∈ A :=
    fun g hg S hS => hA.1.2 S hS _ (hgens_in g hg)
  have hflow := sum_eInt_nonneg_of_verifyArcTreePicardFlow fanoUcmExcessInt fanoGensMasks
    fanoUcmFlowTree fanoUcm_flow_verified hclosed
  have hineq := fano_hyperoval_pair_ineq hA.2
  have huniv_in : (Finset.univ : Finset (Fin 7)) ∈ fanoClosure :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩))
  have huniv_A : (Finset.univ : Finset (Fin 7)) ∈ A :=
    univ_mem_of_isMod_univ huniv_in hA.1
  have hhyp_iff : ∀ S : Finset (Fin 7),
      fanoHypMasks.contains (maskOfFinset S) = decide (S ∈ fanoHyperovals) := by
    have hsub_mask : ∀ m ∈ fanoHypMasks, m < 128 ∧ (127 - m) ∈ fanoGensMasks := by decide
    have hsup_mask : ∀ g ∈ fanoGensMasks, (127 - g) ∈ fanoHypMasks := by decide
    have hcompl_mask : ∀ X : Finset (Fin 7), maskOfFinset Xᶜ = 127 - maskOfFinset X := by
      intro X
      have htot : maskOfFinset X + maskOfFinset Xᶜ = 127 := by
        unfold maskOfFinset
        rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
        decide
      omega
    intro S
    rw [Bool.eq_iff_iff, List.contains_iff_mem, decide_eq_true_eq]
    constructor
    · intro hm
      have ⟨hlt, hg⟩ := hsub_mask (maskOfFinset S) hm
      have hSc_blk : Sᶜ ∈ fanoBlocks := by
        rw [fanoBlocks_eq_image]
        refine Finset.mem_image.mpr ⟨127 - maskOfFinset S, List.mem_toFinset.mpr hg, ?_⟩
        rw [← hcompl_mask S, finsetOfMask_maskOfFinset]
      exact Finset.mem_image.mpr ⟨Sᶜ, hSc_blk, compl_compl S⟩
    · intro hS
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hS
      rw [fanoBlocks_eq_image] at hL
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hL
      have hgm := List.mem_toFinset.mp hg
      rw [hcompl_mask, maskOfFinset_finsetOfMask (fanoGens_lt g hgm)]
      exact hsup_mask g hgm
  have h127_iff : ∀ S : Finset (Fin 7),
      (maskOfFinset S = 127) ↔ S = Finset.univ := by
    have h127 : maskOfFinset (Finset.univ : Finset (Fin 7)) = 127 := by decide
    intro S
    constructor
    · intro h; exact maskOfFinset_inj (h.trans h127.symm)
    · rintro rfl; exact h127
  have hsum_expand : ∑ S ∈ A, fanoUcmExcessInt (maskOfFinset S) =
      3 * (∑ S ∈ A, (2 * (S.card : ℤ) - 7)) +
      2 * ((A.filter (fun S => S.card = 2)).card : ℤ) -
      3 * ((A.filter (fun S => S ∈ fanoHyperovals)).card : ℤ) - 21 := by
    have hterm : ∀ S ∈ A, fanoUcmExcessInt (maskOfFinset S) =
        3 * (2 * (S.card : ℤ) - 7) + (if S.card = 2 then (2 : ℤ) else 0) -
        (if S ∈ fanoHyperovals then (3 : ℤ) else 0) -
        (if S = Finset.univ then (21 : ℤ) else 0) := by
      intro S _
      unfold fanoUcmExcessInt
      rw [natPopcount_maskOfFinset, hhyp_iff S]
      simp only [decide_eq_true_eq, h127_iff S]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : ∑ S ∈ A, (if S.card = 2 then (2 : ℤ) else 0) =
        2 * ((A.filter (fun S => S.card = 2)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hH : ∑ S ∈ A, (if S ∈ fanoHyperovals then (3 : ℤ) else 0) =
        3 * ((A.filter (fun S => S ∈ fanoHyperovals)).card : ℤ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    have hu : ∑ S ∈ A, (if S = Finset.univ then (21 : ℤ) else 0) = 21 := by
      rw [Finset.sum_ite_eq']
      simp [huniv_A]
    rw [h2, hH, hu]
  rw [hsum_expand] at hflow
  have hY : 0 ≤ ∑ S ∈ A, (2 * (S.card : ℤ) - 7) := by linarith
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hY
  have hq : (7 : ℚ) * (A.card : ℚ) ≤ 2 * (∑ S ∈ A, (S.card : ℚ)) := by
    have hq' : (0 : ℚ) ≤ ((2 * ∑ S ∈ A, (S.card : ℤ) - (A.card : ℤ) * 7 : ℤ) : ℚ) := by
      exact_mod_cast hY
    push_cast at hq'; linarith
  rw [weightedFreqSum_uniformWeight]
  linarith

theorem fano_hasExactUCMValue : HasExactUCMValue fanoClosure (1 / 2) :=
  ⟨fano_ucmLowerBound_half, ucmUpperBound_half fanoClosure⟩

theorem fano_isFC : IsFC fanoBlocks :=
  (isFC_iff_of_generated fanoBlocks_subset_fanoClosure fanoClosure_generated).mpr
    (isFC_of_ucmLowerBound_half fano_ucmLowerBound_half)

/-! ### Part 3B: Affine Plane $\operatorname{AG}(2, 3) = \operatorname{STS}(9)$ (`512` vertices, `c_Mod = 1/2`) -/

/-- The 12 line bitmasks of the affine plane `AG(2, 3) = STS(9)` on `Fin 9` (`𝔽_3^2`). -/
def ag23GensMasks : List ℕ := [7, 73, 273, 161, 266, 146, 98, 140, 84, 292, 56, 448]

/-- The 12 lines of `AG(2, 3) = STS(9)` as explicit 3-subsets of `Fin 9`
(identifying `i : Fin 9` with `(i / 3, i % 3) ∈ 𝔽_3^2`). -/
def ag23Blocks : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 3, 6}, {0, 4, 8}, {0, 5, 7}, {1, 3, 8}, {1, 4, 7},
   {1, 5, 6}, {2, 3, 7}, {2, 4, 6}, {2, 5, 8}, {3, 4, 5}, {6, 7, 8}}

private theorem ag23Blocks_eq_image :
    ag23Blocks = ag23GensMasks.toFinset.image (finsetOfMask 9) := by
  have h0 : finsetOfMask 9 7 = {0, 1, 2} := by decide
  have h1 : finsetOfMask 9 73 = {0, 3, 6} := by decide
  have h2 : finsetOfMask 9 273 = {0, 4, 8} := by decide
  have h3 : finsetOfMask 9 161 = {0, 5, 7} := by decide
  have h4 : finsetOfMask 9 266 = {1, 3, 8} := by decide
  have h5 : finsetOfMask 9 146 = {1, 4, 7} := by decide
  have h6 : finsetOfMask 9 98 = {1, 5, 6} := by decide
  have h7 : finsetOfMask 9 140 = {2, 3, 7} := by decide
  have h8 : finsetOfMask 9 84 = {2, 4, 6} := by decide
  have h9 : finsetOfMask 9 292 = {2, 5, 8} := by decide
  have h10 : finsetOfMask 9 56 = {3, 4, 5} := by decide
  have h11 : finsetOfMask 9 448 = {6, 7, 8} := by decide
  ext S
  simp only [ag23Blocks, ag23GensMasks, Finset.mem_image, List.mem_toFinset, List.mem_cons,
    List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨7, Or.inl rfl, h0⟩
    · exact ⟨73, Or.inr (Or.inl rfl), h1⟩
    · exact ⟨273, Or.inr (Or.inr (Or.inl rfl)), h2⟩
    · exact ⟨161, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h3⟩
    · exact ⟨266, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h4⟩
    · exact ⟨146, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h5⟩
    · exact ⟨98, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h6⟩
    · exact ⟨140, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))), h7⟩
    · exact ⟨84, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))), h8⟩
    · exact ⟨292, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))), h9⟩
    · exact ⟨56, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))), h10⟩
    · exact ⟨448, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))), h11⟩
  · rintro ⟨g, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h11))))))))))

private theorem ag23Gens_lt : ∀ g ∈ ag23GensMasks, g < 512 := by decide

theorem ag23_is_steiner_triple_system :
    ag23Blocks.card = 12 ∧
    (∀ L ∈ ag23Blocks, L.card = 3 ∧
      (∑ i ∈ L, i.1 / 3) % 3 = 0 ∧ (∑ i ∈ L, i.1 % 3) % 3 = 0) ∧
    (∀ a b : Fin 9, a ≠ b → (ag23Blocks.filter (fun L => a ∈ L ∧ b ∈ L)).card = 1) := by
  have hcard12 : ag23Blocks.card = 12 := by
    rw [ag23Blocks_eq_image, Finset.card_image_of_injOn]
    · decide
    · intro g₁ hg₁ g₂ hg₂ heq
      have h1 := ag23Gens_lt g₁ (List.mem_toFinset.mp hg₁)
      have h2 := ag23Gens_lt g₂ (List.mem_toFinset.mp hg₂)
      have := congrArg maskOfFinset heq
      rwa [maskOfFinset_finsetOfMask h1, maskOfFinset_finsetOfMask h2] at this
  have hlines : ∀ L ∈ ag23Blocks, L.card = 3 ∧
      (∑ i ∈ L, i.1 / 3) % 3 = 0 ∧ (∑ i ∈ L, i.1 % 3) % 3 = 0 := by
    intro L hL
    simp only [ag23Blocks, Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  have huniq : ∀ a b : Fin 9, a ≠ b → (ag23Blocks.filter (fun L => a ∈ L ∧ b ∈ L)).card = 1 := by
    have hmask : (List.range 9).all (fun a => (List.range 9).all (fun b =>
        (a == b) ||
        ((ag23GensMasks.toFinset.filter (fun g => Nat.testBit g a && Nat.testBit g b)).card == 1))) = true := by
      decide
    intro a b hab
    have h1 := List.all_eq_true.mp hmask a.1 (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.isLt)
    have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h2
    rw [← h2]
    refine Finset.card_bij (fun L _ => maskOfFinset L) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hLb, haL, hbL⟩ := Finset.mem_filter.mp hL
      rw [ag23Blocks_eq_image] at hLb
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hLb
      have hgm := List.mem_toFinset.mp hg
      rw [maskOfFinset_finsetOfMask (ag23Gens_lt g hgm)]
      exact Finset.mem_filter.mpr ⟨hg, (Bool.and_eq_true _ _).mpr ⟨mem_finsetOfMask.mp haL, mem_finsetOfMask.mp hbL⟩⟩
    · intro L₁ _ L₂ _ heq; exact maskOfFinset_inj heq
    · intro g hg
      obtain ⟨hgm, hbits⟩ := Finset.mem_filter.mp hg
      rw [Bool.and_eq_true] at hbits
      have hg_lt := ag23Gens_lt g (List.mem_toFinset.mp hgm)
      refine ⟨finsetOfMask 9 g, Finset.mem_filter.mpr ⟨?_, mem_finsetOfMask.mpr hbits.1,
        mem_finsetOfMask.mpr hbits.2⟩, maskOfFinset_finsetOfMask hg_lt⟩
      rw [ag23Blocks_eq_image]
      exact Finset.mem_image_of_mem _ hgm
  exact ⟨hcard12, hlines, huniq⟩

/-- Pure-kernel predicate testing whether a bitmask `m` lies in the union-closure (with `∅`)
of `ag23Blocks` (equals the bitwise OR of all generator masks contained in `m`). -/
def ag23MaskInClosure (m : ℕ) : Bool :=
  (ag23GensMasks.foldl (fun acc g => if (g &&& m) == g then acc ||| g else acc) 0) == m

/-- Exact union-closure (with `∅`) of the 12 lines of `AG(2, 3) = STS(9)` (`197` sets). -/
def ag23Closure : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S => ag23MaskInClosure (maskOfFinset S) = true)

private theorem testBit_foldl_submasks (m : ℕ) :
    ∀ (l : List ℕ) (acc i : ℕ),
      Nat.testBit (l.foldl (fun a g => if (g &&& m) == g then a ||| g else a) acc) i =
        (Nat.testBit acc i || l.any (fun g => ((g &&& m) == g) && Nat.testBit g i))
  | [], acc, i => by simp
  | g :: tl, acc, i => by
    simp only [List.foldl_cons, List.any_cons]
    rw [testBit_foldl_submasks m tl _ i]
    by_cases hg : (g &&& m) == g
    · simp only [hg, ↓reduceIte, Nat.testBit_or, Bool.true_and, Bool.or_assoc]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]

theorem mem_ag23Closure_iff {S : Finset (Fin 9)} :
    S ∈ ag23Closure ↔ ∀ x ∈ S, ∃ L ∈ ag23Blocks, x ∈ L ∧ L ⊆ S := by
  have hgens_eq : ∀ g ∈ ag23GensMasks, g < 512 ∧ finsetOfMask 9 g ∈ ag23Blocks := fun g hg =>
    ⟨ag23Gens_lt g hg, by rw [ag23Blocks_eq_image]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hg)⟩
  have hblks_eq : ∀ L ∈ ag23Blocks, maskOfFinset L ∈ ag23GensMasks := by
    intro L hL
    rw [ag23Blocks_eq_image] at hL
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hL
    have hgm := List.mem_toFinset.mp hg
    rwa [maskOfFinset_finsetOfMask (ag23Gens_lt g hgm)]
  have hsub_mask : ∀ (g : ℕ), g < 512 →
      (((g &&& maskOfFinset S) == g) = true ↔ finsetOfMask 9 g ⊆ S) := by
    intro g hg
    rw [beq_iff_eq]
    constructor
    · intro hand x hx
      have hbg : Nat.testBit g x.1 = true := mem_finsetOfMask.mp hx
      have hbm : Nat.testBit (g &&& maskOfFinset S) x.1 = true := by rw [hand]; exact hbg
      rw [Nat.testBit_and, Bool.and_eq_true] at hbm
      have htb := testBit_maskOfFinset S x.1
      rw [hbm.2] at htb
      simpa [x.isLt] using htb.symm
    · intro hsub
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and]
      by_cases hj : j < 9
      · by_cases hbg : Nat.testBit g j = true
        · have hxS : (⟨j, hj⟩ : Fin 9) ∈ S := hsub (mem_finsetOfMask.mpr hbg)
          have hbm : Nat.testBit (maskOfFinset S) j = true := by
            rw [testBit_maskOfFinset]; simp [hj, hxS]
          simp [hbg, hbm]
        · have hbgf : Nat.testBit g j = false := Bool.eq_false_iff.mpr hbg
          simp [hbgf]
      · have hbgf : Nat.testBit g j = false :=
          Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (show g < 2 ^ 9 from hg) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hbgf]
  unfold ag23Closure ag23MaskInClosure
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [beq_iff_eq]
  constructor
  · intro heq x hx
    have hbm : Nat.testBit (maskOfFinset S) x.1 = true := by
      rw [testBit_maskOfFinset]; simp [x.isLt, hx]
    rw [← heq, testBit_foldl_submasks, Nat.zero_testBit, Bool.false_or, List.any_eq_true] at hbm
    obtain ⟨g, hgmem, hcond⟩ := hbm
    rw [Bool.and_eq_true] at hcond
    have hginfo := hgens_eq g hgmem
    exact ⟨finsetOfMask 9 g, hginfo.2, mem_finsetOfMask.mpr hcond.2,
      (hsub_mask g hginfo.1).mp hcond.1⟩
  · intro hcov
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_foldl_submasks, Nat.zero_testBit, Bool.false_or]
    by_cases hj : j < 9
    · rw [Bool.eq_iff_iff, List.any_eq_true, testBit_maskOfFinset]
      simp only [hj, ↓reduceDIte, decide_eq_true_eq]
      constructor
      · rintro ⟨g, hgmem, hcond⟩
        rw [Bool.and_eq_true] at hcond
        have hginfo := hgens_eq g hgmem
        exact (hsub_mask g hginfo.1).mp hcond.1 (mem_finsetOfMask.mpr hcond.2)
      · intro hxS
        obtain ⟨L, hLb, hxL, hLS⟩ := hcov ⟨j, hj⟩ hxS
        have hgmem := hblks_eq L hLb
        have hginfo := hgens_eq (maskOfFinset L) hgmem
        refine ⟨maskOfFinset L, hgmem, (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩⟩
        · exact (hsub_mask (maskOfFinset L) hginfo.1).mpr (by rwa [finsetOfMask_maskOfFinset])
        · rw [testBit_maskOfFinset]; simp [hj, hxL]
    · have hbmf : Nat.testBit (maskOfFinset S) j = false := by
        rw [testBit_maskOfFinset]; simp [hj]
      rw [hbmf, Bool.eq_false_iff]
      intro h
      rw [List.any_eq_true] at h
      obtain ⟨g, hgmem, hcond⟩ := h
      rw [Bool.and_eq_true] at hcond
      have hgf : Nat.testBit g j = false :=
        Nat.testBit_lt_two_pow
          (lt_of_lt_of_le (show g < 2 ^ 9 from (hgens_eq g hgmem).1)
            (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [hgf] at hcond
      exact Bool.false_ne_true hcond.2

theorem ag23Closure_isUnionClosed : IsUnionClosed ag23Closure := by
  intro A hA B hB
  rw [mem_ag23Closure_iff] at hA hB ⊢
  intro x hx
  rcases Finset.mem_union.mp hx with hxA | hxB
  · obtain ⟨L, hLb, hxL, hLA⟩ := hA x hxA
    exact ⟨L, hLb, hxL, Finset.Subset.trans hLA Finset.subset_union_left⟩
  · obtain ⟨L, hLb, hxL, hLB⟩ := hB x hxB
    exact ⟨L, hLb, hxL, Finset.Subset.trans hLB Finset.subset_union_right⟩

theorem ag23Closure_generated (F : Finset (Finset (Fin 9)))
    (hUC : IsUnionClosed F) (h0 : ∅ ∈ F) (hsub : ag23Blocks ⊆ F) :
    ag23Closure ⊆ F := by
  intro S hS
  rw [mem_ag23Closure_iff] at hS
  by_cases hSne : S.Nonempty
  · choose L hLb hxL hLS using hS
    let T : Finset (Finset (Fin 9)) :=
      S.attach.image (fun p => L p.1 p.2)
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hSne
      exact ⟨L x hx, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hTsub : T ⊆ F := by
      intro U hU
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hU
      exact hsub (hLb p.1 p.2)
    have hbi : T.biUnion id = S := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, T, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨p, rfl⟩, hx⟩; exact hLS p.1 p.2 hx
      · intro hx; exact ⟨L x hx, ⟨⟨x, hx⟩, rfl⟩, hxL x hx⟩
    rw [← hbi]
    exact biUnion_subset_mem_of_isUnionClosed hUC T hTsub hTne
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; exact h0

/-- Pure-kernel certification that the exact union-closure (with `∅`) of `AG(2, 3)` has size `197`. -/
theorem ag23_closure_size_197 : ag23Closure.card = 197 := by
  have htree : (BTree.ofFn 9 (fun m => if ag23MaskInClosure m then 1 else 0)).sum = 197 := by
    decide
  rw [BTree.sum_ofFn_finset] at htree
  have hsum : ∑ S : Finset (Fin 9), (if ag23MaskInClosure (maskOfFinset S) then (1 : ℤ) else 0) =
      (ag23Closure.card : ℤ) := by
    unfold ag23Closure
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  omega

private def bt8 (a0 a1 a2 a3 a4 a5 a6 a7 : ℤ) : BTree 3 :=
  .node (.node (.node (.leaf a0) (.leaf a1)) (.node (.leaf a2) (.leaf a3)))
        (.node (.node (.leaf a4) (.leaf a5)) (.node (.leaf a6) (.leaf a7)))

private def btreeBeq : {n : ℕ} → BTree n → BTree n → Bool
  | _, .zero, .zero => true
  | 0, .leaf a, .leaf b => a == b
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => btreeBeq l₁ l₂ && btreeBeq r₁ r₂
  | _, _, _ => false

private theorem eq_of_btreeBeq : ∀ {n : ℕ} {a b : BTree n}, btreeBeq a b = true → a = b
  | _, .zero, .zero, _ => rfl
  | 0, .leaf x, .leaf y, h => by
      simp only [btreeBeq, beq_iff_eq] at h
      rw [h]
  | _ + 1, .node l₁ r₁, .node l₂ r₂, h => by
      simp only [btreeBeq, Bool.and_eq_true] at h
      rw [eq_of_btreeBeq h.1, eq_of_btreeBeq h.2]

private theorem btree_mergeAdd_assoc : ∀ {n : ℕ} (a b c : BTree n),
    (a.mergeAdd b).mergeAdd c = a.mergeAdd (b.mergeAdd c)
  | _, .zero, _, _ => rfl
  | _, .leaf _, .zero, _ => rfl
  | _, .node _ _, .zero, _ => rfl
  | _, .leaf _, .leaf _, .zero => rfl
  | _, .node _ _, .node _ _, .zero => rfl
  | 0, .leaf x, .leaf y, .leaf z => by simp [BTree.mergeAdd, Int.add_assoc]
  | _ + 1, .node l₁ r₁, .node l₂ r₂, .node l₃ r₃ => by
      simp only [BTree.mergeAdd]
      rw [btree_mergeAdd_assoc l₁ l₂ l₃, btree_mergeAdd_assoc r₁ r₂ r₃]

def ag23Q0 : ArcTree :=
  (.branch
    (.branch
      (.branch
        (.leaf [(0, 0, 6), (0, 6, 3), (1, 5, 3), (1, 6, 1), (1, 10, 3), (2, 1, 2), (2, 3, 2), (2, 7, 1), (2, 8, 1), (2, 10, 1), (3, 7, 1), (3, 8, 1), (3, 9, 1), (3, 10, 1)])
        (.leaf [(3, 11, 1), (4, 1, 1), (4, 2, 2), (4, 3, 1), (4, 4, 1), (4, 5, 2), (5, 4, 1), (5, 5, 1), (5, 6, 1), (5, 10, 1), (5, 11, 1), (6, 1, 1), (6, 2, 1), (6, 3, 1)]))
      (.branch
        (.leaf [(6, 10, 1), (6, 11, 1), (7, 10, 9), (8, 0, 1), (8, 2, 1), (8, 3, 2), (8, 5, 3), (9, 5, 1), (9, 6, 1), (9, 8, 1), (9, 9, 1), (9, 11, 1), (10, 2, 1), (10, 3, 1)])
        (.leaf [(10, 8, 1), (10, 9, 1), (10, 11, 1), (11, 8, 3), (12, 2, 1), (12, 3, 1), (12, 5, 1), (12, 6, 1), (12, 11, 1), (13, 5, 3), (14, 2, 3), (15, 3, 1), (15, 11, 1), (16, 0, 1)])))
    (.branch
      (.branch
        (.leaf [(16, 1, 2), (16, 3, 1), (16, 6, 3), (17, 4, 1), (17, 6, 1), (17, 7, 1), (17, 9, 1), (17, 11, 1), (18, 1, 2), (18, 3, 1), (18, 9, 1), (18, 11, 1), (19, 9, 3), (20, 1, 1)])
        (.leaf [(20, 3, 1), (20, 4, 1), (20, 6, 1), (20, 11, 1), (21, 6, 3), (22, 3, 3), (23, 1, 1), (23, 11, 1), (24, 0, 1), (24, 3, 1), (24, 6, 1), (24, 9, 1), (24, 11, 1), (25, 6, 3)]))
      (.branch
        (.leaf [(26, 3, 3), (27, 9, 1), (28, 3, 3), (29, 6, 1), (30, 3, 1), (32, 2, 2), (32, 4, 3), (32, 5, 1), (32, 7, 1), (33, 4, 3), (33, 8, 1), (33, 11, 1), (34, 1, 1), (34, 2, 2)])
        (.leaf [(34, 7, 1), (34, 11, 1), (35, 7, 2), (35, 11, 1), (36, 1, 3), (36, 5, 1), (36, 11, 1), (37, 4, 3), (38, 1, 3), (39, 11, 1), (40, 0, 1), (40, 2, 1), (40, 5, 1), (40, 8, 1), (40, 11, 1)]))))

def ag23Q1 : ArcTree :=
  (.branch
    (.branch
      (.branch
        (.leaf [(41, 8, 3), (42, 2, 3), (43, 8, 1), (44, 2, 3), (45, 5, 1), (46, 2, 1), (48, 0, 1), (48, 1, 1), (48, 4, 1), (48, 7, 1), (48, 11, 1), (49, 11, 3), (50, 7, 3), (51, 7, 1)])
        (.leaf [(52, 4, 3), (53, 4, 1), (54, 1, 1), (56, 11, 3), (57, 11, 4), (58, 8, 1), (58, 11, 1), (60, 6, 1), (63, 11, 6), (64, 2, 2), (64, 5, 5), (65, 4, 1), (65, 5, 2), (65, 7, 1)]))
      (.branch
        (.leaf [(65, 9, 1), (66, 2, 2), (66, 3, 1), (66, 7, 1), (66, 9, 1), (67, 7, 3), (68, 2, 2), (68, 3, 1), (68, 4, 1), (68, 5, 1), (69, 4, 3), (70, 2, 3), (71, 3, 1), (72, 2, 1)])
        (.leaf [(72, 3, 2), (72, 5, 1), (72, 9, 1), (73, 5, 3), (74, 2, 3), (75, 3, 1), (75, 9, 2), (76, 2, 3), (77, 3, 1), (77, 5, 1), (78, 2, 1), (80, 3, 2), (80, 4, 1), (80, 7, 1)])))
    (.branch
      (.branch
        (.leaf [(80, 9, 1), (81, 7, 3), (82, 3, 3), (83, 7, 1), (84, 3, 3), (85, 4, 1), (86, 3, 1), (86, 10, 1), (88, 3, 3), (89, 9, 3), (90, 3, 1), (91, 3, 1), (92, 3, 1), (93, 6, 1)])
        (.leaf [(95, 3, 1), (96, 2, 2), (96, 4, 1), (96, 5, 1), (96, 7, 1), (97, 4, 3), (98, 2, 3), (98, 7, 3), (99, 7, 2), (100, 2, 3), (101, 4, 1), (102, 2, 1), (104, 2, 3), (105, 5, 1)]))
      (.branch
        (.leaf [(106, 2, 1), (107, 11, 1), (108, 2, 1), (109, 5, 2), (112, 4, 3), (113, 4, 1), (114, 7, 4), (116, 4, 1), (120, 0, 1), (128, 0, 1), (128, 1, 1), (128, 4, 3), (128, 8, 2), (129, 4, 3)])
        (.leaf [(129, 8, 1), (129, 9, 1), (130, 1, 3), (130, 2, 1), (130, 9, 1), (131, 8, 3), (132, 2, 3), (132, 4, 1), (132, 6, 1), (133, 4, 3), (134, 2, 3), (135, 6, 1), (135, 10, 1), (136, 2, 3), (136, 6, 1)]))))

def ag23Q2 : ArcTree :=
  (.branch
    (.branch
      (.branch
        (.leaf [(136, 9, 1), (137, 6, 2), (137, 9, 1), (138, 2, 3), (139, 8, 1), (140, 2, 3), (141, 6, 1), (142, 2, 1), (142, 8, 1), (144, 1, 3), (144, 4, 1), (144, 9, 1), (145, 9, 3), (146, 9, 3)])
        (.leaf [(147, 6, 1), (147, 9, 3), (148, 4, 3), (149, 4, 1), (150, 1, 1), (150, 6, 2), (152, 6, 3), (153, 6, 1), (154, 8, 1), (154, 9, 3), (156, 6, 1), (160, 2, 2), (160, 4, 2), (160, 8, 1)]))
      (.branch
        (.leaf [(161, 4, 3), (162, 2, 3), (163, 8, 3), (164, 1, 2), (164, 4, 1), (165, 4, 2), (166, 1, 1), (168, 2, 3), (169, 8, 3), (170, 2, 1), (172, 2, 1), (172, 8, 1), (176, 4, 3), (177, 4, 2)])
        (.leaf [(178, 1, 1), (178, 8, 1), (180, 1, 1), (184, 0, 1), (192, 0, 4), (192, 10, 1), (193, 4, 3), (194, 2, 3), (195, 9, 1), (196, 2, 3), (197, 4, 1), (198, 2, 1), (199, 10, 3), (200, 2, 3)])))
    (.branch
      (.branch
        (.leaf [(201, 9, 2), (202, 2, 1), (203, 9, 2), (204, 2, 1), (208, 4, 3), (209, 4, 1), (210, 7, 1), (210, 9, 5), (211, 9, 1), (212, 4, 1), (212, 10, 2), (216, 0, 1), (217, 9, 2), (224, 0, 1)])
        (.leaf [(224, 4, 2), (225, 4, 1), (226, 2, 1), (228, 2, 1), (232, 0, 1), (233, 9, 1), (240, 0, 1), (241, 4, 1), (243, 7, 1), (256, 6, 3), (256, 7, 4), (257, 6, 4), (257, 7, 1), (258, 3, 4)]))
      (.branch
        (.leaf [(258, 8, 1), (259, 3, 1), (259, 6, 2), (260, 1, 4), (260, 5, 1), (261, 6, 3), (262, 3, 3), (263, 10, 1), (264, 3, 4), (264, 8, 1), (265, 3, 1), (265, 5, 2), (266, 8, 3), (267, 8, 1)])
        (.leaf [(268, 3, 2), (268, 6, 1), (269, 5, 1), (270, 3, 1), (270, 6, 1), (272, 6, 4), (272, 7, 1), (273, 6, 3), (274, 1, 3), (275, 7, 1), (276, 6, 3), (277, 6, 3), (278, 1, 1), (280, 0, 3), (281, 6, 2)]))))

def ag23Q3 : ArcTree :=
  (.branch
    (.branch
      (.branch
        (.leaf [(282, 3, 1), (283, 11, 1), (284, 3, 1), (287, 3, 3), (288, 1, 1), (288, 5, 2), (288, 7, 2), (289, 4, 3), (290, 1, 1), (290, 7, 2), (291, 7, 1), (292, 1, 3), (293, 5, 1), (294, 1, 1)])
        (.leaf [(296, 8, 3), (297, 5, 1), (298, 8, 4), (299, 8, 5), (300, 5, 1), (304, 7, 3), (305, 7, 3), (306, 1, 1), (307, 7, 1), (308, 1, 1), (312, 0, 1), (320, 0, 2), (320, 5, 2), (320, 10, 1)]))
      (.branch
        (.leaf [(321, 7, 3), (322, 3, 2), (322, 7, 1), (323, 7, 1), (324, 3, 3), (325, 5, 1), (326, 3, 1), (327, 10, 1), (328, 3, 3), (329, 5, 1), (330, 3, 1), (332, 3, 1), (333, 5, 3), (336, 7, 3)])
        (.leaf [(337, 7, 3), (338, 3, 1), (339, 3, 1), (340, 3, 1), (341, 3, 1), (344, 0, 1), (347, 3, 2), (347, 7, 1), (352, 5, 3), (353, 5, 1), (354, 7, 4), (355, 7, 5), (356, 4, 1), (360, 0, 1)])))
    (.branch
      (.branch
        (.leaf [(363, 8, 1), (368, 0, 1), (369, 7, 1), (370, 7, 3), (371, 7, 3), (384, 0, 4), (384, 10, 1), (385, 0, 2), (385, 4, 1), (386, 8, 3), (387, 8, 1), (388, 6, 3), (389, 6, 1), (390, 1, 1)])
        (.leaf [(391, 1, 1), (391, 6, 1), (391, 10, 3), (392, 5, 2), (392, 6, 1), (393, 6, 1), (394, 8, 4), (395, 8, 3), (396, 6, 1), (396, 8, 3), (396, 9, 1), (400, 6, 3), (401, 6, 1), (402, 1, 1)]))
      (.branch
        (.leaf [(404, 1, 1), (405, 6, 2), (408, 0, 1), (409, 6, 2), (410, 6, 2), (411, 6, 2), (416, 8, 3), (417, 8, 1), (418, 1, 1), (419, 8, 4), (420, 1, 1), (424, 0, 1), (425, 8, 4), (426, 8, 1)])
        (.leaf [(428, 8, 2), (428, 11, 1), (432, 0, 1), (433, 8, 1), (434, 7, 1), (448, 0, 3), (449, 10, 1), (450, 7, 1), (452, 4, 1), (456, 9, 1), (464, 0, 1), (466, 10, 2), (476, 9, 3), (480, 7, 1), (498, 7, 3)]))))

private def ag23Mid1 : BTree 9 :=
  (.node
  (.node
  (.node
    (.node (.node (.node (bt8 0 (-7) (-7) (-5) (-7) (-5) (-5) (-3)) (bt8 0 (-5) (-5) (-3) (-5) (-3) (-3) (-1))) (.node (bt8 0 (-5) (-5) (-3) (-5) (-3) (-3) (-1)) (bt8 (-5) (-3) (-3) (-1) (-3) (-1) (-1) 1))) (.node (.node (bt8 0 (-5) (-5) (-3) (-5) (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-1) (-1) 1 (-1) 1 1 3))))
    (.node (.node (.node (bt8 0 (-5) (-5) (-3) (-5) (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-1) (-1) 1 (-1) 1 1 3))) (.node (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-1) (-2) 1 (-1) 1 1 3)) (.node (bt8 0 (-1) (-1) 1 (-1) 1 1 3) (bt8 (-1) 0 1 3 0 3 3 5)))))
  (.node
    (.node (.node (.node (bt8 0 (-5) (-5) (-3) (-5) (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) (-6) (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-1) (-2) 1 (-4) 1 1 3))) (.node (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-4) (-1) 1 (-1) 1 1 3)) (.node (bt8 0 (-1) (-4) 1 (-1) 1 1 3) (bt8 (-2) 1 0 3 0 3 3 5))))
    (.node (.node (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 0 (-1) (-1) 1 (-1) 1 1 3)) (.node (bt8 0 (-1) (-3) 1 (-2) 1 1 3) (bt8 (-1) 0 0 3 0 3 3 5))) (.node (.node (bt8 0 (-2) (-2) 1 (-1) 1 1 3) (bt8 (-1) 0 0 3 0 3 3 5)) (.node (bt8 0 0 0 3 0 3 3 5) (bt8 0 3 3 5 3 5 5 7))))))
  (.node
  (.node
    (.node (.node (.node (bt8 0 (-5) (-5) (-3) (-5) (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-3) (-2) 1 (-1) 1 1 3))) (.node (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 (-3) (-1) (-3) 1 (-1) 1 1 3)) (.node (bt8 0 (-2) (-1) 1 (-3) 1 1 3) (bt8 (-4) 0 0 3 1 3 3 5))))
    (.node (.node (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 0 (-1) (-2) 1 (-1) 1 1 3)) (.node (bt8 0 (-3) (-1) 1 (-1) 1 1 3) (bt8 (-1) 0 0 3 0 3 3 5))) (.node (.node (bt8 0 (-1) (-1) 1 (-2) 1 1 3) (bt8 (-1) 0 0 3 (-2) 3 3 5)) (.node (bt8 0 0 0 3 (-1) 3 3 5) (bt8 0 3 0 5 3 5 5 7)))))
  (.node
    (.node (.node (.node (bt8 0 (-3) (-3) (-1) (-3) (-1) (-1) 0) (bt8 0 (-1) (-3) 1 (-2) 1 1 2)) (.node (bt8 0 (-1) (-4) 1 (-1) 1 1 3) (bt8 (-1) (-1) 0 3 0 3 3 5))) (.node (.node (bt8 0 (-1) (-1) 1 (-3) 1 1 3) (bt8 (-1) (-2) 0 3 (-1) 3 3 5)) (.node (bt8 0 (-1) 0 3 (-1) 3 3 5) (bt8 0 3 0 5 0 5 5 7))))
    (.node (.node (.node (bt8 0 (-1) (-1) 1 (-1) 1 1 3) (bt8 0 0 0 3 0 3 3 4)) (.node (bt8 0 0 0 3 0 3 3 4) (bt8 1 0 0 5 0 5 5 7))) (.node (.node (bt8 0 0 0 3 0 3 3 4) (bt8 0 0 0 5 0 5 5 7)) (.node (bt8 0 0 0 5 (-1) 5 5 7) (bt8 (-6) 4 4 7 4 7 7 9)))))))

private def ag23Mid2 : BTree 9 :=
  (.node
  (.node
  (.node
    (.node (.node (.node (bt8 0 (-7) 0 (-5) 0 (-5) (-5) (-3)) (bt8 0 (-5) (-5) (-3) 0 (-3) (-3) (-1))) (.node (bt8 0 (-5) (-5) (-3) 0 (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0))) (.node (.node (bt8 0 (-5) (-1) (-3) 0 (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0) (bt8 0 (-1) (-1) 1 0 1 1 0))))
    (.node (.node (.node (bt8 0 (-5) 0 (-3) 0 (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) 0 (-1) (-3) 0) (bt8 0 (-1) (-1) 1 0 0 1 3))) (.node (.node (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0) (bt8 0 (-1) (-2) 1 0 0 0 3)) (.node (bt8 0 (-1) (-1) 1 0 1 0 3) (bt8 0 0 0 3 0 3 3 5)))))
  (.node
    (.node (.node (.node (bt8 0 (-5) 0 (-3) 0 (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) 0 (-1) (-6) 0) (bt8 0 (-1) (-2) 1 0 1 0 3))) (.node (.node (bt8 0 (-3) (-3) (-4) 0 (-1) (-1) 0) (bt8 0 (-4) (-1) 1 0 0 0 3)) (.node (bt8 0 (-1) (-4) 1 0 0 0 3) (bt8 0 0 0 3 0 0 3 4))))
    (.node (.node (.node (bt8 0 (-3) 0 (-1) 0 (-1) (-1) 0) (bt8 0 (-1) (-1) 0 0 0 0 3)) (.node (bt8 0 (-1) (-3) 1 0 1 0 3) (bt8 0 0 0 3 0 3 3 5))) (.node (.node (bt8 0 (-2) (-2) 0 0 0 0 3) (bt8 0 0 0 3 0 3 0 5)) (.node (bt8 0 0 0 3 0 3 3 5) (bt8 0 0 0 5 0 4 1 7))))))
  (.node
  (.node
    (.node (.node (.node (bt8 0 (-5) 0 (-3) 0 (-3) (-3) (-1)) (bt8 0 (-3) (-3) (-1) 0 (-1) (-1) 0)) (.node (bt8 0 (-3) (-3) (-1) 0 (-3) (-1) 0) (bt8 0 (-3) (-2) 1 0 (-1) (-1) 0))) (.node (.node (bt8 0 (-3) (-3) (-1) 0 (-1) (-2) 0) (bt8 0 (-1) (-3) 1 0 1 (-1) 3)) (.node (bt8 0 (-2) (-1) (-2) 0 0 1 3) (bt8 0 0 0 3 0 0 0 1))))
    (.node (.node (.node (bt8 0 (-3) 0 (-1) 0 (-1) (-1) 0) (bt8 0 (-1) (-2) 0 0 0 0 3)) (.node (bt8 0 (-3) (-1) (-2) 0 (-1) 0 3) (bt8 0 0 0 3 0 0 0 5))) (.node (.node (bt8 0 (-1) (-1) 1 0 1 0 3) (bt8 0 0 0 3 0 3 2 5)) (.node (bt8 0 0 0 3 0 0 0 5) (bt8 0 0 0 5 0 1 4 7)))))
  (.node
    (.node (.node (.node (bt8 0 (-3) 0 (-1) 0 (-1) (-1) 0) (bt8 0 (-1) (-3) 1 0 1 0 2)) (.node (bt8 0 (-1) (-4) 0 0 (-1) (-1) 3) (bt8 0 (-1) 0 3 0 0 0 5))) (.node (.node (bt8 0 (-1) (-1) (-2) 0 0 (-2) 3) (bt8 0 (-2) 0 3 0 0 2 4)) (.node (bt8 0 (-1) 0 3 0 0 0 5) (bt8 0 0 0 5 0 3 2 7))))
    (.node (.node (.node (bt8 0 (-1) 0 1 0 1 1 3) (bt8 0 0 0 3 0 3 1 4)) (.node (bt8 0 0 0 0 0 0 0 4) (bt8 0 0 0 5 0 4 4 7))) (.node (.node (bt8 0 0 0 0 0 0 0 4) (bt8 0 0 0 5 0 2 3 7)) (.node (bt8 0 0 0 5 0 3 3 7) (bt8 0 2 1 7 0 7 4 3)))))))

private def ag23Mid3 : BTree 9 :=
  (.node
  (.node
  (.node
    (.node (.node (.node (bt8 0 0 0 (-5) 0 (-5) 0 (-3)) (bt8 0 (-5) 0 (-3) 0 (-3) 0 (-1))) (.node (bt8 0 0 0 (-3) 0 (-3) 0 (-1)) (bt8 0 (-3) 0 (-1) 0 (-1) 0 0))) (.node (.node (bt8 0 0 0 (-3) 0 (-3) 0 (-1)) (bt8 0 (-3) 0 (-1) 0 (-1) 0 0)) (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 1 0 1 0 0))))
    (.node (.node (.node (bt8 0 0 0 (-3) 0 (-3) 0 (-1)) (bt8 0 (-3) 0 (-1) 0 (-1) 0 0)) (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 0 0 0 0 3))) (.node (.node (bt8 0 0 0 (-5) 0 (-1) 0 0) (bt8 0 (-1) 0 0 0 0 0 3)) (.node (bt8 0 (-1) 0 0 0 0 0 3) (bt8 0 0 0 3 0 3 0 5)))))
  (.node
    (.node (.node (.node (bt8 0 0 0 (-3) 0 (-3) 0 (-1)) (bt8 0 (-3) 0 (-1) 0 (-4) 0 0)) (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 1 0 (-3) 0 3))) (.node (.node (bt8 0 0 0 (-4) 0 (-1) 0 0) (bt8 0 (-4) 0 (-1) 0 0 0 1)) (.node (bt8 0 (-1) 0 0 0 0 0 0) (bt8 0 0 0 0 0 0 0 4))))
    (.node (.node (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 0 0 0 0 3)) (.node (bt8 0 0 0 0 0 0 0 3) (bt8 0 0 0 0 0 0 0 0))) (.node (.node (bt8 0 0 0 0 0 0 0 3) (bt8 0 0 0 2 0 1 0 5)) (.node (bt8 0 0 0 0 0 0 0 4) (bt8 0 0 0 2 0 4 0 7))))))
  (.node
  (.node
    (.node (.node (.node (bt8 0 0 0 (-3) 0 (-3) 0 (-1)) (bt8 0 (-3) 0 (-1) 0 (-1) 0 0)) (.node (bt8 0 0 0 (-1) 0 (-3) 0 0) (bt8 0 (-3) 0 (-1) 0 (-1) 0 0))) (.node (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 (-4) 0 1 0 3)) (.node (bt8 0 0 0 (-2) 0 0 0 0) (bt8 0 0 0 0 0 0 0 1))))
    (.node (.node (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 0 0 0 0 3)) (.node (bt8 0 0 0 (-2) 0 (-1) 0 0) (bt8 0 0 0 0 0 0 0 4))) (.node (.node (bt8 0 0 0 0 0 (-3) 0 3) (bt8 0 0 0 0 0 3 0 2)) (.node (bt8 0 0 0 0 0 0 0 4) (bt8 0 0 0 4 0 1 0 5)))))
  (.node
    (.node (.node (.node (bt8 0 0 0 (-1) 0 (-1) 0 0) (bt8 0 (-1) 0 (-4) 0 (-5) 0 2)) (.node (bt8 0 0 0 0 0 (-1) 0 0) (bt8 0 (-1) 0 0 0 (-3) 0 4))) (.node (.node (bt8 0 0 0 (-2) 0 0 0 0) (bt8 0 (-2) 0 0 0 0 0 3)) (.node (bt8 0 (-1) 0 (-2) 0 (-3) 0 3) (bt8 0 0 0 2 0 1 0 6))))
    (.node (.node (.node (bt8 0 0 0 1 0 1 0 3) (bt8 0 0 0 0 0 0 0 3)) (.node (bt8 0 0 0 0 0 0 0 3) (bt8 0 0 0 2 0 1 0 6))) (.node (.node (bt8 0 0 0 0 0 0 0 3) (bt8 0 0 0 2 0 2 0 5)) (.node (bt8 0 (-3) 0 1 0 1 0 7) (bt8 0 1 0 7 0 7 0 3)))))))

/-- Balanced `ArcTree` encoding of the 452-arc pure-kernel integer Picard flow certifying
`c_Mod(AG(2, 3)) = 1/2` on all `512` vertices (staged in 4 quarters of 113 arcs). -/
def ag23FlowTree : ArcTree :=
  .branch (.branch ag23Q0 ag23Q1) (.branch ag23Q2 ag23Q3)

def ag23ExcessInt (m : ℕ) : ℤ :=
  2 * (natPopcount 9 m : ℤ) - 9

private theorem ag23_stage1 :
    btreeBeq ((BTree.ofFn 9 ag23ExcessInt).mergeAdd (ag23Q0.eval 9 ag23GensMasks)) ag23Mid1 = true := by
  decide

private theorem ag23_stage2 :
    btreeBeq (ag23Mid1.mergeAdd (ag23Q1.eval 9 ag23GensMasks)) ag23Mid2 = true := by
  decide

private theorem ag23_stage3 :
    btreeBeq (ag23Mid2.mergeAdd (ag23Q2.eval 9 ag23GensMasks)) ag23Mid3 = true := by
  decide

private theorem ag23_stage4 :
    (ag23Mid3.mergeAdd (ag23Q3.eval 9 ag23GensMasks)).allNonneg = true := by
  decide

theorem ag23_flow_verified :
    verifyArcTreePicardFlow 9 ag23ExcessInt ag23GensMasks ag23FlowTree = true := by
  have hgens : ag23GensMasks.all (fun g => decide (g < 2 ^ 9)) = true := by decide
  have hallLt : ag23FlowTree.allLt 9 = true := by decide
  have h1 := eq_of_btreeBeq ag23_stage1
  have h2 := eq_of_btreeBeq ag23_stage2
  have h3 := eq_of_btreeBeq ag23_stage3
  have hall : ((BTree.ofFn 9 ag23ExcessInt).mergeAdd (ag23FlowTree.eval 9 ag23GensMasks)).allNonneg = true := by
    unfold ag23FlowTree
    simp only [ArcTree.eval]
    rw [← btree_mergeAdd_assoc, ← btree_mergeAdd_assoc, ← btree_mergeAdd_assoc, h1, h2, h3]
    exact ag23_stage4
  unfold verifyArcTreePicardFlow
  rw [hgens, hallLt, hall]
  rfl

/-- **Theorem 1(c), Affine Plane $\operatorname{AG}(2, 3) = \operatorname{STS}(9)$ Picard `FC`:**
The 12-line affine plane on `Fin 9` achieves exact $c_{\operatorname{Mod}}(\operatorname{AG}(2, 3)) = 1/2$
(certified on all `512` vertices by the 452-arc pure-kernel `ArcTree`/`BTree 9` flow) and is
therefore `FC`. -/
theorem ag23_modLowerBound_half : ModLowerBound ag23Blocks (1 / 2) := by
  refine ⟨uniformWeight 9, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
  have hgens_in : ∀ g ∈ ag23GensMasks, finsetOfMask 9 g ∈ ag23Blocks := fun g hg => by
    rw [ag23Blocks_eq_image]; exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hg)
  have hclosed : ∀ g ∈ ag23GensMasks, ∀ S ∈ A, S ∪ finsetOfMask 9 g ∈ A :=
    fun g hg S hS => hA.2 S hS _ (hgens_in g hg)
  have hint := sum_eInt_nonneg_of_verifyArcTreePicardFlow ag23ExcessInt ag23GensMasks
    ag23FlowTree ag23_flow_verified hclosed
  have hterm : ∀ S : Finset (Fin 9),
      ag23ExcessInt (maskOfFinset S) = 2 * (S.card : ℤ) - 9 := fun S => by
    unfold ag23ExcessInt
    rw [natPopcount_maskOfFinset]
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hint
  have hq : (9 : ℚ) * (A.card : ℚ) ≤ 2 * (∑ S ∈ A, (S.card : ℚ)) := by
    have hq' : (0 : ℚ) ≤ ((2 * ∑ S ∈ A, (S.card : ℤ) - (A.card : ℤ) * 9 : ℤ) : ℚ) := by
      exact_mod_cast hint
    push_cast at hq'; linarith
  rw [weightedFreqSum_uniformWeight]
  linarith

theorem ag23_hasExactModValue : HasExactModValue ag23Blocks (1 / 2) :=
  ⟨ag23_modLowerBound_half, modUpperBound_half ag23Blocks⟩

theorem ag23_hasExactUCMValue : HasExactUCMValue ag23Blocks (1 / 2) :=
  ⟨ag23_modLowerBound_half.toUCM, ucmUpperBound_half ag23Blocks⟩

theorem ag23_isFC : IsFC ag23Blocks :=
  isFC_of_modLowerBound_half ag23_modLowerBound_half

/-- **Theorem 1(c) Combined Steiner Phase Transition Summary:**
Fano `STS(7)` has `c_Mod = 60/121 < 1/2` yet `c_Poonen = 1/2` (`IsFC`), while affine
`AG(2, 3) = STS(9)` (`12` blocks on `Fin 9`, closure size `197`) achieves `c_Mod = 1/2` (`IsFC`). -/
theorem steiner_sts7_vs_sts9_phase_transition :
    HasExactModValue fanoClosure (60 / 121) ∧
    ¬ ModLowerBound fanoClosure (1 / 2) ∧
    HasExactUCMValue fanoClosure (1 / 2) ∧
    IsFC fanoBlocks ∧
    ag23Blocks.card = 12 ∧
    HasExactModValue ag23Blocks (1 / 2) ∧
    IsFC ag23Blocks :=
  ⟨fano_hasExactModValue,
   not_modLowerBound_of_upperBound_lt fano_modUpperBound_60_121 (by norm_num),
   fano_hasExactUCMValue,
   fano_isFC,
   ag23_is_steiner_triple_system.1,
   ag23_hasExactModValue,
   ag23_isFC⟩

end FranklUnionClosed
