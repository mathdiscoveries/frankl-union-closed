/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FranklUnionClosed.Basic
public import FranklUnionClosed.PicardAndSteiner

import Mathlib.Tactic

/-!
# Theorem 2: Exact Global Floors (`c_Mod`, `c_Poonen`, `c_Poonen^+`) & Solver-Free Codimension-2 Frontier at $k = 8, 9$

Pure-kernel Lean 4 formalization of Theorem 2 (`m1-report.md` §2):

1. **Theorem 2(a) — Universal Monotonicity & Exact All-$k$ Picard Floor `2 / (k + 2)`:**
   Over all union-closed spanning bases $\mathcal{B} \subseteq 2^{[k]}$ ($\emptyset \in \mathcal{B}$,
   $U(\mathcal{B}) = [k]$, $k \ge 2$), $\mathcal{B}_0(k) = \{\emptyset, [k]\}$ achieves the global
   minimum of $c_{\operatorname{Mod}}$, $c_{\text{Poonen}}$, and $c_{\text{Poonen}}^+$, with exact
   closed form $c_{\operatorname{Mod}}(\{\emptyset, [k]\}) = \frac{2}{k + 2}$
   (`baseMin_hasExactModValue`) and **strict uniqueness** for every $k \ge 3$
   (`baseMin_unique_mod_minimizer`), alongside the boundary ties at $k = 2$ and $k = 3$.
2. **Theorem 2(b) — Exact `c_Poonen({∅, [k]})` (Wójcik $s_k$) & Empty-Free `c_Poonen^+({∅, [k]})`
   Across $k = 2, \dots, 8$:**
   All-$k$ cyclic-subcube upper bounds (`baseMin_ucmUpperBound_subcube`,
   `baseMin_ucmPlusUpperBound_subcube`, `baseMin_ucmPlusUpperBound_full`) paired with a
   zero-search pure combinatorial lower-bound engine (`baseMin_ucm_lower_of_tau_le_two` and
   `baseMin_ucm_lower_of_tau_le_five_halves`, via double-counting $e(e-1) \le 6|H|$ and outside
   fiber partitioning $O = X \setminus S_1$), certifying all `14` exact minimax values for
   $k = 2, \dots, 8$ (`minima_spectrum_k2_to_k8`).
3. **Theorem 2(c) — Solver-Free Codimension-2 Dual Certificates at $k = 8$ and $k = 9$ (+ Coatom Cutoff):**
   - **$k = 8$ (`FC(6, 8) ≥ 26`, Pulaj–Wood):** Compact pure-integer 8-to-10-subcube Farkas dual
     certificates AND 8-coatom-only certificates for all `5` non-isomorphic 3-edge missing graphs
     (`3K_2, P_3+K_2, K_{1,3}, P_4, K_3`), combined with a complete pure-kernel classification of
     all 3-edge graphs on `Fin 8` to prove `∀ T ⊆ C([8], 6), |T| = 25 → ¬ IsFC T`
     (`k8_all_25_sixSets_not_isFC`).
   - **$k = 9$ (`U_{7, 9}` Non-`FC`):** Compact **173-set** $\mathbb{Z}_9$-symmetric codimension-2
     Farkas module $\mathcal{A}_{173} = 2^{[7]} \cup \{|S| \ge 7\}$ (`9` shifts, total size `1557`,
     uniform atom degree `774`, exact ratio `86 / 173 < 1/2`, `120` fewer sets than the `293`-set
     coatom module `431 / 879` noted by `dabeeruhlaq12-cell`), certifying `¬ IsFC (upperLayer 9 7)`
     and `¬ IsFC (C([9], 7))` (`k9_u79_moduleA173_refutation`, `k9_moduleA293_comparison`).
   - **Coatom Cutoff (`k = 5` vs `k = 6`):** Analytical proof of `IsFC (upperLayer 5 4)`
     (`k5_coatoms_isFC`) versus the 6-shift 38-set coatom refutation `37 / 76 < 1/2` of
     `upperLayer 6 5` (`k6_coatoms_not_isFC`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace FranklUnionClosed

open scoped BigOperators

/-! ## 1. Theorem 2(a): Universal Monotonicity & Exact All-$k$ Picard Floor `2 / (k + 2)` -/

theorem spanning_base_monotone {k : ℕ} {B : Finset (Finset (Fin k))}
    (hUC : IsUnionClosed B) (h0 : ∅ ∈ B) (hspan : familyUniverse B = Finset.univ) :
    (∀ c, ModLowerBound (baseMin k) c → ModLowerBound B c) ∧
    (∀ c, UCMLowerBound (baseMin k) c → UCMLowerBound B c) ∧
    (∀ c, UCMPlusLowerBound (baseMin k) c → UCMPlusLowerBound B c) := by
  have hsub := baseMin_subset_of_spanning hUC h0 hspan
  exact ⟨fun _ h => h.mono hsub, fun _ h => h.mono hsub, fun _ h => h.mono hsub⟩

/-- The unique Picard minimizer `A*(k) = {∅, [k]} ∪ {{i} | i : Fin k}` of cardinality `k + 2`. -/
def picardMinWitness (k : ℕ) : Finset (Finset (Fin k)) :=
  insert ∅ (insert Finset.univ (Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))))

theorem picardMinWitness_isMod {k : ℕ} : IsMod (baseMin k) (picardMinWitness k) := by
  rw [isMod_baseMin_iff]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

theorem picardMinWitness_card {k : ℕ} (hk : 2 ≤ k) : (picardMinWitness k).card = k + 2 := by
  let S1 : Finset (Finset (Fin k)) := Finset.univ.image (fun i : Fin k => ({i} : Finset (Fin k)))
  have hS1_card : S1.card = k := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ, Fintype.card_fin]
  have huniv_not : (Finset.univ : Finset (Fin k)) ∉ S1 := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    have hc := congrArg Finset.card hi
    simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have h0_not : (∅ : Finset (Fin k)) ∉ insert Finset.univ S1 := by
    simp only [Finset.mem_insert, S1, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    refine ⟨?_, fun i hi => by have := congrArg Finset.card hi; simp at this⟩
    intro h
    have hc := congrArg Finset.card h
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
    omega
  unfold picardMinWitness
  rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem huniv_not, hS1_card]

theorem picardMinWitness_freq {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    elementFreq (picardMinWitness k) i = 2 := by
  unfold elementFreq picardMinWitness
  have heq : (insert ∅ (insert Finset.univ (Finset.univ.image (fun j : Fin k => ({j} : Finset (Fin k)))))).filter
      (fun S => i ∈ S) = {Finset.univ, {i}} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | ⟨j, rfl⟩, hiS⟩
      · simp at hiS
      · left; rfl
      · right; rw [Finset.mem_singleton.mp hiS]
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), Finset.mem_univ _⟩
      · exact ⟨Or.inr (Or.inr ⟨i, rfl⟩), Finset.mem_singleton_self _⟩
  have hne : (Finset.univ : Finset (Fin k)) ≠ {i} := by
    intro h
    have hc := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_singleton] at hc
    omega
  rw [heq, Finset.card_pair hne]

/-- Core integer excess identity for `baseMin k`: for any `A` with `[k] ∈ A`,
`∑_{S ∈ A} ((k + 2) * |S| - 2k) ≥ 0`, with explicit slack from missing `∅`, missing singletons,
and intermediate sets `2 ≤ |S| < k`. -/
private theorem baseMin_picard_excess_decomp {k : ℕ} (hk : 2 ≤ k)
    {A : Finset (Finset (Fin k))} (huniv : Finset.univ ∈ A) :
    ((if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0) +
     (((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ))) +
     4 * ((A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card : ℤ)) ≤
    ∑ S ∈ A, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) := by
  let A0 := A.filter (fun S => S.card = 0)
  let A1 := A.filter (fun S => S.card = 1)
  let Amid := A.filter (fun S => 2 ≤ S.card ∧ S.card < k)
  let Atop := A.filter (fun S => S.card = k)
  have hpart : A = A0 ∪ A1 ∪ Amid ∪ Atop := by
    ext S
    simp only [Finset.mem_union, A0, A1, Amid, Atop, Finset.mem_filter]
    constructor
    · intro hSA
      have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
      by_cases h0 : S.card = 0
      · exact Or.inl (Or.inl (Or.inl ⟨hSA, h0⟩))
      · by_cases h1 : S.card = 1
        · exact Or.inl (Or.inl (Or.inr ⟨hSA, h1⟩))
        · by_cases hlt : S.card < k
          · exact Or.inl (Or.inr ⟨hSA, by omega, hlt⟩)
          · exact Or.inr ⟨hSA, by omega⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd01m : Disjoint (A0 ∪ A1) Amid := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [Finset.mem_union, A0, A1, Amid, Finset.mem_filter] at h1 h2; omega
  have hd_top : Disjoint (A0 ∪ A1 ∪ Amid) Atop := by
    rw [Finset.disjoint_left]; intro S h1 h2
    simp only [Finset.mem_union, A0, A1, Amid, Atop, Finset.mem_filter] at h1 h2; omega
  have hsum_split :
      ∑ S ∈ A, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) =
      (∑ S ∈ A0, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ))) +
      (∑ S ∈ A1, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ))) +
      (∑ S ∈ Amid, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ))) +
      (∑ S ∈ Atop, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ))) := by
    conv_lhs => rw [hpart]
    rw [Finset.sum_union hd_top, Finset.sum_union hd01m, Finset.sum_union hd01]
  rw [hsum_split]
  have hAtop : Atop = {Finset.univ} := by
    ext S
    simp only [Atop, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hc⟩; exact Finset.eq_univ_of_card S (by simpa using hc)
    · rintro rfl; exact ⟨huniv, by simp⟩
  have hS_top : ∑ S ∈ Atop, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) = (k : ℤ) ^ 2 := by
    rw [hAtop, Finset.sum_singleton]; simp; ring
  have hA0 : A0 = if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅ := by
    ext S
    by_cases h0A : (∅ : Finset (Fin k)) ∈ A
    · simp only [h0A, ↓reduceIte, A0, Finset.mem_filter, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ h0A, h⟩⟩
    · simp only [h0A, ↓reduceIte, A0, Finset.mem_filter, Finset.card_eq_zero, Finset.notMem_empty,
        iff_false]
      rintro ⟨hSA, rfl⟩; exact h0A hSA
  have hS_0 : ∑ S ∈ A0, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) =
      -2 * (k : ℤ) + if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0 := by
    rw [hA0]
    by_cases h0A : (∅ : Finset (Fin k)) ∈ A <;> simp [h0A]
  have hS_1 : ∑ S ∈ A1, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) =
      (2 - (k : ℤ)) * (A1.card : ℤ) := by
    have hterm : ∀ S ∈ A1, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) = 2 - (k : ℤ) := by
      intro S hS; rw [(Finset.mem_filter.mp hS).2]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  have hS_mid : 4 * (Amid.card : ℤ) ≤
      ∑ S ∈ Amid, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) := by
    calc
      4 * (Amid.card : ℤ) = ∑ _S ∈ Amid, (4 : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ S ∈ Amid, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have h2 : 2 ≤ S.card := (Finset.mem_filter.mp hS).2.1
        have h2z : (2 : ℤ) ≤ (S.card : ℤ) := by exact_mod_cast h2
        have hkz : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        nlinarith
  rw [hS_top, hS_0, hS_1]
  linarith

theorem baseMin_modLowerBound {k : ℕ} (hk : 2 ≤ k) :
    ModLowerBound (baseMin k) (2 / ((k : ℚ) + 2)) := by
  refine ⟨uniformWeight k, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
  have huniv : Finset.univ ∈ A := (isMod_baseMin_iff A).mp hA
  have hdec := baseMin_picard_excess_decomp hk huniv
  have hA1_le : (A.filter (fun S => S.card = 1)).card ≤ k := by
    have hsub : A.filter (fun S => S.card = 1) ⊆ (Finset.univ : Finset (Fin k)).powersetCard 1 :=
      fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right] at hc
    exact hc
  have hnonneg_lhs : (0 : ℤ) ≤
      ((if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0) +
       (((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ))) +
       4 * ((A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card : ℤ)) := by
    have h1 : (0 : ℤ) ≤ if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0 := by
      split_ifs <;> omega
    have h2 : (0 : ℤ) ≤ ((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    have h3 : (0 : ℤ) ≤ 4 * ((A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card : ℤ) := by
      positivity
    linarith
  have hsum_nonneg : (0 : ℤ) ≤ ∑ S ∈ A, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) :=
    le_trans hnonneg_lhs hdec
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_nonneg
  have hq : (2 : ℚ) * (k : ℚ) * (A.card : ℚ) ≤ ((k : ℚ) + 2) * ∑ S ∈ A, (S.card : ℚ) := by
    have hq' : (0 : ℚ) ≤ ((((k : ℤ) + 2) * ∑ S ∈ A, (S.card : ℤ) - (A.card : ℤ) * (2 * (k : ℤ)) : ℤ) : ℚ) := by
      exact_mod_cast hsum_nonneg
    push_cast at hq'; linarith
  rw [weightedFreqSum_uniformWeight]
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hk2pos : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hk2pos hkpos]
  linarith

theorem baseMin_modUpperBound {k : ℕ} (hk : 2 ≤ k) :
    ModUpperBound (baseMin k) (2 / ((k : ℚ) + 2)) := by
  refine modUpperBound_of_farkas (Finset.univ : Finset (Fin 1))
    (fun _ => picardMinWitness k) (fun _ => 1) (fun _ _ _ => picardMinWitness_isMod)
    ⟨0, Finset.mem_univ _, by omega⟩ ?_
  intro i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Nat.cast_one, one_mul,
    picardMinWitness_freq hk i, picardMinWitness_card hk]
  have hk2 : ((k : ℚ) + 2) ≠ 0 := by positivity
  push_cast
  field_simp [hk2]
  exact le_rfl

/-- **Theorem 2(a) — Exact All-$k$ Global Picard Floor:**
For every $k \ge 2$, $c_{\operatorname{Mod}}(\{\emptyset, [k]\}) = \frac{2}{k + 2}$. -/
theorem baseMin_hasExactModValue {k : ℕ} (hk : 2 ≤ k) :
    HasExactModValue (baseMin k) (2 / ((k : ℚ) + 2)) :=
  ⟨baseMin_modLowerBound hk, baseMin_modUpperBound hk⟩

/-- **Theorem 2(a) — Strict Uniqueness for $k \ge 3$:**
Every strictly larger spanning union-closed base `B ⊃ baseMin k` ($k \ge 3$) has
$c_{\operatorname{Mod}}(B) \ge \frac{2}{k + 2} + \frac{1}{k(k + 2) 2^k} > \frac{2}{k + 2}$. -/
theorem baseMin_unique_mod_minimizer {k : ℕ} (hk : 3 ≤ k)
    {B : Finset (Finset (Fin k))} (hUC : IsUnionClosed B) (h0 : ∅ ∈ B)
    (hspan : familyUniverse B = Finset.univ) (hne : B ≠ baseMin k) :
    ModLowerBound B (2 / ((k : ℚ) + 2) + 1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k)) ∧
    ¬ HasExactModValue B (2 / ((k : ℚ) + 2)) := by
  have hsub := baseMin_subset_of_spanning hUC h0 hspan
  have hstrict_ex : ∃ B0 ∈ B, B0 ≠ ∅ ∧ B0 ≠ Finset.univ := by
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.Subset.antisymm ?_ hsub
    intro S hSB
    by_cases hS0 : S = ∅
    · rw [hS0]; exact Finset.mem_insert_self _ _
    · rw [hall S hSB (Finset.nonempty_iff_ne_empty.mpr hS0)]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨B0, hB0B, hB0_ne0, hB0_neU⟩ := hstrict_ex
  have hB0_pos : 1 ≤ B0.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0_ne0)
  have hB0_lt : B0.card < k := by
    have hle : B0.card ≤ k := by simpa using Finset.card_le_univ B0
    by_contra hge
    exact hB0_neU (Finset.eq_univ_of_card B0 (by simpa using (by omega : B0.card = k)))
  have hlo : ModLowerBound B (2 / ((k : ℚ) + 2) + 1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k)) := by
    refine ⟨uniformWeight k, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
    have huniv : Finset.univ ∈ A := (isMod_baseMin_iff A).mp (hA.anti hsub)
    have hdec := baseMin_picard_excess_decomp (by omega : 2 ≤ k) huniv
    have hA1_le : (A.filter (fun S => S.card = 1)).card ≤ k := by
      have hsub1 : A.filter (fun S => S.card = 1) ⊆ (Finset.univ : Finset (Fin k)).powersetCard 1 :=
        fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      have hc := Finset.card_le_card hsub1
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right] at hc
      exact hc
    -- Prove slack ≥ 1!
    have hslack : (1 : ℤ) ≤
        ((if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0) +
         (((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ))) +
         4 * ((A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card : ℤ)) := by
      by_cases h0A : (∅ : Finset (Fin k)) ∈ A
      · by_cases hA1_all : (A.filter (fun S => S.card = 1)).card = k
        · -- Both ∅ and all k singletons are in A! Then some set of size in [2, k-1] is in A!
          have hmid_pos : 1 ≤ (A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card := by
            by_cases hB0_2 : 2 ≤ B0.card
            · exact Finset.card_pos.mpr ⟨B0, Finset.mem_filter.mpr
                ⟨by simpa using hA.2 ∅ h0A B0 hB0B, hB0_2, hB0_lt⟩⟩
            · -- B0 = {i0} is a singleton; pick j ≠ i0, so {j} ∈ A and {j} ∪ {i0} = {i0, j} ∈ A!
              obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp (by omega : B0.card = 1)
              have hall_sing : ∀ j : Fin k, ({j} : Finset (Fin k)) ∈ A := by
                have heq : A.filter (fun S => S.card = 1) =
                    (Finset.univ : Finset (Fin k)).powersetCard 1 := by
                  refine Finset.eq_of_subset_of_card_le
                    (fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
                      (Finset.mem_filter.mp hS).2⟩) ?_
                  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                    Nat.choose_one_right, hA1_all]
                intro j
                have hmem : ({j} : Finset (Fin k)) ∈ A.filter (fun S => S.card = 1) := by
                  rw [heq]; simp [Finset.mem_powersetCard]
                exact (Finset.mem_filter.mp hmem).1
              have hex_j : ∃ j : Fin k, j ≠ i0 := by
                by_cases hi0 : i0.1 = 0
                · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
                · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
              obtain ⟨j, hji0⟩ := hex_j
              have h2in : ({j} ∪ {i0} : Finset (Fin k)) ∈ A :=
                hA.2 {j} (hall_sing j) {i0} hB0B
              have h2card : ({j} ∪ {i0} : Finset (Fin k)).card = 2 := by
                rw [Finset.union_comm, ← Finset.insert_eq, Finset.card_pair (Ne.symm hji0)]
              exact Finset.card_pos.mpr ⟨{j} ∪ {i0},
                Finset.mem_filter.mpr ⟨h2in, by omega, by omega⟩⟩
          have h1 : (0 : ℤ) ≤ if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0 := by
            split_ifs; omega
          have h2 : (0 : ℤ) ≤ ((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          omega
        · -- Missing at least one singleton: (k - 2) * (k - |A1|) ≥ 1 * 1 = 1!
          have h1 : (0 : ℤ) ≤ if (∅ : Finset (Fin k)) ∉ A then (2 * (k : ℤ)) else 0 := by
            split_ifs; omega
          have h2 : (1 : ℤ) ≤ ((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ)) := by
            have ha : (1 : ℤ) ≤ (k : ℤ) - 2 := by omega
            have hb : (1 : ℤ) ≤ (k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ) := by omega
            nlinarith
          have h3 : (0 : ℤ) ≤ 4 * ((A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card : ℤ) := by
            positivity
          linarith
      · -- Missing ∅: contributes 2k ≥ 6 ≥ 1!
        simp only [h0A, not_false_eq_true, ↓reduceIte]
        have h2 : (0 : ℤ) ≤ ((k : ℤ) - 2) * ((k : ℤ) - ((A.filter (fun S => S.card = 1)).card : ℤ)) :=
          mul_nonneg (by omega) (by omega)
        have h3 : (0 : ℤ) ≤ 4 * ((A.filter (fun S => 2 ≤ S.card ∧ S.card < k)).card : ℤ) := by
          positivity
        linarith
    have hsum_ge1 : (1 : ℤ) ≤ ∑ S ∈ A, (((k : ℤ) + 2) * (S.card : ℤ) - 2 * (k : ℤ)) :=
      le_trans hslack hdec
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum_ge1
    have hq : (2 : ℚ) * (k : ℚ) * (A.card : ℚ) + 1 ≤ ((k : ℚ) + 2) * ∑ S ∈ A, (S.card : ℚ) := by
      have hq' : (1 : ℚ) ≤ ((((k : ℤ) + 2) * ∑ S ∈ A, (S.card : ℤ) - (A.card : ℤ) * (2 * (k : ℤ)) : ℤ) : ℚ) := by
        exact_mod_cast hsum_ge1
      push_cast at hq'; linarith
    have hA_le : (A.card : ℚ) ≤ (2 : ℚ) ^ k := by
      have hnat : A.card ≤ 2 ^ k := by
        simpa [Fintype.card_finset, Fintype.card_fin] using Finset.card_le_univ A
      exact_mod_cast hnat
    have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
    have hk2pos : (0 : ℚ) < (k : ℚ) + 2 := by linarith
    have h2kpos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
    rw [weightedFreqSum_uniformWeight]
    have hden_pos : 0 < (k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k := by positivity
    have hstep : (2 / ((k : ℚ) + 2) + 1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k)) * (A.card : ℚ) ≤
        (2 * (k : ℚ) * (A.card : ℚ) + 1) / ((k : ℚ) * ((k : ℚ) + 2)) := by
      rw [add_mul]
      have hpart2 : (1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k)) * (A.card : ℚ) ≤
          1 / ((k : ℚ) * ((k : ℚ) + 2)) := by
        rw [one_div_mul_eq_div, div_le_div_iff₀ hden_pos (by positivity)]
        nlinarith
      have hpart1 : (2 / ((k : ℚ) + 2)) * (A.card : ℚ) + 1 / ((k : ℚ) * ((k : ℚ) + 2)) =
          (2 * (k : ℚ) * (A.card : ℚ) + 1) / ((k : ℚ) * ((k : ℚ) + 2)) := by
        field_simp [ne_of_gt hkpos, ne_of_gt hk2pos]
      linarith
    refine le_trans hstep ?_
    rw [div_le_div_iff₀ (by positivity) hkpos]
    nlinarith
  refine ⟨hlo, fun hex => ?_⟩
  have hle := modLowerBound_le_upperBound hlo hex.2
  have hpos : (0 : ℚ) < 1 / ((k : ℚ) * ((k : ℚ) + 2) * (2 : ℚ) ^ k) := by positivity
  linarith

/-- Boundary tie at $k = 2$: every spanning union-closed base on `Fin 2` attains
$c_{\operatorname{Mod}}(B) = 1/2$, showing why $k \ge 3$ is sharp in `baseMin_unique_mod_minimizer`. -/
theorem k2_spanning_base_mod_tie {B : Finset (Finset (Fin 2))}
    (hUC : IsUnionClosed B) (h0 : ∅ ∈ B) (hspan : familyUniverse B = Finset.univ) :
    HasExactModValue B (1 / 2) := by
  have hlo : ModLowerBound B (1 / 2) := by
    have h0' : ModLowerBound (baseMin 2) (1 / 2) := by
      convert baseMin_modLowerBound (k := 2) (by omega) using 1; norm_num
    exact h0'.mono (baseMin_subset_of_spanning hUC h0 hspan)
  exact ⟨hlo, modUpperBound_half B⟩

/-! ## 2. Theorem 2(b): Exact `c_Poonen({∅, [k]})` & `c_Poonen^+({∅, [k]})` Spectrum (`k = 2..8`) -/

/-- Cyclic `m`-element interval `{shift, shift + 1, ..., shift + m - 1} mod k` in `Fin k`. -/
def cyclicInterval (k m : ℕ) (shift : Fin k) : Finset (Fin k) :=
  (Finset.range m).image (fun r => ⟨(shift.1 + r) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) shift.isLt)⟩)

/-- Subcube module `A_{m, k}(shift) = 2^{cyclicInterval k m shift} ∪ {[k]}` in `UCM(baseMin k)`. -/
def subcubeMod (k m : ℕ) (shift : Fin k) : Finset (Finset (Fin k)) :=
  insert Finset.univ (cyclicInterval k m shift).powerset

/-- Empty-free subcube module `A^+_{m, k}(shift) = (2^{cyclicInterval k m shift} \ {∅}) ∪ {[k]}`
in `UCM_+(baseMin k)`. -/
def subcubeModPlus (k m : ℕ) (shift : Fin k) : Finset (Finset (Fin k)) :=
  insert Finset.univ ((cyclicInterval k m shift).powerset.erase ∅)

private theorem cyclicInterval_card {k m : ℕ} (hm : m ≤ k) (shift : Fin k) :
    (cyclicInterval k m shift).card = m := by
  unfold cyclicInterval
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb heq
  have ha' : a < m := Finset.mem_range.mp ha
  have hb' : b < m := Finset.mem_range.mp hb
  have hmod : (shift.1 + a) % k = (shift.1 + b) % k := congrArg Fin.val heq
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) shift.isLt
  -- Since |a - b| < m ≤ k and shift + a ≡ shift + b (mod k), we must have a = b!
  have hdiv : ∀ x y : ℕ, x < k → y < k → (shift.1 + x) % k = (shift.1 + y) % k → x = y := by
    intro x y hx hy hxy
    have hmod_x : ((shift.1 % k) + x) % k = (shift.1 + x) % k := by rw [Nat.mod_add_mod]
    have hmod_y : ((shift.1 % k) + y) % k = (shift.1 + y) % k := by rw [Nat.mod_add_mod]
    have hs : shift.1 % k < k := Nat.mod_lt _ hkpos
    rw [← hmod_x, ← hmod_y] at hxy
    by_cases h1 : shift.1 % k + x < k <;> by_cases h2 : shift.1 % k + y < k
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hxy; omega
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega : k ≤ shift.1 % k + y),
        Nat.mod_eq_of_lt (by omega : shift.1 % k + y - k < k)] at hxy
      omega
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_sub_mod (by omega : k ≤ shift.1 % k + x),
        Nat.mod_eq_of_lt (by omega : shift.1 % k + x - k < k)] at hxy
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : k ≤ shift.1 % k + x),
        Nat.mod_eq_of_lt (by omega : shift.1 % k + x - k < k),
        Nat.mod_eq_sub_mod (by omega : k ≤ shift.1 % k + y),
        Nat.mod_eq_of_lt (by omega : shift.1 % k + y - k < k)] at hxy
      omega
  exact hdiv a b (by omega) (by omega) hmod

private theorem count_shifts_mem_cyclicInterval {k m : ℕ} (hm : m ≤ k) (i : Fin k) :
    (Finset.univ.filter (fun shift : Fin k => i ∈ cyclicInterval k m shift)).card = m := by
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hbij : (Finset.univ.filter (fun shift : Fin k => i ∈ cyclicInterval k m shift)).card =
      (Finset.range m).card := by
    refine Finset.card_bij
      (fun shift _ => (i.1 + k - shift.1) % k) ?_ ?_ ?_
    · intro shift hsh
      have him := (Finset.mem_filter.mp hsh).2
      obtain ⟨r, hr, hreq⟩ := Finset.mem_image.mp him
      have hr' : r < m := Finset.mem_range.mp hr
      have hmod : (shift.1 + r) % k = i.1 := congrArg Fin.val hreq
      have hval : (i.1 + k - shift.1) % k = r := by
        have h1 : shift.1 < k := shift.isLt
        have h2 : i.1 < k := i.isLt
        by_cases hsum : shift.1 + r < k
        · rw [Nat.mod_eq_of_lt hsum] at hmod
          rw [← hmod, show shift.1 + r + k - shift.1 = r + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.mod_eq_sub_mod (by omega : k ≤ shift.1 + r),
            Nat.mod_eq_of_lt (by omega : shift.1 + r - k < k)] at hmod
          rw [← hmod, show shift.1 + r - k + k - shift.1 = r by omega,
            Nat.mod_eq_of_lt (by omega)]
      rw [hval]; exact hr
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := (Finset.mem_filter.mp hs₁).2
      have h2 := (Finset.mem_filter.mp hs₂).2
      obtain ⟨r₁, hr₁, hreq₁⟩ := Finset.mem_image.mp h1
      obtain ⟨r₂, hr₂, hreq₂⟩ := Finset.mem_image.mp h2
      have hr₁' : r₁ < m := Finset.mem_range.mp hr₁
      have hr₂' : r₂ < m := Finset.mem_range.mp hr₂
      have hm1 : (s₁.1 + r₁) % k = i.1 := congrArg Fin.val hreq₁
      have hm2 : (s₂.1 + r₂) % k = i.1 := congrArg Fin.val hreq₂
      have hcalc : ∀ (s : Fin k) (r : ℕ), r < k → (s.1 + r) % k = i.1 →
          (i.1 + k - s.1) % k = r := by
        intro s r hrk hsr
        have hs' : s.1 < k := s.isLt
        by_cases hsum : s.1 + r < k
        · rw [Nat.mod_eq_of_lt hsum] at hsr
          rw [← hsr, show s.1 + r + k - s.1 = r + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hrk]
        · rw [Nat.mod_eq_sub_mod (by omega : k ≤ s.1 + r),
            Nat.mod_eq_of_lt (by omega : s.1 + r - k < k)] at hsr
          rw [← hsr, show s.1 + r - k + k - s.1 = r by omega, Nat.mod_eq_of_lt hrk]
      have hr_eq : r₁ = r₂ := by
        rw [← hcalc s₁ r₁ (by omega) hm1, ← hcalc s₂ r₂ (by omega) hm2]; exact heq
      subst hr_eq
      apply Fin.ext
      have hs1' : s₁.1 < k := s₁.isLt
      have hs2' : s₂.1 < k := s₂.isLt
      by_cases ha : s₁.1 + r₁ < k <;> by_cases hb : s₂.1 + r₁ < k
      · rw [Nat.mod_eq_of_lt ha] at hm1; rw [Nat.mod_eq_of_lt hb] at hm2; omega
      · rw [Nat.mod_eq_of_lt ha] at hm1
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm1
        rw [Nat.mod_eq_of_lt hb] at hm2; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm1
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm2; omega
    · intro r hr
      have hr' : r < m := Finset.mem_range.mp hr
      let s : Fin k := ⟨(i.1 + k - r) % k, Nat.mod_lt _ hkpos⟩
      have hs_eq : (s.1 + r) % k = i.1 := by
        have hi' : i.1 < k := i.isLt
        by_cases hle : r ≤ i.1
        · have hsval : s.1 = i.1 - r := by
            dsimp [s]
            rw [show i.1 + k - r = (i.1 - r) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [hsval, show i.1 - r + r = i.1 by omega, Nat.mod_eq_of_lt hi']
        · have hsval : s.1 = i.1 + k - r := by
            dsimp [s]; rw [Nat.mod_eq_of_lt (by omega)]
          rw [hsval, show i.1 + k - r + r = i.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi']
      refine ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_image.mpr ⟨r, hr, Fin.ext hs_eq⟩⟩, ?_⟩
      have hs' : s.1 < k := s.isLt
      by_cases hsum : s.1 + r < k
      · rw [Nat.mod_eq_of_lt hsum] at hs_eq
        rw [← hs_eq, show s.1 + r + k - s.1 = r + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_sub_mod (by omega : k ≤ s.1 + r),
          Nat.mod_eq_of_lt (by omega : s.1 + r - k < k)] at hs_eq
        rw [← hs_eq, show s.1 + r - k + k - s.1 = r by omega, Nat.mod_eq_of_lt (by omega)]
  rw [hbij, Finset.card_range]

private theorem card_powerset_filter_mem {k : ℕ} (U : Finset (Fin k)) {i : Fin k} (hi : i ∈ U) :
    (U.powerset.filter (fun S => i ∈ S)).card = 2 ^ (U.card - 1) := by
  have hbij : (U.powerset.filter (fun S => i ∈ S)).card = ((U.erase i).powerset).card := by
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hS
      have ⟨hSp, _⟩ := Finset.mem_filter.mp hS
      rw [Finset.mem_powerset] at hSp ⊢
      exact Finset.erase_subset_erase i hSp
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2, heq]
    · intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      have hiT : i ∉ T := fun h => (Finset.notMem_erase i U) (hTsub h)
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset_iff.mpr ⟨hi, Finset.Subset.trans hTsub (Finset.erase_subset i U)⟩),
        Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem hi]

/-- **All-$k$ Wójcik Subcube Upper Bound (`∀ k ≥ 2, 1 ≤ m < k`):**
`c_Poonen({∅, [k]}) ≤ (m * 2^{m - 1} + k) / (k * (2^m + 1))`. -/
theorem baseMin_ucmUpperBound_subcube {k m : ℕ} (hk : 2 ≤ k) (_hm1 : 1 ≤ m) (hmk : m < k) :
    UCMUpperBound (baseMin k)
      (((m : ℚ) * (2 : ℚ) ^ (m - 1) + (k : ℚ)) / ((k : ℚ) * ((2 : ℚ) ^ m + 1))) := by
  refine ucmUpperBound_of_farkas (Finset.univ : Finset (Fin k))
    (subcubeMod k m) (fun _ => 1) ?_ ⟨⟨0, by omega⟩, Finset.mem_univ _, by omega⟩ ?_
  · intro shift _ _
    rw [isUCM_baseMin_iff]
    refine ⟨Finset.mem_insert_self _ _, fun A hA B hB => ?_⟩
    rcases Finset.mem_insert.mp hA with rfl | hAp
    · have hu : Finset.univ ∪ B = Finset.univ := by ext x; simp
      rw [hu]; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hB with rfl | hBp
      · have hu : A ∪ Finset.univ = Finset.univ := by ext x; simp
        rw [hu]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.mem_powerset.mp hAp) (Finset.mem_powerset.mp hBp)))
  · intro i
    have hcard : ∀ shift : Fin k, (subcubeMod k m shift).card = 2 ^ m + 1 := by
      intro shift
      unfold subcubeMod
      have huniv_not : (Finset.univ : Finset (Fin k)) ∉ (cyclicInterval k m shift).powerset := by
        intro h
        have hle := Finset.card_le_card (Finset.mem_powerset.mp h)
        rw [Finset.card_univ, Fintype.card_fin, cyclicInterval_card (le_of_lt hmk) shift] at hle
        omega
      rw [Finset.card_insert_of_notMem huniv_not, Finset.card_powerset,
        cyclicInterval_card (le_of_lt hmk) shift]
    have hfreq : ∀ shift : Fin k, elementFreq (subcubeMod k m shift) i =
        1 + if i ∈ cyclicInterval k m shift then 2 ^ (m - 1) else 0 := by
      intro shift
      unfold elementFreq subcubeMod
      have huniv_not : (Finset.univ : Finset (Fin k)) ∉ (cyclicInterval k m shift).powerset := by
        intro h
        have hle := Finset.card_le_card (Finset.mem_powerset.mp h)
        rw [Finset.card_univ, Fintype.card_fin, cyclicInterval_card (le_of_lt hmk) shift] at hle
        omega
      rw [Finset.filter_insert]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => huniv_not (Finset.mem_filter.mp h).1)]
      by_cases hi : i ∈ cyclicInterval k m shift
      · simp only [hi, ↓reduceIte]
        rw [card_powerset_filter_mem _ hi, cyclicInterval_card (le_of_lt hmk) shift]
        omega
      · simp only [hi, ↓reduceIte]
        have hemp : ((cyclicInterval k m shift).powerset.filter (fun S => i ∈ S)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          have ⟨hSp, hiS⟩ := Finset.mem_filter.mp hS
          exact hi (Finset.mem_powerset.mp hSp hiS)
        rw [hemp, Finset.card_empty]
    simp only [Nat.cast_one, one_mul, hcard, hfreq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ite, Nat.cast_zero]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      count_shifts_mem_cyclicInterval (le_of_lt hmk) i]
    have hden_ne : ((k : ℚ) * ((2 : ℚ) ^ m + 1)) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hden_ne]
    linarith

/-- **All-$k$ Empty-Free Subcube Upper Bound (`∀ k ≥ 2, 1 ≤ m < k`):**
`c_Poonen^+({∅, [k]}) ≤ (m * 2^{m - 1} + k) / (k * 2^m)`. -/
theorem baseMin_ucmPlusUpperBound_subcube {k m : ℕ} (hk : 2 ≤ k) (_hm1 : 1 ≤ m) (hmk : m < k) :
    UCMPlusUpperBound (baseMin k)
      (((m : ℚ) * (2 : ℚ) ^ (m - 1) + (k : ℚ)) / ((k : ℚ) * (2 : ℚ) ^ m)) := by
  refine ucmPlusUpperBound_of_farkas (Finset.univ : Finset (Fin k))
    (subcubeModPlus k m) (fun _ => 1) ?_ ⟨⟨0, by omega⟩, Finset.mem_univ _, by omega⟩ ?_
  · intro shift _ _
    rw [isUCMPlus_baseMin_iff]
    refine ⟨Finset.mem_insert_self _ _, fun A hA B hB => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hA with rfl | hAp
      · have hu : Finset.univ ∪ B = Finset.univ := by ext x; simp
        rw [hu]; exact Finset.mem_insert_self _ _
      · rcases Finset.mem_insert.mp hB with rfl | hBp
        · have hu : A ∪ Finset.univ = Finset.univ := by ext x; simp
          rw [hu]; exact Finset.mem_insert_self _ _
        · have ⟨hA0, hAs⟩ := Finset.mem_erase.mp hAp
          have ⟨_, hBs⟩ := Finset.mem_erase.mp hBp
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun h => hA0 (Finset.union_eq_empty.mp h).1,
             Finset.mem_powerset.mpr
               (Finset.union_subset (Finset.mem_powerset.mp hAs) (Finset.mem_powerset.mp hBs))⟩)
    · simp only [subcubeModPlus, Finset.mem_insert, Finset.mem_erase, ne_eq, not_true_eq_false,
        false_and, or_false]
      intro h
      have hc := congrArg Finset.card h
      simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin] at hc
      omega
  · intro i
    have hcard : ∀ shift : Fin k, (subcubeModPlus k m shift).card = 2 ^ m := by
      intro shift
      unfold subcubeModPlus
      have huniv_not : (Finset.univ : Finset (Fin k)) ∉ (cyclicInterval k m shift).powerset.erase ∅ := by
        intro h
        have hle := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp h).2)
        rw [Finset.card_univ, Fintype.card_fin, cyclicInterval_card (le_of_lt hmk) shift] at hle
        omega
      rw [Finset.card_insert_of_notMem huniv_not,
        Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
        Finset.card_powerset, cyclicInterval_card (le_of_lt hmk) shift]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      omega
    have hfreq : ∀ shift : Fin k, elementFreq (subcubeModPlus k m shift) i =
        1 + if i ∈ cyclicInterval k m shift then 2 ^ (m - 1) else 0 := by
      intro shift
      unfold elementFreq subcubeModPlus
      have huniv_not : (Finset.univ : Finset (Fin k)) ∉ (cyclicInterval k m shift).powerset.erase ∅ := by
        intro h
        have hle := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_erase.mp h).2)
        rw [Finset.card_univ, Fintype.card_fin, cyclicInterval_card (le_of_lt hmk) shift] at hle
        omega
      have hfilt_er : ((cyclicInterval k m shift).powerset.erase ∅).filter (fun S => i ∈ S) =
          (cyclicInterval k m shift).powerset.filter (fun S => i ∈ S) := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨fun h => by simp [h] at h2, h1⟩, h2⟩⟩
      rw [Finset.filter_insert]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.card_insert_of_notMem (fun h => huniv_not (Finset.mem_filter.mp h).1), hfilt_er]
      by_cases hi : i ∈ cyclicInterval k m shift
      · simp only [hi, ↓reduceIte]
        rw [card_powerset_filter_mem _ hi, cyclicInterval_card (le_of_lt hmk) shift]
        omega
      · simp only [hi, ↓reduceIte]
        have hemp : ((cyclicInterval k m shift).powerset.filter (fun S => i ∈ S)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          exact hi (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
        rw [hemp, Finset.card_empty]
    simp only [Nat.cast_one, one_mul, hcard, hfreq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_ite, Nat.cast_zero]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      count_shifts_mem_cyclicInterval (le_of_lt hmk) i]
    have hden_ne : ((k : ℚ) * (2 : ℚ) ^ m) ≠ 0 := by positivity
    rw [div_mul_cancel₀ _ hden_ne]
    linarith

/-- **All-$k$ Empty-Free Full-Cube Upper Bound (`∀ k ≥ 2`):**
`c_Poonen^+({∅, [k]}) ≤ 2^{k - 1} / (2^k - 1)` via `2^{[k]} \ {∅}`. -/
theorem baseMin_ucmPlusUpperBound_full {k : ℕ} (hk : 2 ≤ k) :
    UCMPlusUpperBound (baseMin k) ((2 : ℚ) ^ (k - 1) / ((2 : ℚ) ^ k - 1)) := by
  let A : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  have hA : IsUCMPlus (baseMin k) A := by
    rw [isUCMPlus_baseMin_iff]
    refine ⟨Finset.mem_erase.mpr ⟨by intro h; have := congrArg Finset.card h; simp at this; omega,
        Finset.mem_univ _⟩,
      fun X hX Y _ => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hX).1
        (Finset.union_eq_empty.mp h).1, Finset.mem_univ _⟩,
      Finset.notMem_erase _ _⟩
  refine ucmPlusUpperBound_of_farkas (Finset.univ : Finset (Fin 1)) (fun _ => A) (fun _ => 1)
    (fun _ _ _ => hA) ⟨0, Finset.mem_univ _, by omega⟩ ?_
  intro i
  have hcard : A.card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have hfreq : elementFreq A i = 2 ^ (k - 1) := by
    have heq : A.filter (fun S => i ∈ S) = Finset.univ.filter (fun S => i ∈ S) := by
      ext S; simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun h0 => by simp [h0] at h, h⟩⟩
    unfold elementFreq; rw [heq]; exact elementFreq_univ i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Nat.cast_one, one_mul,
    hcard, hfreq]
  have h1le : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  have hden_ne : (2 : ℚ) ^ k - 1 ≠ 0 := by
    have : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ k := by exact_mod_cast Nat.pow_le_pow_right (by omega) hk
    linarith
  field_simp [hden_ne]
  exact le_rfl

/-! ### Zero-Search Combinatorial Lower-Bound Engine for `baseMin k` (`k = 2..8`) -/

/-- Exact excess of the base subcube generated by `s` singletons (plus `[k]` and optional `∅`)
at uniform threshold `τ = k * c`:
`e(∅ if allowed) + (k - τ) + ∑_{j=1}^{min(s, k-1)} C(s, j) * (j - τ)`. -/
def baseSubcubeExcess (k : ℕ) (τ : ℚ) (forbidEmpty : Bool) (s : ℕ) : ℚ :=
  (if forbidEmpty then 0 else -τ) +
  ((k : ℚ) - τ) +
  ∑ j ∈ Finset.Icc 1 (min s (k - 1)), (Nat.choose s j : ℚ) * ((j : ℚ) - τ)

/-- Exact subset-excess sum over all non-empty proper subsets of `S₁` (excluding `[k]`), plus `[k]`
and optional `∅`, is bounded below by `baseSubcubeExcess`. -/
private theorem sum_base_subcube_ge {k : ℕ} (hk : 2 ≤ k) (τ : ℚ) (hτ0 : 0 ≤ τ)
    (forbidEmpty : Bool) {A : Finset (Finset (Fin k))} (hA : IsUCM (baseMin k) A)
    (hfe : forbidEmpty = true → ∅ ∉ A) :
    let S1 : Finset (Fin k) := Finset.univ.filter (fun i => ({i} : Finset (Fin k)) ∈ A)
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    Base ⊆ A ∧
    baseSubcubeExcess k τ forbidEmpty S1.card ≤ ∑ X ∈ Base, ((X.card : ℚ) - τ) := by
  intro S1 Base
  have huniv : Finset.univ ∈ A := (isUCM_baseMin_iff A).mp hA |>.1
  have hUC : IsUnionClosed A := hA.2
  have hpow_sub : ∀ T ∈ S1.powerset.erase ∅, T ∈ A := by
    intro T hT
    have ⟨hT0, hTsub⟩ := Finset.mem_erase.mp hT
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT0
    let Tsings : Finset (Finset (Fin k)) := T.image (fun i => {i})
    have hTs_sub : Tsings ⊆ A := by
      intro X hX
      obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hX
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hTsub hiT)).2
    have hbi : Tsings.biUnion id = T := by
      ext x; simp [Tsings]
    rw [← hbi]
    exact biUnion_subset_mem_of_isUnionClosed hUC Tsings hTs_sub (hTne.image _)
  have hBase_sub : Base ⊆ A := by
    intro X hX
    rcases Finset.mem_union.mp hX with h1 | h2
    · rcases Finset.mem_insert.mp h1 with rfl | h1'
      · exact huniv
      · exact hpow_sub X (Finset.mem_filter.mp h1').1
    · split_ifs at h2 with h0A
      · rw [Finset.mem_singleton.mp h2]; exact h0A
      · exact absurd h2 (Finset.notMem_empty _)
  refine ⟨hBase_sub, ?_⟩
  let P_prop : Finset (Finset (Fin k)) := (S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)
  have huniv_notP : (Finset.univ : Finset (Fin k)) ∉ P_prop := by simp [P_prop]
  have hdisj_0 : Disjoint (insert Finset.univ P_prop)
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅) := by
    split_ifs with h0A
    · rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_insert, P_prop, Finset.mem_filter, Finset.mem_erase, ne_eq,
        not_true_eq_false, false_and, or_false]
      intro h; have := congrArg Finset.card h; simp at this; omega
    · exact Finset.disjoint_empty_right _
  rw [Finset.sum_union hdisj_0, Finset.sum_insert huniv_notP]
  have hP_sum : ∑ X ∈ P_prop, ((X.card : ℚ) - τ) =
      ∑ j ∈ Finset.Icc 1 (min S1.card (k - 1)), (Nat.choose S1.card j : ℚ) * ((j : ℚ) - τ) := by
    have hcard_in : ∀ X ∈ P_prop, X.card ∈ Finset.Icc 1 (min S1.card (k - 1)) := by
      intro X hX
      have ⟨hXe, hXneU⟩ := Finset.mem_filter.mp hX
      have ⟨hXne0, hXsub⟩ := Finset.mem_erase.mp hXe
      have hpos : 1 ≤ X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXne0)
      have hleS : X.card ≤ S1.card := Finset.card_le_card (Finset.mem_powerset.mp hXsub)
      have hltk : X.card < k := by
        have hle : X.card ≤ k := by simpa using Finset.card_le_univ X
        by_contra hge
        exact hXneU (Finset.eq_univ_of_card X (by simpa using (by omega : X.card = k)))
      exact Finset.mem_Icc.mpr ⟨hpos, le_min hleS (by omega)⟩
    rw [← Finset.sum_fiberwise_of_maps_to hcard_in]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_Icc.mp hj
    have hterm : ∀ X ∈ P_prop.filter (fun X => X.card = j), ((X.card : ℚ) - τ) = (j : ℚ) - τ :=
      fun X hX => by rw [(Finset.mem_filter.mp hX).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : P_prop.filter (fun X => X.card = j) = S1.powersetCard j := by
      ext X
      simp only [P_prop, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨⟨_, hsub⟩, _⟩, rfl⟩; exact ⟨hsub, rfl⟩
      · rintro ⟨hsub, hXc⟩
        have hXne0 : X ≠ ∅ := by intro h; rw [h] at hXc; simp at hXc; omega
        have hXneU : X ≠ Finset.univ := by
          intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hXc; omega
        exact ⟨⟨⟨hXne0, hsub⟩, hXneU⟩, hXc⟩
    rw [hfilt_eq, Finset.card_powersetCard]
  rw [hP_sum]
  simp only [Finset.card_univ, Fintype.card_fin]
  unfold baseSubcubeExcess
  have h0term : (if forbidEmpty then (0 : ℚ) else -τ) ≤
      ∑ X ∈ (if (∅ : Finset (Fin k)) ∈ A then ({∅} : Finset (Finset (Fin k))) else ∅),
        ((X.card : ℚ) - τ) := by
    cases forbidEmpty
    · by_cases h0A : (∅ : Finset (Fin k)) ∈ A
      · simp [h0A]
      · simp [h0A, hτ0]
    · have hnot0 : (∅ : Finset (Fin k)) ∉ A := hfe rfl
      simp [hnot0]
  linarith

/-- Regime 1 (`τ ≤ 2`): every set outside `Base` has size `≥ 2`, hence non-negative excess. -/
private theorem baseMin_excess_nonneg_of_tau_le_two {k : ℕ} (hk : 2 ≤ k) (τ : ℚ)
    (hτ0 : 0 ≤ τ) (hτ2 : τ ≤ 2) (forbidEmpty : Bool)
    (hbase : ∀ s ≤ k, 0 ≤ baseSubcubeExcess k τ forbidEmpty s)
    {A : Finset (Finset (Fin k))} (hA : IsUCM (baseMin k) A)
    (hfe : forbidEmpty = true → ∅ ∉ A) :
    0 ≤ ∑ X ∈ A, ((X.card : ℚ) - τ) := by
  let S1 : Finset (Fin k) := Finset.univ.filter (fun i => ({i} : Finset (Fin k)) ∈ A)
  let Base : Finset (Finset (Fin k)) :=
    insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
  have ⟨hsub, hge⟩ := sum_base_subcube_ge hk τ hτ0 forbidEmpty hA hfe
  have hsplit : ∑ X ∈ A, ((X.card : ℚ) - τ) =
      (∑ X ∈ Base, ((X.card : ℚ) - τ)) + (∑ X ∈ A \ Base, ((X.card : ℚ) - τ)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
  rw [hsplit]
  have hrest : 0 ≤ ∑ X ∈ A \ Base, ((X.card : ℚ) - τ) := by
    refine Finset.sum_nonneg fun X hX => ?_
    have ⟨hXA, hXnotB⟩ := Finset.mem_sdiff.mp hX
    have hXge2 : 2 ≤ X.card := by
      by_contra hlt
      by_cases h0 : X.card = 0
      · have hXe : X = ∅ := Finset.card_eq_zero.mp h0
        subst hXe
        exact hXnotB (Finset.mem_union_right _ (by simp [hXA]))
      · have h1 : X.card = 1 := by omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        have haS1 : a ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXA⟩
        have hneU : ({a} : Finset (Fin k)) ≠ Finset.univ := by
          intro h; have := congrArg Finset.card h; simp at this; omega
        exact hXnotB (Finset.mem_union_left _ (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨by simp, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr haS1)⟩, hneU⟩)))
    have hq : (2 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast hXge2
    linarith
  have hS1le : S1.card ≤ k := by simpa using Finset.card_le_univ S1
  linarith [hbase S1.card hS1le]

/-- Double-counting lemma on a union-closed family: if `E` is the family of 2-sets in `A`
and `H = {X ∈ A | 3 ≤ |X| ∧ X ≠ univ}` (`k ≥ 5`), then `|E| * (|E| - 1) ≤ 6 * |H|`. -/
private theorem pair_union_double_count {k : ℕ} (hk : 5 ≤ k)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A) :
    let E := A.filter (fun P => P.card = 2)
    let H := A.filter (fun X => 3 ≤ X.card ∧ X ≠ Finset.univ)
    E.card * (E.card - 1) ≤ 6 * H.card := by
  intro E H
  let Pairs := (E ×ˢ E).filter (fun p => p.1 ≠ p.2)
  have hPairs_card : Pairs.card = E.card * (E.card - 1) := by
    have hdiag : (E ×ˢ E).filter (fun p => p.1 = p.2) = E.image (fun P => (P, P)) := by
      ext ⟨P₁, P₂⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨P₁, h1, rfl, rfl⟩
      · rintro ⟨P, hP, rfl, rfl⟩; exact ⟨⟨hP, hP⟩, rfl⟩
    have hsum := card_filter_add_card_filter_not (E ×ˢ E)
      (fun p : Finset (Fin k) × Finset (Fin k) => p.1 = p.2)
    rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_product] at hsum
    have hge : E.card ≤ E.card * E.card := Nat.le_mul_self E.card
    have hmul : E.card * (E.card - 1) + E.card = E.card * E.card := by
      cases hc : E.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]
    change ((E ×ˢ E).filter (fun p => ¬ p.1 = p.2)).card = E.card * (E.card - 1)
    omega
  have hmaps : ∀ p ∈ Pairs, p.1 ∪ p.2 ∈ H := by
    intro ⟨P₁, P₂⟩ hp
    dsimp only
    have ⟨hprod, hne⟩ := Finset.mem_filter.mp hp
    have ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    have ⟨h1A, h1c⟩ := Finset.mem_filter.mp h1
    have ⟨h2A, h2c⟩ := Finset.mem_filter.mp h2
    dsimp only [E] at h1c h2c
    refine Finset.mem_filter.mpr ⟨hUC P₁ h1A P₂ h2A, ?_, ?_⟩
    · have hgt : 2 < (P₁ ∪ P₂).card := by
        by_contra hle
        have h1eq : P₁ = P₁ ∪ P₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
        have h2eq : P₂ = P₁ ∪ P₂ := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        exact hne (h1eq.trans h2eq.symm)
      omega
    · intro hun
      have hle4 : (P₁ ∪ P₂).card ≤ 4 :=
        le_trans (Finset.card_union_le P₁ P₂) (by omega)
      rw [hun, Finset.card_univ, Fintype.card_fin] at hle4
      omega
  have hfib_le6 : ∀ X ∈ H, (Pairs.filter (fun p => p.1 ∪ p.2 = X)).card ≤ 6 := by
    intro X hXH
    by_cases hX3 : X.card = 3
    · have hsub : Pairs.filter (fun p => p.1 ∪ p.2 = X) ⊆
          (X.powersetCard 2 ×ˢ X.powersetCard 2).filter (fun p => p.1 ≠ p.2) := by
        intro ⟨P₁, P₂⟩ hp
        have ⟨hP, hu⟩ := Finset.mem_filter.mp hp
        have ⟨hprod, hne⟩ := Finset.mem_filter.mp hP
        have h1c := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).1).2
        have h2c := (Finset.mem_filter.mp (Finset.mem_product.mp hprod).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne⟩
        · exact Finset.mem_powersetCard.mpr ⟨hu ▸ Finset.subset_union_left, h1c⟩
        · exact Finset.mem_powersetCard.mpr ⟨hu ▸ Finset.subset_union_right, h2c⟩
      have hcard_rhs : ((X.powersetCard 2 ×ˢ X.powersetCard 2).filter (fun p => p.1 ≠ p.2)).card = 6 := by
        have h3 : (X.powersetCard 2).card = 3 := by rw [Finset.card_powersetCard, hX3]; decide
        have hdiag : (X.powersetCard 2 ×ˢ X.powersetCard 2).filter (fun p => p.1 = p.2) =
            (X.powersetCard 2).image (fun P => (P, P)) := by
          ext ⟨P₁, P₂⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image,
            Prod.mk.injEq]
          exact ⟨fun ⟨⟨h1, _⟩, he⟩ => ⟨P₁, h1, rfl, he⟩,
            fun ⟨P, hP, h1, h2⟩ => ⟨⟨h1 ▸ hP, h2 ▸ hP⟩, h1.symm.trans h2⟩⟩
        have hsum := card_filter_add_card_filter_not
          (X.powersetCard 2 ×ˢ X.powersetCard 2)
          (fun p : Finset (Fin k) × Finset (Fin k) => p.1 = p.2)
        rw [hdiag, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
          Finset.card_product, h3] at hsum
        exact (by omega : ((X.powersetCard 2 ×ˢ X.powersetCard 2).filter (fun p => ¬ p.1 = p.2)).card = 6)
      exact hcard_rhs ▸ Finset.card_le_card hsub
    · by_cases hX4 : X.card = 4
      · -- Every p = (P₁, P₂) with P₁ ∪ P₂ = X and |P₁| = |P₂| = 2 has P₂ = X \ P₁, so ≤ |C(X,2)| = 6!
        have hinj : (Pairs.filter (fun p => p.1 ∪ p.2 = X)).card ≤ (X.powersetCard 2).card := by
          refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
          · intro ⟨P₁, P₂⟩ hp
            have ⟨hP, hu⟩ := Finset.mem_filter.mp hp
            have h1c := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1).2
            exact Finset.mem_powersetCard.mpr ⟨hu ▸ Finset.subset_union_left, h1c⟩
          · intro ⟨P₁, P₂⟩ hp₁ ⟨Q₁, Q₂⟩ hp₂ hfsteq
            dsimp only at hfsteq
            subst hfsteq
            have hdisj_eq : ∀ P Q : Finset (Fin k), P.card = 2 → Q.card = 2 → P ∪ Q = X → Q = X \ P := by
              intro P Q hPc hQc hu
              have hdisj : Disjoint P Q := by
                have hadd := Finset.card_union_add_card_inter P Q
                rw [hu, hX4, hPc, hQc] at hadd
                exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
              rw [← hu, Finset.union_sdiff_cancel_left hdisj]
            have h1 := Finset.mem_filter.mp hp₁
            have h2 := Finset.mem_filter.mp hp₂
            have hP1c := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1.1).1).1).2
            have hP2c := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1.1).1).2).2
            have hQ2c := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2.1).1).2).2
            have hP2eq := hdisj_eq P₁ P₂ hP1c hP2c h1.2
            have hQ2eq := hdisj_eq P₁ Q₂ hP1c hQ2c h2.2
            rw [hP2eq, hQ2eq]
        have h6 : (X.powersetCard 2).card = 6 := by rw [Finset.card_powersetCard, hX4]; decide
        omega
      · -- |X| ≥ 5: no two 2-sets can have union X!
        have hemp : Pairs.filter (fun p => p.1 ∪ p.2 = X) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro ⟨P₁, P₂⟩ hp
          have ⟨hP, hu⟩ := Finset.mem_filter.mp hp
          have h1c : P₁.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).1).2
          have h2c : P₂.card = 2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hP).1).2).2
          have hle4 : X.card ≤ 4 := by rw [← hu]; exact le_trans (Finset.card_union_le P₁ P₂) (by omega)
          have hge3 : 3 ≤ X.card := (Finset.mem_filter.mp hXH).2.1
          omega
        rw [hemp, Finset.card_empty]; omega
  rw [← hPairs_card, Finset.card_eq_sum_card_fiberwise hmaps]
  calc
    ∑ X ∈ H, (Pairs.filter (fun p => p.1 ∪ p.2 = X)).card
      ≤ ∑ _X ∈ H, 6 := Finset.sum_le_sum hfib_le6
    _ = 6 * H.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Helper for Regime 2 (`5 ≤ k`, `2 ≤ τ ≤ 5 / 2`): outside fiber `O = X \ S₁` with `|O| ≥ 3`
has non-negative excess. -/
private theorem baseMin_fiber_O_ge3_nonneg {k : ℕ} (τ : ℚ) (hτ52 : τ ≤ 5 / 2)
    {A Base : Finset (Finset (Fin k))} {S1 O : Finset (Fin k)} (hO3 : 3 ≤ O.card) :
    0 ≤ ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
  refine Finset.sum_nonneg fun X hX => ?_
  have hOeq := (Finset.mem_filter.mp hX).2
  have hX3 : 3 ≤ X.card := by
    have hle := Finset.card_le_card (Finset.sdiff_subset (s := X) (t := S1))
    rw [hOeq] at hle; omega
  have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast hX3
  linarith

/-- Helper for Regime 2 (`5 ≤ k`, `2 ≤ τ ≤ 5 / 2`, `2 ≤ |S₁|`): outside fiber `O = X \ S₁`
with `|O| = 2` has non-negative excess. -/
private theorem baseMin_fiber_O_eq2_nonneg {k : ℕ} (hk : 5 ≤ k) (τ : ℚ) (hτ52 : τ ≤ 5 / 2)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A)
    {S1 O : Finset (Fin k)} (hs2 : 2 ≤ S1.card)
    (hsing_in : ∀ a ∈ S1, ({a} : Finset (Fin k)) ∈ A)
    (hOsub : O ⊆ S1ᶜ) (hO2 : O.card = 2) :
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    0 ≤ ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
  intro Base
  let FO := (A \ Base).filter (fun X => X \ S1 = O)
  have hOdisj : Disjoint O S1 := disjoint_compl_left.mono_left hOsub
  by_cases hOA : O ∈ A
  · let G3 : Finset (Finset (Fin k)) := S1.image (fun a => insert a O)
    have hG3_sub : insert O G3 ⊆ FO := by
      intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hG
      · refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hOA, ?_⟩,
          Finset.sdiff_eq_self_of_disjoint hOdisj⟩
        intro hOB
        rcases Finset.mem_union.mp hOB with h1 | h2
        · rcases Finset.mem_insert.mp h1 with hU | h1'
          · rw [hU, Finset.card_univ, Fintype.card_fin] at hO2; omega
          · have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1').1).2
            have hne0 := (Finset.mem_erase.mp (Finset.mem_filter.mp h1').1).1
            obtain ⟨x, hxO⟩ := Finset.nonempty_iff_ne_empty.mpr hne0
            exact Finset.disjoint_left.mp hOdisj hxO (hsub hxO)
        · split_ifs at h2 with h0A
          · rw [Finset.mem_singleton.mp h2] at hO2; simp at hO2
          · exact Finset.notMem_empty _ h2
      · obtain ⟨a, haS1, rfl⟩ := Finset.mem_image.mp hG
        have haO : a ∉ O := Finset.disjoint_right.mp hOdisj haS1
        have hcard3 : (insert a O).card = 3 := by rw [Finset.card_insert_of_notMem haO, hO2]
        have hinA : insert a O ∈ A := by
          have hu : {a} ∪ O = insert a O := Finset.singleton_union a O
          rw [← hu]; exact hUC {a} (hsing_in a haS1) O hOA
        have hsdiff : insert a O \ S1 = O := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxO, hxnot⟩
            · exact absurd haS1 hxnot
            · exact hxO
          · intro hxO; exact ⟨Or.inr hxO, Finset.disjoint_left.mp hOdisj hxO⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hinA, ?_⟩, hsdiff⟩
        intro hB
        rcases Finset.mem_union.mp hB with h1 | h2
        · rcases Finset.mem_insert.mp h1 with hU | h1'
          · rw [hU, Finset.card_univ, Fintype.card_fin] at hcard3; omega
          · have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1').1).2
            obtain ⟨x, hxO⟩ := Finset.card_pos.mp (by omega : 0 < O.card)
            exact Finset.disjoint_left.mp hOdisj hxO (hsub (Finset.mem_insert_of_mem hxO))
        · split_ifs at h2 with h0A
          · rw [Finset.mem_singleton.mp h2] at hcard3; simp at hcard3
          · exact Finset.notMem_empty _ h2
    have hOnotG3 : O ∉ G3 := by
      intro h
      obtain ⟨a, haS1, haeq⟩ := Finset.mem_image.mp h
      have haO : a ∉ O := Finset.disjoint_right.mp hOdisj haS1
      exact haO (haeq ▸ Finset.mem_insert_self a O)
    have hG3_card : G3.card = S1.card := by
      rw [Finset.card_image_of_injOn]
      intro a ha b _ heq
      dsimp only at heq
      have haO : a ∉ O := Finset.disjoint_right.mp hOdisj ha
      have : a ∈ insert b O := heq ▸ Finset.mem_insert_self a O
      rcases Finset.mem_insert.mp this with rfl | h
      · rfl
      · exact absurd h haO
    have hsplitF : ∑ X ∈ FO, ((X.card : ℚ) - τ) =
        (∑ X ∈ insert O G3, ((X.card : ℚ) - τ)) +
        (∑ X ∈ FO \ insert O G3, ((X.card : ℚ) - τ)) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hG3_sub]
    rw [hsplitF, Finset.sum_insert hOnotG3]
    have hrestF : 0 ≤ ∑ X ∈ FO \ insert O G3, ((X.card : ℚ) - τ) := by
      refine Finset.sum_nonneg fun X hX => ?_
      have ⟨hXFO, hXnot⟩ := Finset.mem_sdiff.mp hX
      have hXeqO := (Finset.mem_filter.mp hXFO).2
      have hXneO : X ≠ O := fun h => hXnot (h ▸ Finset.mem_insert_self _ _)
      have hXge3 : 3 ≤ X.card := by
        have hOX : O ⊆ X := hXeqO ▸ Finset.sdiff_subset
        have hle : O.card ≤ X.card := Finset.card_le_card hOX
        by_contra hlt
        exact hXneO (Finset.eq_of_subset_of_card_le hOX (by omega)).symm
      have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast hXge3
      linarith
    have hG3_sum : ∑ X ∈ G3, ((X.card : ℚ) - τ) = (S1.card : ℚ) * (3 - τ) := by
      have hterm : ∀ X ∈ G3, ((X.card : ℚ) - τ) = 3 - τ := by
        intro X hX; obtain ⟨a, haS1, rfl⟩ := Finset.mem_image.mp hX
        rw [Finset.card_insert_of_notMem (Finset.disjoint_right.mp hOdisj haS1), hO2]; norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hG3_card]
    rw [hG3_sum, hO2]
    have hs2q : (2 : ℚ) ≤ (S1.card : ℚ) := by exact_mod_cast hs2
    push_cast
    nlinarith
  · refine Finset.sum_nonneg fun X hX => ?_
    have ⟨hXrest, hXeqO⟩ := Finset.mem_filter.mp hX
    have hOX : O ⊆ X := hXeqO ▸ Finset.sdiff_subset
    have hXneO : X ≠ O := fun h => hOA (h ▸ (Finset.mem_sdiff.mp hXrest).1)
    have hXge3 : 3 ≤ X.card := by
      have hle := Finset.card_le_card hOX
      by_contra hlt
      exact hXneO (Finset.eq_of_subset_of_card_le hOX (by omega)).symm
    have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast hXge3
    linarith

/-- Helper for Regime 2 (`5 ≤ k`, `2 ≤ τ ≤ 5 / 2`, `3 ≤ |S₁| ≤ k - 2`): singleton outside fiber
`O = {v}` (`v ∉ S₁`) has non-negative excess. -/
private theorem baseMin_fiber_O_eq1_s_ge3_nonneg {k : ℕ} (hk : 5 ≤ k) (τ : ℚ) (hτ52 : τ ≤ 5 / 2)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A)
    {S1 : Finset (Fin k)} (hs3 : 3 ≤ S1.card)
    (hsing_in : ∀ a ∈ S1, ({a} : Finset (Fin k)) ∈ A)
    (v : Fin k) (hvnot : v ∉ S1)
    (hrest_ge2 : ∀ X ∈ A \ (insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)), 2 ≤ X.card ∧ X ≠ Finset.univ ∧ ¬ (X ⊆ S1)) :
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    0 ≤ ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = {v}), ((X.card : ℚ) - τ) := by
  intro Base
  let FO := (A \ Base).filter (fun X => X \ S1 = {v})
  let P2v := FO.filter (fun X => X.card = 2)
  by_cases hP2ne : P2v.Nonempty
  · obtain ⟨X0, hX0⟩ := hP2ne
    have ⟨hX0FO, hX02⟩ := Finset.mem_filter.mp hX0
    have ⟨hX0rest, hX0eq⟩ := Finset.mem_filter.mp hX0FO
    have hX0A : X0 ∈ A := (Finset.mem_sdiff.mp hX0rest).1
    have hvX0 : v ∈ X0 := hX0eq ▸ Finset.mem_singleton_self v |> Finset.sdiff_subset
    have her1 : (X0.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvX0, hX02]
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp her1
    have huX0 : u ∈ X0 := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).2
    have huv : u ≠ v := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).1
    have huS1 : u ∈ S1 := by
      by_contra hunot
      have : u ∈ X0 \ S1 := Finset.mem_sdiff.mpr ⟨huX0, hunot⟩
      rw [hX0eq, Finset.mem_singleton] at this
      exact huv this
    have hX0_eq_uv : X0 = {u, v} := by
      rw [← Finset.insert_erase hvX0, hu, Finset.pair_comm]
    let G3 : Finset (Finset (Fin k)) := (S1.erase u).image (fun a => insert a X0)
    let G4 : Finset (Finset (Fin k)) :=
      ((S1.erase u).powersetCard 2).image (fun P => P ∪ X0)
    have hG3_sub : G3 ⊆ FO := by
      intro X hX
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hX
      have ⟨hau, haS1⟩ := Finset.mem_erase.mp ha
      have hav : a ≠ v := fun h => hvnot (h ▸ haS1)
      have haX0 : a ∉ X0 := by rw [hX0_eq_uv]; simp [hau, hav]
      have hcard3 : (insert a X0).card = 3 := by rw [Finset.card_insert_of_notMem haX0, hX02]
      have hinA : insert a X0 ∈ A := by
        rw [← Finset.singleton_union]; exact hUC {a} (hsing_in a haS1) X0 hX0A
      have hsdiff : insert a X0 \ S1 = {v} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, hX0_eq_uv, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hxnot⟩
          · exact absurd haS1 hxnot
          · exact absurd huS1 hxnot
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hvnot⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hinA, ?_⟩, hsdiff⟩
      intro hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_insert.mp h1 with hU | h1'
        · rw [hU, Finset.card_univ, Fintype.card_fin] at hcard3; omega
        · exact hvnot (Finset.mem_powerset.mp (Finset.mem_erase.mp
            (Finset.mem_filter.mp h1').1).2 (Finset.mem_insert_of_mem hvX0))
      · split_ifs at h2 with h0A
        · rw [Finset.mem_singleton.mp h2] at hcard3; simp at hcard3
        · exact Finset.notMem_empty _ h2
    have hG4_sub : G4 ⊆ FO := by
      intro X hX
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hX
      have ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
      have hP_S1 : P ⊆ S1 := Finset.Subset.trans hPsub (Finset.erase_subset u S1)
      have hPdisj : Disjoint P X0 := by
        rw [Finset.disjoint_right]
        intro x hxX0 hxP
        rw [hX0_eq_uv, Finset.mem_insert, Finset.mem_singleton] at hxX0
        rcases hxX0 with hxu | hxv
        · exact (Finset.notMem_erase u S1) (hPsub (hxu ▸ hxP))
        · exact hvnot (hP_S1 (hxv ▸ hxP))
      have hcard4 : (P ∪ X0).card = 4 := by
        rw [Finset.card_union_of_disjoint hPdisj, hP2, hX02]
      have hPA : P ∈ A := by
        have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
        have hbi : (P.image (fun a => ({a} : Finset (Fin k)))).biUnion id = P := by
          ext x; simp
        rw [← hbi]
        exact biUnion_subset_mem_of_isUnionClosed hUC _
          (fun Y hY => by obtain ⟨a, haP, rfl⟩ := Finset.mem_image.mp hY; exact hsing_in a (hP_S1 haP))
          (hPne.image _)
      have hinA : P ∪ X0 ∈ A := hUC P hPA X0 hX0A
      have hsdiff : (P ∪ X0) \ S1 = {v} := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union, hX0_eq_uv, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hxP | rfl | rfl, hxnot⟩
          · exact absurd (hP_S1 hxP) hxnot
          · exact absurd huS1 hxnot
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), hvnot⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hinA, ?_⟩, hsdiff⟩
      intro hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_insert.mp h1 with hU | h1'
        · rw [hU, Finset.card_univ, Fintype.card_fin] at hcard4; omega
        · exact hvnot (Finset.mem_powerset.mp (Finset.mem_erase.mp
            (Finset.mem_filter.mp h1').1).2 (Finset.mem_union_right P hvX0))
      · split_ifs at h2 with h0A
        · rw [Finset.mem_singleton.mp h2] at hcard4; simp at hcard4
        · exact Finset.notMem_empty _ h2
    have hG3_c3 : ∀ X ∈ G3, X.card = 3 := by
      intro X hX; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hX
      have ⟨hau, haS1⟩ := Finset.mem_erase.mp ha
      have hav : a ≠ v := fun h => hvnot (h ▸ haS1)
      have haX0 : a ∉ X0 := by rw [hX0_eq_uv]; simp [hau, hav]
      rw [Finset.card_insert_of_notMem haX0, hX02]
    have hG4_c4 : ∀ X ∈ G4, X.card = 4 := by
      intro X hX; obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hX
      have ⟨hPsub, hP2⟩ := Finset.mem_powersetCard.mp hP
      have hPdisj : Disjoint P X0 := by
        rw [Finset.disjoint_right]; intro x hxX0 hxP
        rw [hX0_eq_uv, Finset.mem_insert, Finset.mem_singleton] at hxX0
        rcases hxX0 with hxu | hxv
        · exact (Finset.notMem_erase u S1) (hPsub (hxu ▸ hxP))
        · exact hvnot ((Finset.Subset.trans hPsub (Finset.erase_subset u S1)) (hxv ▸ hxP))
      rw [Finset.card_union_of_disjoint hPdisj, hP2, hX02]
    have hd23 : Disjoint P2v G3 := by
      rw [Finset.disjoint_left]; intro X h1 h2
      have := (Finset.mem_filter.mp h1).2; have := hG3_c3 X h2; omega
    have hd234 : Disjoint (P2v ∪ G3) G4 := by
      rw [Finset.disjoint_left]; intro X h1 h2
      have h4 := hG4_c4 X h2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have := (Finset.mem_filter.mp h1a).2; omega
      · have := hG3_c3 X h1b; omega
    have hK_sub : P2v ∪ G3 ∪ G4 ⊆ FO :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) hG3_sub) hG4_sub
    have hsplitFO : ∑ X ∈ FO, ((X.card : ℚ) - τ) =
        (∑ X ∈ P2v, ((X.card : ℚ) - τ)) + (∑ X ∈ G3, ((X.card : ℚ) - τ)) +
        (∑ X ∈ G4, ((X.card : ℚ) - τ)) + (∑ X ∈ FO \ (P2v ∪ G3 ∪ G4), ((X.card : ℚ) - τ)) := by
      rw [← Finset.sum_union hd23, ← Finset.sum_union hd234,
        ← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hK_sub]
    rw [hsplitFO]
    have hrestFO : 0 ≤ ∑ X ∈ FO \ (P2v ∪ G3 ∪ G4), ((X.card : ℚ) - τ) := by
      refine Finset.sum_nonneg fun X hX => ?_
      have ⟨hXFO, hXnot⟩ := Finset.mem_sdiff.mp hX
      have hXge2 := (hrest_ge2 X (Finset.mem_filter.mp hXFO).1).1
      have hXne2 : X.card ≠ 2 := fun hc =>
        hXnot (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hXFO, hc⟩)))
      have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast (by omega : 3 ≤ X.card)
      linarith
    have hP2v_le : P2v.card ≤ S1.card := by
      have hsub : P2v ⊆ S1.image (fun a => ({a, v} : Finset (Fin k))) := by
        intro X hX
        have ⟨hXFO, hX2⟩ := Finset.mem_filter.mp hX
        have hXeq := (Finset.mem_filter.mp hXFO).2
        have hvX : v ∈ X := hXeq ▸ Finset.mem_singleton_self v |> Finset.sdiff_subset
        have her1 : (X.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvX, hX2]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp her1
        have haX : a ∈ X := (Finset.mem_erase.mp (ha ▸ Finset.mem_singleton_self a)).2
        have hav : a ≠ v := (Finset.mem_erase.mp (ha ▸ Finset.mem_singleton_self a)).1
        have haS1 : a ∈ S1 := by
          by_contra hanot
          have : a ∈ X \ S1 := Finset.mem_sdiff.mpr ⟨haX, hanot⟩
          rw [hXeq, Finset.mem_singleton] at this; exact hav this
        exact Finset.mem_image.mpr ⟨a, haS1, by rw [← Finset.insert_erase hvX, ha, Finset.pair_comm]⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    have hG3_card : G3.card = S1.card - 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem huS1]
      intro a ha b _ heq
      dsimp only at heq
      have hau : a ≠ u := (Finset.mem_erase.mp ha).1
      have hav : a ≠ v := fun h => hvnot (h ▸ (Finset.mem_erase.mp ha).2)
      have haX0 : a ∉ X0 := by rw [hX0_eq_uv]; simp [hau, hav]
      have : a ∈ insert b X0 := heq ▸ Finset.mem_insert_self a X0
      rcases Finset.mem_insert.mp this with rfl | h
      · rfl
      · exact absurd h haX0
    have hG4_card : G4.card = Nat.choose (S1.card - 1) 2 := by
      rw [Finset.card_image_of_injOn, Finset.card_powersetCard, Finset.card_erase_of_mem huS1]
      intro P₁ hP₁ P₂ hP₂ heq
      dsimp only at heq
      have hd1 : Disjoint P₁ X0 := by
        rw [Finset.disjoint_right]; intro x hxX0 hxP
        rw [hX0_eq_uv, Finset.mem_insert, Finset.mem_singleton] at hxX0
        rcases hxX0 with hxu | hxv
        · exact (Finset.notMem_erase u S1) ((Finset.mem_powersetCard.mp hP₁).1 (hxu ▸ hxP))
        · exact hvnot (Finset.erase_subset u S1 ((Finset.mem_powersetCard.mp hP₁).1 (hxv ▸ hxP)))
      have hd2 : Disjoint P₂ X0 := by
        rw [Finset.disjoint_right]; intro x hxX0 hxP
        rw [hX0_eq_uv, Finset.mem_insert, Finset.mem_singleton] at hxX0
        rcases hxX0 with hxu | hxv
        · exact (Finset.notMem_erase u S1) ((Finset.mem_powersetCard.mp hP₂).1 (hxu ▸ hxP))
        · exact hvnot (Finset.erase_subset u S1 ((Finset.mem_powersetCard.mp hP₂).1 (hxv ▸ hxP)))
      have h1 := congrArg (fun S => S \ X0) heq
      simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hd2] using h1
    have hsumP2 : -(S1.card : ℚ) / 2 ≤ ∑ X ∈ P2v, ((X.card : ℚ) - τ) := by
      have hle : (P2v.card : ℚ) ≤ (S1.card : ℚ) := by exact_mod_cast hP2v_le
      have hstep : -(P2v.card : ℚ) / 2 ≤ ∑ X ∈ P2v, ((X.card : ℚ) - τ) := by
        calc
          -(P2v.card : ℚ) / 2 = ∑ _X ∈ P2v, (-1 / 2 : ℚ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ X ∈ P2v, ((X.card : ℚ) - τ) := Finset.sum_le_sum fun X hX => by
            rw [(Finset.mem_filter.mp hX).2]; push_cast; linarith
      linarith
    have hsumG3 : ((S1.card : ℚ) - 1) / 2 ≤ ∑ X ∈ G3, ((X.card : ℚ) - τ) := by
      have hc : (G3.card : ℚ) = (S1.card : ℚ) - 1 := by
        rw [hG3_card, Nat.cast_sub (by omega : 1 ≤ S1.card)]; norm_num
      calc
        ((S1.card : ℚ) - 1) / 2 = ∑ _X ∈ G3, (1 / 2 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hc]; ring
        _ ≤ ∑ X ∈ G3, ((X.card : ℚ) - τ) := Finset.sum_le_sum fun X hX => by
          rw [hG3_c3 X hX]; push_cast; linarith
    have hsumG4 : (3 / 2 : ℚ) * (Nat.choose (S1.card - 1) 2 : ℚ) ≤
        ∑ X ∈ G4, ((X.card : ℚ) - τ) := by
      calc
        (3 / 2 : ℚ) * (Nat.choose (S1.card - 1) 2 : ℚ) = ∑ _X ∈ G4, (3 / 2 : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hG4_card]; ring
        _ ≤ ∑ X ∈ G4, ((X.card : ℚ) - τ) := Finset.sum_le_sum fun X hX => by
          rw [hG4_c4 X hX]; push_cast; linarith
    have hch_ge1 : (1 : ℚ) ≤ (Nat.choose (S1.card - 1) 2 : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ S1.card - 1)
    linarith
  · refine Finset.sum_nonneg fun X hX => ?_
    have hXge2 := (hrest_ge2 X (Finset.mem_filter.mp hX).1).1
    have hXne2 : X.card ≠ 2 := fun hc => hP2ne ⟨X, Finset.mem_filter.mpr ⟨hX, hc⟩⟩
    have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast (by omega : 3 ≤ X.card)
    linarith

/-- Helper 1 for Regime 2 `|S₁| = 2`: all fibers outside `O1R ∪ O2R` have non-negative excess. -/
private theorem baseMin_s_eq2_restOut {k : ℕ} (hk : 5 ≤ k) (τ : ℚ) (hτ52 : τ ≤ 5 / 2)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A)
    {S1 : Finset (Fin k)} (hs_eq2 : S1.card = 2)
    {a1 a2 : Fin k} (hS1_eq : S1 = {a1, a2}) (ha1S1 : a1 ∈ S1) (ha2S1 : a2 ∈ S1)
    (hsing_in : ∀ a ∈ S1, ({a} : Finset (Fin k)) ∈ A)
    (hrest_ge2 : ∀ X ∈ A \ (insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)), 2 ≤ X.card ∧ X ≠ Finset.univ ∧ ¬ (X ⊆ S1)) :
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    let OutAll : Finset (Finset (Fin k)) := (S1ᶜ).powerset.erase ∅
    let R : Finset (Fin k) := (S1ᶜ).filter (fun v => ({a1, v} : Finset (Fin k)) ∈ A ∧ ({a2, v} : Finset (Fin k)) ∈ A)
    let O1R : Finset (Finset (Fin k)) := R.image (fun v => {v})
    let O2R : Finset (Finset (Fin k)) := R.powersetCard 2
    0 ≤ ∑ O ∈ OutAll \ (O1R ∪ O2R),
      ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
  intro Base OutAll R O1R O2R
  refine Finset.sum_nonneg fun O hO => ?_
  have ⟨hOOut, hOnotR⟩ := Finset.mem_sdiff.mp hO
  by_cases hO1 : O.card = 1
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hO1
    have hvC : v ∈ S1ᶜ := Finset.mem_powerset.mp (Finset.mem_erase.mp hOOut).2 (Finset.mem_singleton_self v)
    have hvnotS1 : v ∉ S1 := Finset.mem_compl.mp hvC
    have hvnotR : v ∉ R := fun h => hOnotR (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
    let FO := (A \ Base).filter (fun X => X \ S1 = {v})
    let P2v := FO.filter (fun X => X.card = 2)
    by_cases hP2ne : P2v.Nonempty
    · obtain ⟨X0, hX0⟩ := hP2ne
      have ⟨hX0FO, hX02⟩ := Finset.mem_filter.mp hX0
      have ⟨hX0rest, hX0eq⟩ := Finset.mem_filter.mp hX0FO
      have hX0A : X0 ∈ A := (Finset.mem_sdiff.mp hX0rest).1
      have hvX0 : v ∈ X0 := hX0eq ▸ Finset.mem_singleton_self v |> Finset.sdiff_subset
      have her1 : (X0.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvX0, hX02]
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp her1
      have huX0 : u ∈ X0 := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).2
      have huv : u ≠ v := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).1
      have huS1 : u ∈ S1 := by
        by_contra hanot
        have : u ∈ X0 \ S1 := Finset.mem_sdiff.mpr ⟨huX0, hanot⟩
        rw [hX0eq, Finset.mem_singleton] at this; exact huv this
      have hX0_eq : X0 = {u, v} := by rw [← Finset.insert_erase hvX0, hu, Finset.pair_comm]
      have hP2v_eq : P2v = {X0} := by
        ext Y
        simp only [Finset.mem_singleton]
        constructor
        · intro hY
          have ⟨hYFO, hY2⟩ := Finset.mem_filter.mp hY
          have ⟨hYrest, hYeq⟩ := Finset.mem_filter.mp hYFO
          have hYA : Y ∈ A := (Finset.mem_sdiff.mp hYrest).1
          have hvY : v ∈ Y := hYeq ▸ Finset.mem_singleton_self v |> Finset.sdiff_subset
          have hY1 : (Y.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvY, hY2]
          obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hY1
          have hwY : w ∈ Y := (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).2
          have hwv : w ≠ v := (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).1
          have hwS1 : w ∈ S1 := by
            by_contra hwnot
            have : w ∈ Y \ S1 := Finset.mem_sdiff.mpr ⟨hwY, hwnot⟩
            rw [hYeq, Finset.mem_singleton] at this; exact hwv this
          have hY_eq : Y = {w, v} := by rw [← Finset.insert_erase hvY, hw, Finset.pair_comm]
          have hwu : w = u := by
            by_contra hne
            have hboth : ({a1, v} : Finset (Fin k)) ∈ A ∧ ({a2, v} : Finset (Fin k)) ∈ A := by
              rw [hS1_eq, Finset.mem_insert, Finset.mem_singleton] at huS1 hwS1
              rcases huS1 with rfl | rfl <;> rcases hwS1 with rfl | rfl
              · exact absurd rfl hne
              · exact ⟨hX0_eq ▸ hX0A, hY_eq ▸ hYA⟩
              · exact ⟨hY_eq ▸ hYA, hX0_eq ▸ hX0A⟩
              · exact absurd rfl hne
            exact hvnotR (Finset.mem_filter.mpr ⟨hvC, hboth⟩)
          rw [hY_eq, hwu, hX0_eq]
        · rintro rfl; exact hX0
      let T3 : Finset (Fin k) := insert v S1
      have hT3_card : T3.card = 3 := by rw [Finset.card_insert_of_notMem hvnotS1, hs_eq2]
      have hT3_in_FO : T3 ∈ FO := by
        have hT3A : T3 ∈ A := by
          have hother : ∃ w ∈ S1, insert w X0 = T3 := by
            rw [hS1_eq, Finset.mem_insert, Finset.mem_singleton] at huS1
            rcases huS1 with rfl | rfl
            · refine ⟨a2, ha2S1, ?_⟩
              ext x; simp only [T3, hS1_eq, hX0_eq, Finset.mem_insert, Finset.mem_singleton]; tauto
            · refine ⟨a1, ha1S1, ?_⟩
              ext x; simp only [T3, hS1_eq, hX0_eq, Finset.mem_insert, Finset.mem_singleton]; tauto
          obtain ⟨w, hwS1, hweq⟩ := hother
          rw [← hweq, ← Finset.singleton_union]; exact hUC {w} (hsing_in w hwS1) X0 hX0A
        have hT3sd : T3 \ S1 = {v} := by
          ext x; simp only [T3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hvnotS1⟩⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hT3A, ?_⟩, hT3sd⟩
        intro hB
        rcases Finset.mem_union.mp hB with h1 | h2
        · rcases Finset.mem_insert.mp h1 with hU | h1'
          · rw [hU, Finset.card_univ, Fintype.card_fin] at hT3_card; omega
          · exact hvnotS1 (Finset.mem_powerset.mp (Finset.mem_erase.mp
              (Finset.mem_filter.mp h1').1).2 (Finset.mem_insert_self v S1))
        · split_ifs at h2 with h0A
          · rw [Finset.mem_singleton.mp h2] at hT3_card; simp at hT3_card
          · exact Finset.notMem_empty _ h2
      have hne_pair : X0 ≠ T3 := fun h => by rw [h] at hX02; omega
      have hsub2 : ({X0, T3} : Finset (Finset (Fin k))) ⊆ FO :=
        Finset.insert_subset_iff.mpr ⟨hX0FO, Finset.singleton_subset_iff.mpr hT3_in_FO⟩
      change 0 ≤ ∑ X ∈ FO, ((X.card : ℚ) - τ)
      rw [← Finset.union_sdiff_of_subset hsub2, Finset.sum_union Finset.disjoint_sdiff,
        Finset.sum_pair hne_pair]
      have hrest_ge0 : 0 ≤ ∑ X ∈ FO \ {X0, T3}, ((X.card : ℚ) - τ) := by
        refine Finset.sum_nonneg fun X hX => ?_
        have ⟨hXFO, hXnot⟩ := Finset.mem_sdiff.mp hX
        have hXge2 := (hrest_ge2 X (Finset.mem_filter.mp hXFO).1).1
        have hXne2 : X.card ≠ 2 := fun hc => by
          have : X ∈ P2v := Finset.mem_filter.mpr ⟨hXFO, hc⟩
          rw [hP2v_eq, Finset.mem_singleton] at this
          exact hXnot (this ▸ Finset.mem_insert_self _ _)
        have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast (by omega : 3 ≤ X.card)
        linarith
      rw [hX02, hT3_card]; push_cast; linarith
    · refine Finset.sum_nonneg fun X hX => ?_
      have hXge2 := (hrest_ge2 X (Finset.mem_filter.mp hX).1).1
      have hXne2 : X.card ≠ 2 := fun hc => hP2ne ⟨X, Finset.mem_filter.mpr ⟨hX, hc⟩⟩
      have hq : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast (by omega : 3 ≤ X.card)
      linarith
  · by_cases hO2 : O.card = 2
    · exact baseMin_fiber_O_eq2_nonneg hk τ hτ52 hUC (by omega) hsing_in
        (Finset.mem_powerset.mp (Finset.mem_erase.mp hOOut).2) hO2
    · have hOpos : 0 < O.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hOOut).1)
      exact baseMin_fiber_O_ge3_nonneg τ hτ52 (by omega)

/-- Helper 2 for Regime 2 `|S₁| = 2`: each singleton fiber `{v}` (`v ∈ R`) has excess `≥ 7 - 3τ`. -/
private theorem baseMin_s_eq2_O1R {k : ℕ} (hk : 5 ≤ k) (τ : ℚ)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A)
    {S1 : Finset (Fin k)} (hs_eq2 : S1.card = 2)
    {a1 a2 : Fin k} (ha12 : a1 ≠ a2) (hS1_eq : S1 = {a1, a2}) (ha1S1 : a1 ∈ S1) (ha2S1 : a2 ∈ S1)
    (hrest_ge2 : ∀ X ∈ A \ (insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)), 2 ≤ X.card ∧ X ≠ Finset.univ ∧ ¬ (X ⊆ S1)) :
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    let R : Finset (Fin k) := (S1ᶜ).filter (fun v => ({a1, v} : Finset (Fin k)) ∈ A ∧ ({a2, v} : Finset (Fin k)) ∈ A)
    let O1R : Finset (Finset (Fin k)) := R.image (fun v => {v})
    (R.card : ℚ) * (7 - 3 * τ) ≤
      ∑ O ∈ O1R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
  intro Base R O1R
  have hterm : ∀ O ∈ O1R, 7 - 3 * τ ≤
      ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
    intro O hO
    obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hO
    have ⟨hvC, h1A, h2A⟩ := Finset.mem_filter.mp hvR
    have hvnotS1 : v ∉ S1 := Finset.mem_compl.mp hvC
    have ha1v : a1 ≠ v := fun h => hvnotS1 (h ▸ ha1S1)
    have ha2v : a2 ≠ v := fun h => hvnotS1 (h ▸ ha2S1)
    let FO := (A \ Base).filter (fun X => X \ S1 = {v})
    let X1 : Finset (Fin k) := {a1, v}
    let X2 : Finset (Fin k) := {a2, v}
    let T3 : Finset (Fin k) := insert v S1
    have hX1c : X1.card = 2 := Finset.card_pair ha1v
    have hX2c : X2.card = 2 := Finset.card_pair ha2v
    have hT3c : T3.card = 3 := by rw [Finset.card_insert_of_notMem hvnotS1, hs_eq2]
    have hT3A : T3 ∈ A := by
      have hu : X1 ∪ X2 = T3 := by
        ext x; simp only [X1, X2, T3, hS1_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [← hu]; exact hUC X1 h1A X2 h2A
    have hFO_mem : ∀ X : Finset (Fin k), X ∈ A → X \ S1 = {v} → X.card ≤ 3 → X ∈ FO := by
      intro X hXA hXsd hXc
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hXA, ?_⟩, hXsd⟩
      intro hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_insert.mp h1 with hU | h1'
        · rw [hU, Finset.card_univ, Fintype.card_fin] at hXc; omega
        · exact hvnotS1 (Finset.mem_powerset.mp (Finset.mem_erase.mp
            (Finset.mem_filter.mp h1').1).2 (hXsd ▸ Finset.mem_singleton_self v |> Finset.sdiff_subset))
      · split_ifs at h2 with h0A
        · rw [Finset.mem_singleton.mp h2, Finset.empty_sdiff] at hXsd
          exact Finset.singleton_ne_empty v hXsd.symm
        · exact Finset.notMem_empty _ h2
    have hX1FO : X1 ∈ FO := hFO_mem X1 h1A (by
      ext x; simp only [X1, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left (fun hx => h2 (hx ▸ ha1S1)),
        fun h => ⟨Or.inr h, h ▸ hvnotS1⟩⟩) (by omega)
    have hX2FO : X2 ∈ FO := hFO_mem X2 h2A (by
      ext x; simp only [X2, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left (fun hx => h2 (hx ▸ ha2S1)),
        fun h => ⟨Or.inr h, h ▸ hvnotS1⟩⟩) (by omega)
    have hT3FO : T3 ∈ FO := hFO_mem T3 hT3A (by
      ext x; simp only [T3, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right h2, fun h => ⟨Or.inl h, h ▸ hvnotS1⟩⟩) (by omega)
    have hFO_eq : FO = {X1, X2, T3} := by
      ext X
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hXFO
        have hXge2 := (hrest_ge2 X (Finset.mem_filter.mp hXFO).1).1
        have hXsd := (Finset.mem_filter.mp hXFO).2
        have hvX : v ∈ X := hXsd ▸ Finset.mem_singleton_self v |> Finset.sdiff_subset
        have hXsub : X ⊆ T3 := by
          intro x hxX
          by_cases hxS1 : x ∈ S1
          · exact Finset.mem_insert_of_mem hxS1
          · have : x ∈ X \ S1 := Finset.mem_sdiff.mpr ⟨hxX, hxS1⟩
            rw [hXsd, Finset.mem_singleton] at this
            exact this ▸ Finset.mem_insert_self v S1
        by_cases h1 : a1 ∈ X <;> by_cases h2 : a2 ∈ X
        · right; right
          ext x; simp only [T3, Finset.mem_insert, hS1_eq, Finset.mem_singleton]
          exact ⟨fun hx => by simpa [T3, hS1_eq] using hXsub hx,
            by rintro (rfl | rfl | rfl) <;> assumption⟩
        · left
          ext x; simp only [X1, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have := hXsub hx
            simp only [T3, Finset.mem_insert, hS1_eq, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl rfl
            · exact absurd hx h2
          · rintro (rfl | rfl) <;> assumption
        · right; left
          ext x; simp only [X2, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro hx
            have := hXsub hx
            simp only [T3, Finset.mem_insert, hS1_eq, Finset.mem_singleton] at this
            rcases this with rfl | rfl | rfl
            · exact Or.inr rfl
            · exact absurd hx h1
            · exact Or.inl rfl
          · rintro (rfl | rfl) <;> assumption
        · exfalso
          have hXeqv : X = {v} := by
            ext x; simp only [Finset.mem_singleton]
            constructor
            · intro hx
              have := hXsub hx
              simp only [T3, Finset.mem_insert, hS1_eq, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · rfl
              · exact absurd hx h1
              · exact absurd hx h2
            · rintro rfl; exact hvX
          rw [hXeqv] at hXge2; simp at hXge2
      · rintro (rfl | rfl | rfl) <;> assumption
    have h12ne : X1 ≠ X2 := fun h => by
      have : a1 ∈ X2 := h ▸ by simp [X1]
      simp [X2, ha12, ha1v] at this
    have h13ne : X1 ≠ T3 := fun h => by rw [h] at hX1c; omega
    have h23ne : X2 ≠ T3 := fun h => by rw [h] at hX2c; omega
    change 7 - 3 * τ ≤ ∑ X ∈ FO, ((X.card : ℚ) - τ)
    rw [hFO_eq, Finset.sum_insert (by simp [h12ne, h13ne]), Finset.sum_pair h23ne,
      hX1c, hX2c, hT3c]
    push_cast; linarith
  have hO1R_card : O1R.card = R.card := Finset.card_image_of_injective _ Finset.singleton_injective
  calc
    (R.card : ℚ) * (7 - 3 * τ) = ∑ _O ∈ O1R, (7 - 3 * τ) := by
      rw [Finset.sum_const, nsmul_eq_mul, hO1R_card]
    _ ≤ ∑ O ∈ O1R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) :=
        Finset.sum_le_sum hterm

/-- Helper 3 for Regime 2 `|S₁| = 2`: each pair fiber `{v1, v2} ⊆ R` has excess `≥ 12 - 4τ`. -/
private theorem baseMin_s_eq2_O2R {k : ℕ} (hk : 5 ≤ k) (τ : ℚ) (hτ2 : 2 ≤ τ) (_hτ52 : τ ≤ 5 / 2)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A)
    {S1 : Finset (Fin k)} (hs_eq2 : S1.card = 2)
    {a1 a2 : Fin k} (ha12 : a1 ≠ a2) (hS1_eq : S1 = {a1, a2}) (ha1S1 : a1 ∈ S1) (ha2S1 : a2 ∈ S1) :
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    let R : Finset (Fin k) := (S1ᶜ).filter (fun v => ({a1, v} : Finset (Fin k)) ∈ A ∧ ({a2, v} : Finset (Fin k)) ∈ A)
    let O2R : Finset (Finset (Fin k)) := R.powersetCard 2
    (Nat.choose R.card 2 : ℚ) * (12 - 4 * τ) ≤
      ∑ O ∈ O2R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
  intro Base R O2R
  have hterm : ∀ O ∈ O2R, 12 - 4 * τ ≤
      ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
    intro O hO
    have ⟨hOR, hO2⟩ := Finset.mem_powersetCard.mp hO
    obtain ⟨v1, v2, hv12, rfl⟩ := Finset.card_eq_two.mp hO2
    have hv1R : v1 ∈ R := hOR (by simp)
    have hv2R : v2 ∈ R := hOR (by simp)
    have ⟨hv1C, h11A, h21A⟩ := Finset.mem_filter.mp hv1R
    have ⟨hv2C, h12A, h22A⟩ := Finset.mem_filter.mp hv2R
    have hv1n : v1 ∉ S1 := Finset.mem_compl.mp hv1C
    have hv2n : v2 ∉ S1 := Finset.mem_compl.mp hv2C
    let O : Finset (Fin k) := {v1, v2}
    let FO := (A \ Base).filter (fun X => X \ S1 = O)
    let Y1 : Finset (Fin k) := insert a1 O
    let Y2 : Finset (Fin k) := insert a2 O
    let Y3 : Finset (Fin k) := S1 ∪ O
    have ha1v1 : a1 ≠ v1 := fun h => hv1n (h ▸ ha1S1)
    have ha1v2 : a1 ≠ v2 := fun h => hv2n (h ▸ ha1S1)
    have ha2v1 : a2 ≠ v1 := fun h => hv1n (h ▸ ha2S1)
    have ha2v2 : a2 ≠ v2 := fun h => hv2n (h ▸ ha2S1)
    have ha1O : a1 ∉ O := by simp [O, ha1v1, ha1v2]
    have ha2O : a2 ∉ O := by simp [O, ha2v1, ha2v2]
    have hOdisj : Disjoint S1 O := by
      rw [Finset.disjoint_right]; intro x hxO hxS1
      simp only [O, Finset.mem_insert, Finset.mem_singleton] at hxO
      rcases hxO with rfl | rfl <;> contradiction
    have hY1c : Y1.card = 3 := by rw [Finset.card_insert_of_notMem ha1O, Finset.card_pair hv12]
    have hY2c : Y2.card = 3 := by rw [Finset.card_insert_of_notMem ha2O, Finset.card_pair hv12]
    have hY3c : Y3.card = 4 := by
      rw [Finset.card_union_of_disjoint hOdisj, hs_eq2, Finset.card_pair hv12]
    have hY1A : Y1 ∈ A := by
      have hu : ({a1, v1} : Finset (Fin k)) ∪ {a1, v2} = Y1 := by
        ext x; simp only [Y1, O, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [← hu]; exact hUC _ h11A _ h12A
    have hY2A : Y2 ∈ A := by
      have hu : ({a2, v1} : Finset (Fin k)) ∪ {a2, v2} = Y2 := by
        ext x; simp only [Y2, O, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [← hu]; exact hUC _ h21A _ h22A
    have hY3A : Y3 ∈ A := by
      have hu : ({a1, v1} : Finset (Fin k)) ∪ {a2, v2} = Y3 := by
        ext x; simp only [Y3, O, hS1_eq, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [← hu]; exact hUC _ h11A _ h22A
    have hFO_mem : ∀ X : Finset (Fin k), X ∈ A → X \ S1 = O → X.card ≤ 4 → X ∈ FO := by
      intro X hXA hXsd hXc
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hXA, ?_⟩, hXsd⟩
      intro hB
      rcases Finset.mem_union.mp hB with h1 | h2
      · rcases Finset.mem_insert.mp h1 with hU | h1'
        · rw [hU, Finset.card_univ, Fintype.card_fin] at hXc; omega
        · exact hv1n (Finset.mem_powerset.mp (Finset.mem_erase.mp
            (Finset.mem_filter.mp h1').1).2 (hXsd ▸ (by simp [O] : v1 ∈ O) |> Finset.sdiff_subset))
      · split_ifs at h2 with h0A
        · rw [Finset.mem_singleton.mp h2, Finset.empty_sdiff] at hXsd
          have : v1 ∈ (∅ : Finset (Fin k)) := hXsd ▸ by simp [O]
          exact Finset.notMem_empty _ this
        · exact Finset.notMem_empty _ h2
    have hY1FO : Y1 ∈ FO := hFO_mem Y1 hY1A (by
      ext x; simp only [Y1, O, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxnot⟩
        · exact absurd ha1S1 hxnot
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hv1n⟩
        · exact ⟨Or.inr (Or.inr rfl), hv2n⟩) (by omega)
    have hY2FO : Y2 ∈ FO := hFO_mem Y2 hY2A (by
      ext x; simp only [Y2, O, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl | rfl, hxnot⟩
        · exact absurd ha2S1 hxnot
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hv1n⟩
        · exact ⟨Or.inr (Or.inr rfl), hv2n⟩) (by omega)
    have hY3FO : Y3 ∈ FO := hFO_mem Y3 hY3A (by
      exact Finset.union_sdiff_cancel_left hOdisj) (by omega)
    have h12ne : Y1 ≠ Y2 := fun h => by
      have : a1 ∈ Y2 := h ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp this with h1 | h2
      · exact ha12 h1
      · exact ha1O h2
    have h13ne : Y1 ≠ Y3 := fun h => by rw [h] at hY1c; omega
    have h23ne : Y2 ≠ Y3 := fun h => by rw [h] at hY2c; omega
    have hsub3 : ({Y1, Y2, Y3} : Finset (Finset (Fin k))) ⊆ FO :=
      Finset.insert_subset_iff.mpr ⟨hY1FO,
        Finset.insert_subset_iff.mpr ⟨hY2FO, Finset.singleton_subset_iff.mpr hY3FO⟩⟩
    have hFO_sub : FO ⊆ {O, Y1, Y2, Y3} := by
      intro X hXFO
      have hXsd := (Finset.mem_filter.mp hXFO).2
      have hOX : O ⊆ X := hXsd ▸ Finset.sdiff_subset
      have hXsub : X ⊆ Y3 := by
        intro x hxX
        by_cases hxS1 : x ∈ S1
        · exact Finset.mem_union_left O hxS1
        · exact Finset.mem_union_right S1 (hXsd ▸ Finset.mem_sdiff.mpr ⟨hxX, hxS1⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : a1 ∈ X <;> by_cases h2 : a2 ∈ X
      · right; right; right
        ext x; simp only [Y3, Finset.mem_union, hS1_eq, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun hx => by
            have := hXsub hx
            simp only [Y3, Finset.mem_union, hS1_eq, Finset.mem_insert, Finset.mem_singleton] at this
            exact this,
          by rintro ((rfl | rfl) | hxO); exacts [h1, h2, hOX hxO]⟩
      · right; left
        ext x; simp only [Y1, Finset.mem_insert]
        constructor
        · intro hx
          have := hXsub hx
          simp only [Y3, Finset.mem_union, hS1_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with (rfl | rfl) | hxO
          · exact Or.inl rfl
          · exact absurd hx h2
          · exact Or.inr hxO
        · rintro (rfl | hxO); exacts [h1, hOX hxO]
      · right; right; left
        ext x; simp only [Y2, Finset.mem_insert]
        constructor
        · intro hx
          have := hXsub hx
          simp only [Y3, Finset.mem_union, hS1_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with (rfl | rfl) | hxO
          · exact absurd hx h1
          · exact Or.inl rfl
          · exact Or.inr hxO
        · rintro (rfl | hxO); exacts [h2, hOX hxO]
      · left
        ext x
        constructor
        · intro hx
          have := hXsub hx
          simp only [Y3, Finset.mem_union, hS1_eq, Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with (rfl | rfl) | hxO
          · exact absurd hx h1
          · exact absurd hx h2
          · exact hxO
        · exact fun hxO => hOX hxO
    have hOnot3 : O ∉ ({Y1, Y2, Y3} : Finset (Finset (Fin k))) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      have hOc : O.card = 2 := Finset.card_pair hv12
      exact ⟨fun h => by rw [h] at hOc; omega, fun h => by rw [h] at hOc; omega,
        fun h => by rw [h] at hOc; omega⟩
    change 12 - 4 * τ ≤ ∑ X ∈ FO, ((X.card : ℚ) - τ)
    by_cases hOFO : O ∈ FO
    · have hFO_eq : FO = insert O {Y1, Y2, Y3} :=
        Finset.Subset.antisymm hFO_sub (Finset.insert_subset_iff.mpr ⟨hOFO, hsub3⟩)
      rw [hFO_eq, Finset.sum_insert hOnot3, Finset.sum_insert (by simp [h12ne, h13ne]),
        Finset.sum_pair h23ne, Finset.card_pair hv12, hY1c, hY2c, hY3c]
      push_cast; linarith
    · have hFO_eq : FO = {Y1, Y2, Y3} := by
        refine Finset.Subset.antisymm ?_ hsub3
        intro X hX
        rcases Finset.mem_insert.mp (hFO_sub hX) with rfl | h3
        · exact absurd hX hOFO
        · exact h3
      rw [hFO_eq, Finset.sum_insert (by simp [h12ne, h13ne]), Finset.sum_pair h23ne,
        hY1c, hY2c, hY3c]
      push_cast; linarith
  calc
    (Nat.choose R.card 2 : ℚ) * (12 - 4 * τ) = ∑ _O ∈ O2R, (12 - 4 * τ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    _ ≤ ∑ O ∈ O2R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) :=
        Finset.sum_le_sum hterm

/-- Helper for Regime 2 (`5 ≤ k`, `2 ≤ τ ≤ 5 / 2`): the `|S₁| = 2` branch, combining full-degree
external vertices `R` via `O1R` (`7 - 3τ` per vertex) and `O2R` (`12 - 4τ` per pair). -/
private theorem baseMin_excess_case_s_eq2 {k : ℕ} (hk : 5 ≤ k) (τ : ℚ)
    (hτ2 : 2 ≤ τ) (hτ52 : τ ≤ 5 / 2) (forbidEmpty : Bool)
    (hb2 : (if τ ≤ 7 / 3 then (0 : ℚ) else 1 / 2) ≤ baseSubcubeExcess k τ forbidEmpty 2)
    {A : Finset (Finset (Fin k))} (hUC : IsUnionClosed A)
    {S1 : Finset (Fin k)} (hs_eq2 : S1.card = 2)
    (hsing_in : ∀ a ∈ S1, ({a} : Finset (Fin k)) ∈ A)
    (hBase_ge : baseSubcubeExcess k τ forbidEmpty S1.card ≤
      ∑ X ∈ insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅), ((X.card : ℚ) - τ))
    (hrest_ge2 : ∀ X ∈ A \ (insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)), 2 ≤ X.card ∧ X ≠ Finset.univ ∧ ¬ (X ⊆ S1)) :
    let Base : Finset (Finset (Fin k)) :=
      insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
        (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
    0 ≤ (∑ X ∈ Base, ((X.card : ℚ) - τ)) + (∑ X ∈ A \ Base, ((X.card : ℚ) - τ)) := by
  intro Base
  let OutAll : Finset (Finset (Fin k)) := (S1ᶜ).powerset.erase ∅
  have hmaps_O : ∀ X ∈ A \ Base, X \ S1 ∈ OutAll := by
    intro X hX
    have hnotS1 := (hrest_ge2 X hX).2.2
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩
    · intro hemp; exact hnotS1 (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    · intro x hx; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_O]
  obtain ⟨a1, a2, ha12, hS1_eq⟩ := Finset.card_eq_two.mp hs_eq2
  have ha1S1 : a1 ∈ S1 := by simp [hS1_eq]
  have ha2S1 : a2 ∈ S1 := by simp [hS1_eq]
  let R : Finset (Fin k) := (S1ᶜ).filter (fun v => ({a1, v} : Finset (Fin k)) ∈ A ∧ ({a2, v} : Finset (Fin k)) ∈ A)
  let O1R : Finset (Finset (Fin k)) := R.image (fun v => {v})
  let O2R : Finset (Finset (Fin k)) := R.powersetCard 2
  have hO1R_sub : O1R ⊆ OutAll := by
    intro O hO; obtain ⟨v, hvR, rfl⟩ := Finset.mem_image.mp hO
    exact Finset.mem_erase.mpr ⟨by simp, Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hvR).1)⟩
  have hO2R_sub : O2R ⊆ OutAll := by
    intro O hO; have ⟨hOR, hO2⟩ := Finset.mem_powersetCard.mp hO
    exact Finset.mem_erase.mpr ⟨by intro h; rw [h] at hO2; simp at hO2,
      Finset.mem_powerset.mpr (Finset.Subset.trans hOR (Finset.filter_subset _ _))⟩
  have hd12R : Disjoint O1R O2R := by
    rw [Finset.disjoint_left]; intro O h1 h2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
    have := (Finset.mem_powersetCard.mp h2).2; simp at this
  have hsplitOut :
      ∑ O ∈ OutAll, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) =
      (∑ O ∈ O1R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ)) +
      (∑ O ∈ O2R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ)) +
      (∑ O ∈ OutAll \ (O1R ∪ O2R), ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ)) := by
    rw [← Finset.sum_union hd12R, ← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.union_subset hO1R_sub hO2R_sub)]
  rw [hsplitOut]
  have hrestOut : 0 ≤ ∑ O ∈ OutAll \ (O1R ∪ O2R),
      ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) :=
    baseMin_s_eq2_restOut hk τ hτ52 hUC hs_eq2 hS1_eq ha1S1 ha2S1 hsing_in hrest_ge2
  have hO1R_ge : (R.card : ℚ) * (7 - 3 * τ) ≤
      ∑ O ∈ O1R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) :=
    baseMin_s_eq2_O1R hk τ hUC hs_eq2 ha12 hS1_eq ha1S1 ha2S1 hrest_ge2
  have hO2R_ge : (Nat.choose R.card 2 : ℚ) * (12 - 4 * τ) ≤
      ∑ O ∈ O2R, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) :=
    baseMin_s_eq2_O2R hk τ hτ2 hτ52 hUC hs_eq2 ha12 hS1_eq ha1S1 ha2S1
  rw [hs_eq2] at hBase_ge
  have hchR : (Nat.choose R.card 2 : ℚ) = (R.card : ℚ) * ((R.card : ℚ) - 1) / 2 := by
    by_cases hR0 : R.card = 0
    · simp [hR0]
    · have hnat : 2 * Nat.choose R.card 2 = R.card * (R.card - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self R.card).two_dvd
      have hq : ((2 * Nat.choose R.card 2 : ℕ) : ℚ) = ((R.card * (R.card - 1) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hR0)] at hq
      linarith
  rw [hchR] at hO2R_ge
  by_cases hR0 : R.card = 0
  · have h1 : (R.card : ℚ) * (7 - 3 * τ) = 0 := by rw [hR0]; norm_num
    have h2 : (R.card : ℚ) * ((R.card : ℚ) - 1) / 2 * (12 - 4 * τ) = 0 := by rw [hR0]; norm_num
    by_cases h73 : τ ≤ 7 / 3
    · simp only [h73, ↓reduceIte] at hb2; linarith
    · simp only [h73, ↓reduceIte] at hb2; linarith
  · by_cases hR1 : R.card = 1
    · have h1 : (R.card : ℚ) * (7 - 3 * τ) = 7 - 3 * τ := by rw [hR1]; norm_num
      have h2 : (R.card : ℚ) * ((R.card : ℚ) - 1) / 2 * (12 - 4 * τ) = 0 := by rw [hR1]; norm_num
      by_cases h73 : τ ≤ 7 / 3
      · simp only [h73, ↓reduceIte] at hb2; linarith
      · simp only [h73, ↓reduceIte] at hb2; linarith
    · have hRge2 : (2 : ℚ) ≤ (R.card : ℚ) := by exact_mod_cast (by omega : 2 ≤ R.card)
      have h0le : (0 : ℚ) ≤ baseSubcubeExcess k τ forbidEmpty 2 := by
        by_cases h73 : τ ≤ 7 / 3
        · simp only [h73, ↓reduceIte] at hb2; linarith
        · simp only [h73, ↓reduceIte] at hb2; linarith
      have hpoly : (0 : ℚ) ≤ (R.card : ℚ) * (7 - 3 * τ) +
          (R.card : ℚ) * ((R.card : ℚ) - 1) / 2 * (12 - 4 * τ) := by
        have h1 : (R.card : ℚ) * (7 - 3 * τ) ≥ (R.card : ℚ) * (-1 / 2) := by nlinarith
        have h2 : (R.card : ℚ) * ((R.card : ℚ) - 1) / 2 * (12 - 4 * τ) ≥
            (R.card : ℚ) * ((R.card : ℚ) - 1) / 2 * 2 := by nlinarith
        nlinarith
      linarith

/-- Regime 2 (`5 ≤ k`, `2 ≤ τ ≤ 5 / 2`): zero-search pure combinatorial lower bound on
`UCM(baseMin k)` / `UCM_+(baseMin k)` proving `∑_{X ∈ A} (|X| - τ) ≥ 0` via double-counting
(`s ≤ 1`) and outside fiber partitioning `O = X \ S₁` (`s ≥ 2`). -/
private theorem baseMin_excess_nonneg_of_tau_le_five_halves {k : ℕ} (hk : 5 ≤ k) (τ : ℚ)
    (hτ2 : 2 ≤ τ) (hτ52 : τ ≤ 5 / 2) (forbidEmpty : Bool)
    (hb0 : 1 ≤ baseSubcubeExcess k τ forbidEmpty 0)
    (hb1 : 1 ≤ baseSubcubeExcess k τ forbidEmpty 1)
    (hb2 : (if τ ≤ 7 / 3 then (0 : ℚ) else 1 / 2) ≤ baseSubcubeExcess k τ forbidEmpty 2)
    (hb3 : ∀ s, 3 ≤ s → s ≤ k - 2 → 0 ≤ baseSubcubeExcess k τ forbidEmpty s)
    (hbkm1 : ((k - 1 : ℕ) : ℚ) / 2 ≤ baseSubcubeExcess k τ forbidEmpty (k - 1))
    (hbk : 0 ≤ baseSubcubeExcess k τ forbidEmpty k)
    {A : Finset (Finset (Fin k))} (hA : IsUCM (baseMin k) A)
    (hfe : forbidEmpty = true → ∅ ∉ A) :
    0 ≤ ∑ X ∈ A, ((X.card : ℚ) - τ) := by
  let S1 : Finset (Fin k) := Finset.univ.filter (fun i => ({i} : Finset (Fin k)) ∈ A)
  let Base : Finset (Finset (Fin k)) :=
    insert Finset.univ ((S1.powerset.erase ∅).filter (fun T => T ≠ Finset.univ)) ∪
      (if (∅ : Finset (Fin k)) ∈ A then {∅} else ∅)
  have ⟨hBase_sub, hBase_ge⟩ := sum_base_subcube_ge (by omega : 2 ≤ k) τ (by linarith) forbidEmpty hA hfe
  have hUC : IsUnionClosed A := hA.2
  have hsplit : ∑ X ∈ A, ((X.card : ℚ) - τ) =
      (∑ X ∈ Base, ((X.card : ℚ) - τ)) + (∑ X ∈ A \ Base, ((X.card : ℚ) - τ)) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBase_sub]
  rw [hsplit]
  have hrest_ge2 : ∀ X ∈ A \ Base, 2 ≤ X.card ∧ X ≠ Finset.univ ∧ ¬ (X ⊆ S1) := by
    intro X hX
    have ⟨hXA, hXnotB⟩ := Finset.mem_sdiff.mp hX
    have hXneU : X ≠ Finset.univ := fun h => hXnotB (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self _ _))
    have hXne0 : X ≠ ∅ := fun h => hXnotB (Finset.mem_union_right _ (by simp [h ▸ hXA, h]))
    have hXnotS1 : ¬ (X ⊆ S1) := fun hsub =>
      hXnotB (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hXne0, Finset.mem_powerset.mpr hsub⟩, hXneU⟩)))
    have hXge2 : 2 ≤ X.card := by
      by_contra hlt
      have h1 : X.card = 1 := by
        have hpos : 0 < X.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hXne0)
        omega
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact hXnotS1 (Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXA⟩))
    exact ⟨hXge2, hXneU, hXnotS1⟩
  have hS1_le : S1.card ≤ k := by simpa using Finset.card_le_univ S1
  by_cases hs1 : S1.card ≤ 1
  · let E := A.filter (fun P => P.card = 2)
    let H := A.filter (fun X => 3 ≤ X.card ∧ X ≠ Finset.univ)
    have hrest_eq : A \ Base = E ∪ H := by
      ext X
      simp only [Finset.mem_sdiff, Finset.mem_union, E, H, Finset.mem_filter]
      constructor
      · intro hX
        have ⟨hge2, hneU, _⟩ := hrest_ge2 X (Finset.mem_sdiff.mpr hX)
        by_cases h2 : X.card = 2
        · exact Or.inl ⟨hX.1, h2⟩
        · exact Or.inr ⟨hX.1, by omega, hneU⟩
      · rintro (⟨hXA, hX2⟩ | ⟨hXA, hX3, hXneU⟩)
        · refine ⟨hXA, fun hXB => ?_⟩
          rcases Finset.mem_union.mp hXB with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · simp at hX2; omega
            · have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1').1).2
              have := Finset.card_le_card hsub; omega
          · split_ifs at h2 with h0A
            · rw [Finset.mem_singleton.mp h2] at hX2; simp at hX2
            · exact Finset.notMem_empty _ h2
        · refine ⟨hXA, fun hXB => ?_⟩
          rcases Finset.mem_union.mp hXB with h1 | h2
          · rcases Finset.mem_insert.mp h1 with rfl | h1'
            · exact hXneU rfl
            · have hsub := Finset.mem_powerset.mp (Finset.mem_erase.mp (Finset.mem_filter.mp h1').1).2
              have := Finset.card_le_card hsub; omega
          · split_ifs at h2 with h0A
            · rw [Finset.mem_singleton.mp h2] at hX3; simp at hX3
            · exact Finset.notMem_empty _ h2
    have hdisjEH : Disjoint E H := by
      rw [Finset.disjoint_left]; intro X h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
    rw [hrest_eq, Finset.sum_union hdisjEH]
    have hE_ge : -(E.card : ℚ) / 2 ≤ ∑ X ∈ E, ((X.card : ℚ) - τ) := by
      have hterm : ∀ X ∈ E, (-1 / 2 : ℚ) ≤ (X.card : ℚ) - τ := by
        intro X hX; rw [(Finset.mem_filter.mp hX).2]; push_cast; linarith
      calc
        -(E.card : ℚ) / 2 = ∑ _X ∈ E, (-1 / 2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ X ∈ E, ((X.card : ℚ) - τ) := Finset.sum_le_sum hterm
    have hH_ge : (H.card : ℚ) / 2 ≤ ∑ X ∈ H, ((X.card : ℚ) - τ) := by
      have hterm : ∀ X ∈ H, (1 / 2 : ℚ) ≤ (X.card : ℚ) - τ := by
        intro X hX
        have h3 : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hX).2.1
        linarith
      calc
        (H.card : ℚ) / 2 = ∑ _X ∈ H, (1 / 2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ X ∈ H, ((X.card : ℚ) - τ) := Finset.sum_le_sum hterm
    have hdc := pair_union_double_count hk hUC
    have hdc_q : (E.card : ℚ) * ((E.card : ℚ) - 1) ≤ 6 * (H.card : ℚ) := by
      by_cases hE0 : E.card = 0
      · simp [hE0]
      · have hq : ((E.card * (E.card - 1) : ℕ) : ℚ) ≤ ((6 * H.card : ℕ) : ℚ) := by exact_mod_cast hdc
        push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hE0)] at hq
        exact hq
    have hquad : (0 : ℚ) ≤ ((E.card : ℚ) - 3) * ((E.card : ℚ) - 4) := by
      have hnat : (E.card : ℤ) ≤ 3 ∨ 4 ≤ (E.card : ℤ) := by omega
      rcases hnat with h | h
      · have hq : (E.card : ℚ) ≤ 3 := by exact_mod_cast h
        nlinarith
      · have hq : 4 ≤ (E.card : ℚ) := by exact_mod_cast h
        nlinarith
    have hb_ge1 : 1 ≤ baseSubcubeExcess k τ forbidEmpty S1.card := by
      have : S1.card = 0 ∨ S1.card = 1 := by omega
      rcases this with h | h <;> rw [h]
      · exact hb0
      · exact hb1
    linarith
  · have hs2 : 2 ≤ S1.card := by omega
    have hsing_in : ∀ a ∈ S1, ({a} : Finset (Fin k)) ∈ A :=
      fun a ha => (Finset.mem_filter.mp ha).2
    by_cases hs_large : k - 1 ≤ S1.card
    · have hpairs_le : ((A \ Base).filter (fun X => X.card = 2)).card ≤
          if S1.card = k then 0 else k - 1 := by
        by_cases hsk : S1.card = k
        · simp only [hsk, ↓reduceIte]
          have hS1u : S1 = Finset.univ := Finset.eq_univ_of_card S1 (by simpa using hsk)
          have hemp : (A \ Base).filter (fun X => X.card = 2) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro X hX
            exact (hrest_ge2 X (Finset.mem_filter.mp hX).1).2.2 (hS1u ▸ Finset.subset_univ X)
          rw [hemp, Finset.card_empty]
        · simp only [hsk, ↓reduceIte]
          have hsc : (S1ᶜ).card = 1 := by
            have := Finset.card_add_card_compl S1; rw [Fintype.card_fin] at this; omega
          obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsc
          have hvnot : v ∉ S1 := Finset.mem_compl.mp (hv ▸ Finset.mem_singleton_self v)
          have hsub : (A \ Base).filter (fun X => X.card = 2) ⊆ S1.image (fun a => ({a, v} : Finset (Fin k))) := by
            intro X hX
            have ⟨hXrest, hX2⟩ := Finset.mem_filter.mp hX
            have hnotS1 := (hrest_ge2 X hXrest).2.2
            have hvX : v ∈ X := by
              by_contra hvnotX
              apply hnotS1
              intro x hxX
              by_contra hxnot
              have : x ∈ S1ᶜ := Finset.mem_compl.mpr hxnot
              rw [hv, Finset.mem_singleton] at this
              exact hvnotX (this ▸ hxX)
            have her1 : (X.erase v).card = 1 := by rw [Finset.card_erase_of_mem hvX, hX2]
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp her1
            have haX : a ∈ X := (Finset.mem_erase.mp (ha ▸ Finset.mem_singleton_self a)).2
            have hav : a ≠ v := (Finset.mem_erase.mp (ha ▸ Finset.mem_singleton_self a)).1
            have haS1 : a ∈ S1 := by
              by_contra hanot
              have : a ∈ S1ᶜ := Finset.mem_compl.mpr hanot
              rw [hv, Finset.mem_singleton] at this
              exact hav this
            refine Finset.mem_image.mpr ⟨a, haS1, ?_⟩
            rw [← Finset.insert_erase hvX, ha, Finset.pair_comm]
          have hle := Finset.card_le_card hsub
          have hle2 := le_trans hle Finset.card_image_le
          omega
      have hrest_ge : -(if S1.card = k then (0 : ℚ) else ((k - 1 : ℕ) : ℚ) / 2) ≤
          ∑ X ∈ A \ Base, ((X.card : ℚ) - τ) := by
        let R2 := (A \ Base).filter (fun X => X.card = 2)
        let R3 := (A \ Base).filter (fun X => 3 ≤ X.card)
        have hpart : A \ Base = R2 ∪ R3 := by
          ext X; simp only [Finset.mem_union, R2, R3, Finset.mem_filter]
          constructor
          · intro hX; have h2 := (hrest_ge2 X hX).1
            by_cases hc : X.card = 2
            · exact Or.inl ⟨hX, hc⟩
            · exact Or.inr ⟨hX, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hd : Disjoint R2 R3 := by
          rw [Finset.disjoint_left]; intro X h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        rw [hpart, Finset.sum_union hd]
        have hR3 : 0 ≤ ∑ X ∈ R3, ((X.card : ℚ) - τ) :=
          Finset.sum_nonneg fun X hX => by
            have h3 : (3 : ℚ) ≤ (X.card : ℚ) := by exact_mod_cast (Finset.mem_filter.mp hX).2
            linarith
        have hR2 : -(R2.card : ℚ) / 2 ≤ ∑ X ∈ R2, ((X.card : ℚ) - τ) := by
          calc
            -(R2.card : ℚ) / 2 = ∑ _X ∈ R2, (-1 / 2 : ℚ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ X ∈ R2, ((X.card : ℚ) - τ) := Finset.sum_le_sum fun X hX => by
              rw [(Finset.mem_filter.mp hX).2]; push_cast; linarith
        by_cases hsk : S1.card = k
        · simp only [hsk, ↓reduceIte] at hpairs_le ⊢
          have hR2e : R2 = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hpairs_le)
          rw [hR2e, Finset.sum_empty]; linarith
        · simp only [hsk, ↓reduceIte] at hpairs_le ⊢
          have hq : (R2.card : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast hpairs_le
          linarith
      by_cases hsk : S1.card = k
      · simp only [hsk, ↓reduceIte] at hrest_ge; rw [hsk] at hBase_ge; linarith
      · have hsm1 : S1.card = k - 1 := by omega
        simp only [hsk, ↓reduceIte] at hrest_ge; rw [hsm1] at hBase_ge; linarith
    · have hs_le_km2 : S1.card ≤ k - 2 := by omega
      by_cases hs3 : 3 ≤ S1.card
      · let OutAll : Finset (Finset (Fin k)) := (S1ᶜ).powerset.erase ∅
        have hmaps_O : ∀ X ∈ A \ Base, X \ S1 ∈ OutAll := by
          intro X hX
          have hnotS1 := (hrest_ge2 X hX).2.2
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr ?_⟩
          · intro hemp; exact hnotS1 (Finset.sdiff_eq_empty_iff_subset.mp hemp)
          · intro x hx; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_O]
        have hsumO : 0 ≤ ∑ O ∈ OutAll, ∑ X ∈ (A \ Base).filter (fun X => X \ S1 = O), ((X.card : ℚ) - τ) := by
          refine Finset.sum_nonneg fun O hO => ?_
          by_cases hO1 : O.card = 1
          · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hO1
            have hvnot : v ∉ S1 := Finset.mem_compl.mp
              (Finset.mem_powerset.mp (Finset.mem_erase.mp hO).2 (Finset.mem_singleton_self v))
            exact baseMin_fiber_O_eq1_s_ge3_nonneg hk τ hτ52 hUC hs3 hsing_in v hvnot hrest_ge2
          · by_cases hO2 : O.card = 2
            · exact baseMin_fiber_O_eq2_nonneg hk τ hτ52 hUC hs2 hsing_in
                (Finset.mem_powerset.mp (Finset.mem_erase.mp hO).2) hO2
            · have hOpos : 0 < O.card :=
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hO).1)
              exact baseMin_fiber_O_ge3_nonneg τ hτ52 (by omega)
        linarith [hb3 S1.card hs3 hs_le_km2]
      · exact baseMin_excess_case_s_eq2 hk τ hτ2 hτ52 forbidEmpty hb2 hUC (by omega) hsing_in
          hBase_ge hrest_ge2

private theorem baseMin_ucmLower_of_excess {k : ℕ} (hk : 1 ≤ k) (c : ℚ)
    (h : ∀ A, IsUCM (baseMin k) A → 0 ≤ ∑ X ∈ A, ((X.card : ℚ) - (k : ℚ) * c)) :
    UCMLowerBound (baseMin k) c := by
  refine ⟨uniformWeight k, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
  have h0 := h A hA
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h0
  rw [weightedFreqSum_uniformWeight]
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hkpos]
  linarith

private theorem baseMin_ucmPlusLower_of_excess {k : ℕ} (hk : 1 ≤ k) (c : ℚ)
    (h : ∀ A, IsUCMPlus (baseMin k) A → 0 ≤ ∑ X ∈ A, ((X.card : ℚ) - (k : ℚ) * c)) :
    UCMPlusLowerBound (baseMin k) c := by
  refine ⟨uniformWeight k, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
  have h0 := h A hA
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h0
  rw [weightedFreqSum_uniformWeight]
  have hkpos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hkpos]
  linarith

/-- **Theorem 2(b) — Complete Exact Minimax Spectrum (`k = 2..8`):**
Pure-kernel proof of ALL `14` exact values of Wójcik's $c_{\text{Poonen}}(\{\emptyset, [k]\}) = s_k$
and our empty-free floor $c_{\text{Poonen}}^+(\{\emptyset, [k]\})$ across $k = 2, \dots, 8$
(`m1-report.md` §2 table verbatim). -/
theorem minima_spectrum_k2_to_k8 :
    (HasExactUCMValue (baseMin 2) (1 / 2) ∧ HasExactUCMPlusValue (baseMin 2) (2 / 3)) ∧
    (HasExactUCMValue (baseMin 3) (4 / 9) ∧ HasExactUCMPlusValue (baseMin 3) (4 / 7)) ∧
    (HasExactUCMValue (baseMin 4) (2 / 5) ∧ HasExactUCMPlusValue (baseMin 4) (1 / 2)) ∧
    (HasExactUCMValue (baseMin 5) (9 / 25) ∧ HasExactUCMPlusValue (baseMin 5) (17 / 40)) ∧
    (HasExactUCMValue (baseMin 6) (1 / 3) ∧ HasExactUCMPlusValue (baseMin 6) (3 / 8)) ∧
    (HasExactUCMValue (baseMin 7) (19 / 63) ∧ HasExactUCMPlusValue (baseMin 7) (19 / 56)) ∧
    (HasExactUCMValue (baseMin 8) (5 / 18) ∧ HasExactUCMPlusValue (baseMin 8) (5 / 16)) := by
  have hchk2 : ∀ (k : ℕ) (hk : 2 ≤ k) (c : ℚ), 0 ≤ (k : ℚ) * c → (k : ℚ) * c ≤ 2 →
      (∀ s ≤ k, 0 ≤ baseSubcubeExcess k ((k : ℚ) * c) false s) → UCMLowerBound (baseMin k) c :=
    fun k hk c h0 h2 hb => baseMin_ucmLower_of_excess (by omega) c fun A hA =>
      baseMin_excess_nonneg_of_tau_le_two hk _ h0 h2 false hb hA (fun h => by simp at h)
  have hchk2p : ∀ (k : ℕ) (hk : 2 ≤ k) (c : ℚ), 0 ≤ (k : ℚ) * c → (k : ℚ) * c ≤ 2 →
      (∀ s ≤ k, 0 ≤ baseSubcubeExcess k ((k : ℚ) * c) true s) → UCMPlusLowerBound (baseMin k) c :=
    fun k hk c h0 h2 hb => baseMin_ucmPlusLower_of_excess (by omega) c fun A hA =>
      baseMin_excess_nonneg_of_tau_le_two hk _ h0 h2 true hb hA.toUCM (fun _ => hA.2)
  have c42 : Nat.choose 4 2 = 6 := by decide
  have c52 : Nat.choose 5 2 = 10 := by decide
  have c53 : Nat.choose 5 3 = 10 := by decide
  have c62 : Nat.choose 6 2 = 15 := by decide
  have c63 : Nat.choose 6 3 = 20 := by decide
  have c64 : Nat.choose 6 4 = 15 := by decide
  have c72 : Nat.choose 7 2 = 21 := by decide
  have c73 : Nat.choose 7 3 = 35 := by decide
  have c74 : Nat.choose 7 4 = 35 := by decide
  have c75 : Nat.choose 7 5 = 21 := by decide
  have c82 : Nat.choose 8 2 = 28 := by decide
  have c83 : Nat.choose 8 3 = 56 := by decide
  have c84 : Nat.choose 8 4 = 70 := by decide
  have c85 : Nat.choose 8 5 = 56 := by decide
  have c86 : Nat.choose 8 6 = 28 := by decide
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- k = 2, c_Poonen = 1/2
    refine ⟨hchk2 2 (by omega) (1 / 2) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess]),
      ucmUpperBound_half (baseMin 2)⟩
  · -- k = 2, c_Poonen+ = 2/3
    refine ⟨hchk2p 2 (by omega) (2 / 3) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess]),
      by convert baseMin_ucmPlusUpperBound_full (k := 2) (by omega) using 1; norm_num⟩
  · -- k = 3, c_Poonen = 4/9
    refine ⟨hchk2 3 (by omega) (4 / 9) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top]),
      by convert baseMin_ucmUpperBound_subcube (k := 3) (m := 1) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 3, c_Poonen+ = 4/7
    refine ⟨hchk2p 3 (by omega) (4 / 7) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top]),
      by convert baseMin_ucmPlusUpperBound_full (k := 3) (by omega) using 1; norm_num⟩
  · -- k = 4, c_Poonen = 2/5
    refine ⟨hchk2 4 (by omega) (2 / 5) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42]),
      by convert baseMin_ucmUpperBound_subcube (k := 4) (m := 2) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 4, c_Poonen+ = 1/2
    refine ⟨hchk2p 4 (by omega) (1 / 2) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42]),
      by convert baseMin_ucmPlusUpperBound_subcube (k := 4) (m := 2) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 5, c_Poonen = 9/25
    refine ⟨hchk2 5 (by omega) (9 / 25) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42, c52, c53]),
      by convert baseMin_ucmUpperBound_subcube (k := 5) (m := 2) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 5, c_Poonen+ = 17/40 (τ = 17/8)
    refine ⟨baseMin_ucmPlusLower_of_excess (by omega) (17 / 40) (fun A hA =>
      baseMin_excess_nonneg_of_tau_le_five_halves (k := 5) (by omega) _ (by norm_num) (by norm_num) true
        (by norm_num [baseSubcubeExcess]) (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (fun s h1 h2 => by interval_cases s; norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c52, c53])
        hA.toUCM (fun _ => hA.2)),
      by convert baseMin_ucmPlusUpperBound_subcube (k := 5) (m := 3) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 6, c_Poonen = 1/3
    refine ⟨hchk2 6 (by omega) (1 / 3) (by norm_num) (by norm_num) (fun s hs => by
      interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42, c52, c53, c62, c63, c64]),
      by convert baseMin_ucmUpperBound_subcube (k := 6) (m := 2) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 6, c_Poonen+ = 3/8 (τ = 9/4)
    refine ⟨baseMin_ucmPlusLower_of_excess (by omega) (3 / 8) (fun A hA =>
      baseMin_excess_nonneg_of_tau_le_five_halves (k := 6) (by omega) _ (by norm_num) (by norm_num) true
        (by norm_num [baseSubcubeExcess]) (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (fun s h1 h2 => by interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c52, c53])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c62, c63, c64])
        hA.toUCM (fun _ => hA.2)),
      by convert baseMin_ucmPlusUpperBound_subcube (k := 6) (m := 3) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 7, c_Poonen = 19/63 (τ = 19/9)
    refine ⟨baseMin_ucmLower_of_excess (by omega) (19 / 63) (fun A hA =>
      baseMin_excess_nonneg_of_tau_le_five_halves (k := 7) (by omega) _ (by norm_num) (by norm_num) false
        (by norm_num [baseSubcubeExcess]) (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (fun s h1 h2 => by interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42, c52, c53])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c62, c63, c64])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c72, c73, c74, c75])
        hA (fun h => by simp at h)),
      by convert baseMin_ucmUpperBound_subcube (k := 7) (m := 3) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 7, c_Poonen+ = 19/56 (τ = 19/8)
    refine ⟨baseMin_ucmPlusLower_of_excess (by omega) (19 / 56) (fun A hA =>
      baseMin_excess_nonneg_of_tau_le_five_halves (k := 7) (by omega) _ (by norm_num) (by norm_num) true
        (by norm_num [baseSubcubeExcess]) (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (fun s h1 h2 => by interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42, c52, c53])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c62, c63, c64])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c72, c73, c74, c75])
        hA.toUCM (fun _ => hA.2)),
      by convert baseMin_ucmPlusUpperBound_subcube (k := 7) (m := 3) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 8, c_Poonen = 5/18 (τ = 20/9)
    refine ⟨baseMin_ucmLower_of_excess (by omega) (5 / 18) (fun A hA =>
      baseMin_excess_nonneg_of_tau_le_five_halves (k := 8) (by omega) _ (by norm_num) (by norm_num) false
        (by norm_num [baseSubcubeExcess]) (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (fun s h1 h2 => by interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42, c52, c53, c62, c63, c64])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c72, c73, c74, c75])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c82, c83, c84, c85, c86])
        hA (fun h => by simp at h)),
      by convert baseMin_ucmUpperBound_subcube (k := 8) (m := 3) (by omega) (by omega) (by omega) using 1; norm_num⟩
  · -- k = 8, c_Poonen+ = 5/16 (τ = 5/2)
    refine ⟨baseMin_ucmPlusLower_of_excess (by omega) (5 / 16) (fun A hA =>
      baseMin_excess_nonneg_of_tau_le_five_halves (k := 8) (by omega) _ (by norm_num) (by norm_num) true
        (by norm_num [baseSubcubeExcess]) (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top])
        (fun s h1 h2 => by interval_cases s <;> norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c42, c52, c53, c62, c63, c64])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c72, c73, c74, c75])
        (by norm_num [baseSubcubeExcess, Finset.sum_Icc_succ_top, c82, c83, c84, c85, c86])
        hA.toUCM (fun _ => hA.2)),
      by convert baseMin_ucmPlusUpperBound_subcube (k := 8) (m := 3) (by omega) (by omega) (by omega) using 1; norm_num⟩

/-! ## 3. Theorem 2(c): Solver-Free Codimension-2 Certificates at $k = 8, 9$ & Coatom Cutoff -/

/-! ### Part 3A: $k = 8$ — All 5 Non-Isomorphic 25-Edge Graphs & Universal `FC(6, 8) ≥ 26` -/

/-- Given a 3-edge missing graph `H` (a family of 2-subsets of `Fin 8`), the 25-element family
of 6-subsets `{[8] \ e : e ∈ C([8], 2) \ H}`. -/
def k8SixSets (H : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8)) :=
  ((Finset.univ : Finset (Fin 8)).powersetCard 6).filter (fun S => Sᶜ ∉ H)

/-- Union-closure (with `∅`) of `k8SixSets H`: `{∅} ∪ {S : 6 ≤ |S| ∧ Sᶜ ∉ H}`. -/
def k8Closure25 (H : Finset (Finset (Fin 8))) : Finset (Finset (Fin 8)) :=
  insert ∅ (Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H))

/-- Subcube module `A_U(H) = 2^U ∪ {S : 6 ≤ |S| ∧ Sᶜ ∉ H}` in `UCM(k8Closure25 H)`. -/
def k8SubcubeMod (H : Finset (Finset (Fin 8))) (U : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  Finset.univ.filter (fun S : Finset (Fin 8) => S ⊆ U ∨ (6 ≤ S.card ∧ Sᶜ ∉ H))

theorem k8Closure25_isUnionClosed {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) : IsUnionClosed (k8Closure25 H) := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · simpa using hB
  · have ⟨hAc, hAn⟩ := (Finset.mem_filter.mp hA').2
    refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      le_trans hAc (Finset.card_le_card Finset.subset_union_left), ?_⟩)
    intro hmem
    have hcard6 : (A ∪ B).card = 6 := by
      have hc2 := hH2 _ hmem
      have htot := Finset.card_add_card_compl (A ∪ B)
      rw [Fintype.card_fin] at htot; omega
    have hAeq : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    exact hAn (hAeq.symm ▸ hmem)

theorem k8SubcubeMod_isUCM {H : Finset (Finset (Fin 8))} (hH2 : ∀ e ∈ H, e.card = 2)
    (U : Finset (Fin 8)) : IsUCM (k8Closure25 H) (k8SubcubeMod H U) := by
  have hmem_of_ge6 : ∀ X : Finset (Fin 8), 6 ≤ X.card → Xᶜ ∉ H → X ∈ k8SubcubeMod H U :=
    fun X hc hn => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hc, hn⟩⟩
  have hUC : IsUnionClosed (k8SubcubeMod H U) := by
    intro A hA B hB
    have hA' := (Finset.mem_filter.mp hA).2
    have hB' := (Finset.mem_filter.mp hB).2
    rcases hA' with hAU | ⟨hAc, hAn⟩
    · rcases hB' with hBU | ⟨hBc, hBn⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.union_subset hAU hBU)⟩
      · refine hmem_of_ge6 (A ∪ B) (le_trans hBc (Finset.card_le_card Finset.subset_union_right)) ?_
        intro hmem
        have hcard6 : (A ∪ B).card = 6 := by
          have hc2 := hH2 _ hmem
          have htot := Finset.card_add_card_compl (A ∪ B); rw [Fintype.card_fin] at htot; omega
        have hBeq : B = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
        exact hBn (hBeq.symm ▸ hmem)
    · refine hmem_of_ge6 (A ∪ B) (le_trans hAc (Finset.card_le_card Finset.subset_union_left)) ?_
      intro hmem
      have hcard6 : (A ∪ B).card = 6 := by
        have hc2 := hH2 _ hmem
        have htot := Finset.card_add_card_compl (A ∪ B); rw [Fintype.card_fin] at htot; omega
      have hAeq : A = A ∪ B := Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
      exact hAn (hAeq.symm ▸ hmem)
  have hBsub : k8Closure25 H ⊆ k8SubcubeMod H U := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.empty_subset U)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp hB').2⟩
  exact ⟨⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.empty_subset U)⟩⟩,
    fun X hX Y hY => hUC X hX Y (hBsub hY)⟩, hUC⟩

theorem k8Closure25_generated {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3)
    (F : Finset (Finset (Fin 8))) (hUC : IsUnionClosed F) (h0 : ∅ ∈ F)
    (hsub : k8SixSets H ⊆ F) : k8Closure25 H ⊆ F := by
  intro S hS
  rcases Finset.mem_insert.mp hS with rfl | hS'
  · exact h0
  · have ⟨hSc, hSn⟩ := (Finset.mem_filter.mp hS').2
    by_cases h6 : S.card = 6
    · exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h6⟩, hSn⟩)
    · -- First show every 7-set univ.erase v ∈ F (since deg_H(v) ≤ 3, deg_G(v) ≥ 4 ≥ 2)!
      have h7_in : ∀ v : Fin 8, Finset.univ.erase v ∈ F := by
        intro v
        let badV : Finset (Fin 8) := (H.filter (fun e => v ∈ e)).biUnion (fun e => e.erase v)
        have hbad_le : badV.card ≤ 3 := by
          calc
            badV.card ≤ ∑ e ∈ H.filter (fun e => v ∈ e), (e.erase v).card := Finset.card_biUnion_le
            _ = ∑ _e ∈ H.filter (fun e => v ∈ e), 1 := Finset.sum_congr rfl fun e he => by
                have ⟨heH, hve⟩ := Finset.mem_filter.mp he
                rw [Finset.card_erase_of_mem hve, hH2 e heH]
            _ ≤ H.card := by
                rw [Finset.sum_const, smul_eq_mul, mul_one]
                exact Finset.card_le_card (Finset.filter_subset _ _)
            _ = 3 := hH3
        let goodV : Finset (Fin 8) := (Finset.univ.erase v) \ badV
        have hgood_ge2 : 2 ≤ goodV.card := by
          have h1 : (Finset.univ.erase v).card = 7 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
          have h2 : goodV.card + (Finset.univ.erase v ∩ badV).card = (Finset.univ.erase v).card :=
            Finset.card_sdiff_add_card_inter (Finset.univ.erase v) badV
          have h3 : (Finset.univ.erase v ∩ badV).card ≤ badV.card := Finset.card_le_card Finset.inter_subset_right
          omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < goodV.card)
        have hmk6 : ∀ u ∈ goodV, ({v, u} : Finset (Fin 8))ᶜ ∈ k8SixSets H := by
          intro u hu
          have ⟨huv_er, hunotbad⟩ := Finset.mem_sdiff.mp hu
          have huv : u ≠ v := (Finset.mem_erase.mp huv_er).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair huv.symm]
          · rw [compl_compl]
            intro hmemH
            apply hunotbad
            exact Finset.mem_biUnion.mpr ⟨{v, u}, Finset.mem_filter.mpr ⟨hmemH, by simp⟩,
              Finset.mem_erase.mpr ⟨huv, by simp⟩⟩
        have hunion : ({v, a} : Finset (Fin 8))ᶜ ∪ ({v, b} : Finset (Fin 8))ᶜ = Finset.univ.erase v := by
          ext x
          simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton,
            Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hxv : x = v
          · simp [hxv]
          · by_cases hxa : x = a
            · have hxb : x ≠ b := hxa ▸ hab
              simp [hxv, hxb]
            · simp [hxv, hxa]
        rw [← hunion]
        exact hUC _ (hsub (hmk6 a ha)) _ (hsub (hmk6 b hb))
      by_cases h7 : S.card = 7
      · have hcomp1 : (Sᶜ).card = 1 := by
          have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; omega
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcomp1
        have hSeq : S = Finset.univ.erase v := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          have : x ∈ Sᶜ ↔ x = v := by rw [hv, Finset.mem_singleton]
          simpa [Finset.mem_compl] using not_congr this
        rw [hSeq]; exact h7_in v
      · have h8 : S.card = 8 := by
          have hle : S.card ≤ 8 := by simpa using Finset.card_le_univ S
          omega
        have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h8)
        have hunion : Finset.univ.erase (0 : Fin 8) ∪ Finset.univ.erase (1 : Fin 8) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
          by_cases hx : x = 0
          · right; rw [hx]; decide
          · left; exact hx
        rw [hSu, ← hunion]
        exact hUC _ (h7_in 0) _ (h7_in 1)

private theorem card_fin8_ge6 :
    (Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card)).card = 37 := by
  have heq : Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card) =
      (Finset.univ : Finset (Fin 8)).powersetCard 6 ∪
      (Finset.univ : Finset (Fin 8)).powersetCard 7 ∪
      (Finset.univ : Finset (Fin 8)).powersetCard 8 := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    have hle : S.card ≤ 8 := by simpa using Finset.card_le_univ S
    omega
  have hd67 : Disjoint ((Finset.univ : Finset (Fin 8)).powersetCard 6)
      ((Finset.univ : Finset (Fin 8)).powersetCard 7) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have := (Finset.mem_powersetCard.mp h1).2
    have := (Finset.mem_powersetCard.mp h2).2; omega
  have hd678 : Disjoint ((Finset.univ : Finset (Fin 8)).powersetCard 6 ∪
      (Finset.univ : Finset (Fin 8)).powersetCard 7)
      ((Finset.univ : Finset (Fin 8)).powersetCard 8) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have h8 := (Finset.mem_powersetCard.mp h2).2
    rcases Finset.mem_union.mp h1 with h6 | h7
    · have := (Finset.mem_powersetCard.mp h6).2; omega
    · have := (Finset.mem_powersetCard.mp h7).2; omega
  rw [heq, Finset.card_union_of_disjoint hd678, Finset.card_union_of_disjoint hd67,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin]
  decide

private theorem card_fin8_ge6_mem (i : Fin 8) :
    (Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ i ∈ S)).card = 29 := by
  let Ui := (Finset.univ : Finset (Fin 8)).erase i
  let T := Ui.powersetCard 5 ∪ Ui.powersetCard 6 ∪ Ui.powersetCard 7
  have hbij : (Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ i ∈ S)).card = T.card := by
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S hS
      obtain ⟨h6, hiS⟩ := (Finset.mem_filter.mp hS).2
      have hle : S.card ≤ 8 := by simpa using Finset.card_le_univ S
      have hsub : S.erase i ⊆ Ui := fun x hx =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
      have hcard : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hiS
      simp only [T, Finset.mem_union, Finset.mem_powersetCard]
      by_cases h6e : S.card = 6
      · left; left; exact ⟨hsub, by omega⟩
      · by_cases h7e : S.card = 7
        · left; right; exact ⟨hsub, by omega⟩
        · right; exact ⟨hsub, by omega⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2.2,
        ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2.2, heq]
    · intro U hU
      have hiU : i ∉ U := by
        simp only [T, Finset.mem_union, Finset.mem_powersetCard] at hU
        have hsub : U ⊆ Ui := by rcases hU with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
        exact fun hi => (Finset.notMem_erase i Finset.univ) (hsub hi)
      have hU5 : 5 ≤ U.card := by
        simp only [T, Finset.mem_union, Finset.mem_powersetCard] at hU
        rcases hU with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> omega
      refine ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self _ _⟩,
        Finset.erase_insert hiU⟩
      rw [Finset.card_insert_of_notMem hiU]; omega
  have hd56 : Disjoint (Ui.powersetCard 5) (Ui.powersetCard 6) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have := (Finset.mem_powersetCard.mp h1).2
    have := (Finset.mem_powersetCard.mp h2).2; omega
  have hd567 : Disjoint (Ui.powersetCard 5 ∪ Ui.powersetCard 6) (Ui.powersetCard 7) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    have h7 := (Finset.mem_powersetCard.mp h2).2
    rcases Finset.mem_union.mp h1 with h5 | h6
    · have := (Finset.mem_powersetCard.mp h5).2; omega
    · have := (Finset.mem_powersetCard.mp h6).2; omega
  rw [hbij, Finset.card_union_of_disjoint hd567, Finset.card_union_of_disjoint hd56,
    Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  decide

/-- Closed-form pure-kernel cardinality & atom frequency evaluator for `k8SubcubeMod H U`
when `|U| = 7` (coatom) or `|U| = 6` (codimension-2), avoiding 256-subset brute force! -/
theorem k8SubcubeMod_card_coatom {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3) (j : Fin 8) :
    (k8SubcubeMod H (Finset.univ.erase j)).card = 154 + (H.filter (fun e => j ∈ e)).card := by
  let U := Finset.univ.erase j
  let P := U.powerset
  let Q := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H)
  have heq : k8SubcubeMod H U = P ∪ Q := by
    ext S; simp [k8SubcubeMod, P, Q, Finset.mem_powerset]
  have hP : P.card = 128 := by
    rw [Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      Fintype.card_fin]; norm_num
  have hQ : Q.card = 34 := by
    let allGe6 := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card)
    have hGe6_card : allGe6.card = 37 := card_fin8_ge6
    let rem6 := H.image compl
    have hrem_sub : rem6 ⊆ allGe6 := by
      intro S hS; obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hH2 e heH]
    have hQeq : Q = allGe6 \ rem6 := by
      ext S; simp only [Q, allGe6, rem6, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨h6, hnot⟩
        exact ⟨h6, fun ⟨e, heH, heq⟩ => hnot (by rw [← heq, compl_compl]; exact heH)⟩
      · rintro ⟨h6, hnot⟩
        exact ⟨h6, fun hS => hnot ⟨Sᶜ, hS, compl_compl S⟩⟩
    rw [hQeq, Finset.card_sdiff_of_subset hrem_sub, hGe6_card,
      Finset.card_image_of_injective _ compl_injective, hH3]
  have hPQ : (P ∩ Q).card = 8 - (H.filter (fun e => j ∈ e)).card := by
    let Pge6 := P.filter (fun S => 6 ≤ S.card)
    have hPge6 : Pge6.card = 8 := by
      have h1 : Pge6 = insert U (U.powersetCard 6) := by
        ext S; simp only [Pge6, P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
          Finset.mem_powersetCard]
        have hUc : U.card = 7 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        constructor
        · rintro ⟨hSU, h6⟩
          have hle := Finset.card_le_card hSU
          by_cases h7 : S.card = 7
          · left; exact Finset.eq_of_subset_of_card_le hSU (by omega)
          · right; exact ⟨hSU, by omega⟩
        · rintro (rfl | ⟨hSU, h6⟩)
          · exact ⟨Finset.Subset.rfl, by omega⟩
          · exact ⟨hSU, by omega⟩
      have hUnot : U ∉ U.powersetCard 6 := by
        intro h; have := (Finset.mem_powersetCard.mp h).2
        have hUc : U.card = 7 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      rw [h1, Finset.card_insert_of_notMem hUnot, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      decide
    let remInP := (H.filter (fun e => j ∈ e)).image compl
    have hremInP_sub : remInP ⊆ Pge6 := by
      intro S hS; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
      have ⟨heH, hje⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun hxj => (Finset.mem_compl.mp hx) (hxj ▸ hje), Finset.mem_univ _⟩
      · rw [Finset.card_compl, Fintype.card_fin, hH2 e heH]
    have hPQeq : P ∩ Q = Pge6 \ remInP := by
      ext S
      simp only [Finset.mem_inter, Finset.mem_sdiff, Pge6, P, Q, remInP, Finset.mem_filter,
        Finset.mem_powerset, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hSU, h6, hnot⟩
        refine ⟨⟨hSU, h6⟩, ?_⟩
        rintro ⟨e, ⟨heH, _⟩, heq⟩
        exact hnot (by rw [← heq, compl_compl]; exact heH)
      · rintro ⟨⟨hSU, h6⟩, hnot⟩
        refine ⟨hSU, h6, fun hS => ?_⟩
        have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr fun hjS => (Finset.notMem_erase j Finset.univ) (hSU hjS)
        exact hnot ⟨Sᶜ, ⟨hS, hjSc⟩, compl_compl S⟩
    rw [hPQeq, Finset.card_sdiff_of_subset hremInP_sub, hPge6,
      Finset.card_image_of_injective _ compl_injective]
  have hle3 : (H.filter (fun e => j ∈ e)).card ≤ 3 :=
    hH3 ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have hinc := Finset.card_union_add_card_inter P Q
  rw [heq]
  omega

theorem k8SubcubeMod_freq_coatom {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3) (j i : Fin 8) :
    elementFreq (k8SubcubeMod H (Finset.univ.erase j)) i =
      if i = j then 26 + (H.filter (fun e => j ∈ e)).card
      else 86 - (H.filter (fun e => i ∉ e ∧ j ∉ e)).card := by
  let U := Finset.univ.erase j
  let Pi := U.powerset.filter (fun S => i ∈ S)
  let Qi := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H ∧ i ∈ S)
  have heq : (k8SubcubeMod H U).filter (fun S => i ∈ S) = Pi ∪ Qi := by
    ext S; simp only [k8SubcubeMod, Pi, Qi, Finset.mem_filter, Finset.mem_union,
      Finset.mem_powerset, Finset.mem_univ, true_and]; tauto
  have hQi_card : Qi.card = 26 + (H.filter (fun e => i ∈ e)).card := by
    let allGe6i := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ i ∈ S)
    have hGe6i_card : allGe6i.card = 29 := card_fin8_ge6_mem i
    let remi := (H.filter (fun e => i ∉ e)).image compl
    have hsub : remi ⊆ allGe6i := by
      intro S hS; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
      have ⟨heH, hie⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_compl, Fintype.card_fin, hH2 e heH], Finset.mem_compl.mpr hie⟩
    have hQeq : Qi = allGe6i \ remi := by
      ext S; simp only [Qi, allGe6i, remi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨h6, hnot, hiS⟩
        exact ⟨⟨h6, hiS⟩, fun ⟨e, ⟨heH, _⟩, heq⟩ => hnot (by rw [← heq, compl_compl]; exact heH)⟩
      · rintro ⟨⟨h6, hiS⟩, hnot⟩
        exact ⟨h6, fun hS => hnot ⟨Sᶜ, ⟨hS, by simpa using hiS⟩, compl_compl S⟩, hiS⟩
    have hsum3 := card_filter_add_card_filter_not H (fun e => i ∈ e)
    rw [hQeq, Finset.card_sdiff_of_subset hsub, hGe6i_card,
      Finset.card_image_of_injective _ compl_injective]
    omega
  unfold elementFreq
  rw [heq]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hPi0 : Pi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
      exact (Finset.notMem_erase i Finset.univ)
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
    rw [hPi0, Finset.empty_union, hQi_card]
  · simp only [hij, ↓reduceIte]
    have hiU : i ∈ U := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    have hPi_card : Pi.card = 64 := by
      rw [card_powerset_filter_mem U hiU,
        Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; norm_num
    have hPQi : (Pi ∩ Qi).card = 7 - (H.filter (fun e => j ∈ e ∧ i ∉ e)).card := by
      let Pge6i := Pi.filter (fun S => 6 ≤ S.card)
      have hPge6i_card : Pge6i.card = 7 := by
        have h1 : Pge6i = insert U ((U.erase i).powersetCard 5 |>.image (insert i)) := by
          ext S
          simp only [Pge6i, Pi, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
            Finset.mem_image, Finset.mem_powersetCard]
          have hUc : U.card = 7 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          constructor
          · rintro ⟨⟨hSU, hiS⟩, h6⟩
            have hle := Finset.card_le_card hSU
            by_cases h7 : S.card = 7
            · left; exact Finset.eq_of_subset_of_card_le hSU (by omega)
            · right
              refine ⟨S.erase i, ⟨Finset.erase_subset_erase i hSU, ?_⟩, Finset.insert_erase hiS⟩
              rw [Finset.card_erase_of_mem hiS]; omega
          · rintro (rfl | ⟨T, ⟨hTU, hT5⟩, rfl⟩)
            · exact ⟨⟨Finset.Subset.rfl, hiU⟩, by omega⟩
            · have hiT : i ∉ T := fun h => (Finset.notMem_erase i U) (hTU h)
              exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hiU, Finset.Subset.trans hTU (Finset.erase_subset i U)⟩,
                Finset.mem_insert_self i T⟩, by rw [Finset.card_insert_of_notMem hiT, hT5]⟩
        have hUnot : U ∉ ((U.erase i).powersetCard 5).image (insert i) := by
          intro h; obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp h
          have hiT : i ∉ T := fun hm => (Finset.notMem_erase i U) ((Finset.mem_powersetCard.mp hT).1 hm)
          have hUc : U.card = 7 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
          have hc : (insert i T).card = 6 := by
            rw [Finset.card_insert_of_notMem hiT, (Finset.mem_powersetCard.mp hT).2]
          rw [hTeq, hUc] at hc; omega
        rw [h1, Finset.card_insert_of_notMem hUnot, Finset.card_image_of_injOn,
          Finset.card_powersetCard, Finset.card_erase_of_mem hiU,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        · decide
        · intro T₁ hT₁ T₂ hT₂ heq
          have hi1 : i ∉ T₁ := fun hm => (Finset.notMem_erase i U) ((Finset.mem_powersetCard.mp hT₁).1 hm)
          have hi2 : i ∉ T₂ := fun hm => (Finset.notMem_erase i U) ((Finset.mem_powersetCard.mp hT₂).1 hm)
          have h := congrArg (fun S => S.erase i) heq
          simpa [Finset.erase_insert hi1, Finset.erase_insert hi2] using h
      let remPQ := (H.filter (fun e => j ∈ e ∧ i ∉ e)).image compl
      have hsub : remPQ ⊆ Pge6i := by
        intro S hS; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
        have ⟨heH, hje, hie⟩ := Finset.mem_filter.mp he
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.mem_compl.mpr hie⟩, by rw [Finset.card_compl, Fintype.card_fin, hH2 e heH]⟩
        intro x hx; exact Finset.mem_erase.mpr ⟨fun hxj => (Finset.mem_compl.mp hx) (hxj ▸ hje), Finset.mem_univ _⟩
      have hPQeq : Pi ∩ Qi = Pge6i \ remPQ := by
        ext S
        simp only [Finset.mem_inter, Finset.mem_sdiff, Pge6i, Pi, Qi, remPQ, Finset.mem_filter,
          Finset.mem_powerset, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨⟨hSU, hiS⟩, h6, hnot, _⟩
          exact ⟨⟨⟨hSU, hiS⟩, h6⟩, fun ⟨e, ⟨heH, _⟩, heq⟩ => hnot (by rw [← heq, compl_compl]; exact heH)⟩
        · rintro ⟨⟨⟨hSU, hiS⟩, h6⟩, hnot⟩
          refine ⟨⟨hSU, hiS⟩, h6, fun hS => ?_, hiS⟩
          have hjSc : j ∈ Sᶜ := Finset.mem_compl.mpr fun hjS => (Finset.notMem_erase j Finset.univ) (hSU hjS)
          exact hnot ⟨Sᶜ, ⟨hS, hjSc, by simpa using hiS⟩, compl_compl S⟩
      rw [hPQeq, Finset.card_sdiff_of_subset hsub, hPge6i_card,
        Finset.card_image_of_injective _ compl_injective]
    -- Partition H into (i ∈ e), (j ∈ e ∧ i ∉ e), and (i ∉ e ∧ j ∉ e)!
    have hHpart : (H.filter (fun e => i ∈ e)).card +
        (H.filter (fun e => j ∈ e ∧ i ∉ e)).card +
        (H.filter (fun e => i ∉ e ∧ j ∉ e)).card = 3 := by
      have h1 := card_filter_add_card_filter_not H (fun e => i ∈ e)
      have h2 := card_filter_add_card_filter_not
        (H.filter (fun e => i ∉ e)) (fun e => j ∈ e)
      have hf1 : (H.filter (fun e => i ∉ e)).filter (fun e => j ∈ e) =
          H.filter (fun e => j ∈ e ∧ i ∉ e) := by ext e; simp only [Finset.mem_filter]; tauto
      have hf2 : (H.filter (fun e => i ∉ e)).filter (fun e => j ∉ e) =
          H.filter (fun e => i ∉ e ∧ j ∉ e) := by ext e; simp only [Finset.mem_filter]; tauto
      rw [hf1, hf2] at h2
      omega
    have hinc := Finset.card_union_add_card_inter Pi Qi
    omega

theorem k8SubcubeMod_card_codim2 {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3) {a b : Fin 8} (hab : a ≠ b) :
    (k8SubcubeMod H ((Finset.univ.erase a).erase b)).card =
      97 + if ({a, b} : Finset (Fin 8)) ∈ H then 1 else 0 := by
  let U := (Finset.univ.erase a).erase b
  have hUc : U.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hUcompl : Uᶜ = {a, b} := by
    ext x; simp only [U, Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton]; tauto
  let P := U.powerset
  let Q := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H)
  have heq : k8SubcubeMod H U = P ∪ Q := by
    ext S; simp [k8SubcubeMod, P, Q, Finset.mem_powerset]
  have hP : P.card = 64 := by rw [Finset.card_powerset, hUc]; norm_num
  have hQ : Q.card = 34 := by
    let allGe6 := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card)
    have hGe6_card : allGe6.card = 37 := card_fin8_ge6
    let rem6 := H.image compl
    have hrem_sub : rem6 ⊆ allGe6 := by
      intro S hS; obtain ⟨e, heH, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_compl, Fintype.card_fin, hH2 e heH]⟩
    have hQeq : Q = allGe6 \ rem6 := by
      ext S; simp only [Q, allGe6, rem6, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      exact ⟨fun ⟨h6, hnot⟩ => ⟨h6, fun ⟨e, heH, heq⟩ => hnot (by rw [← heq, compl_compl]; exact heH)⟩,
        fun ⟨h6, hnot⟩ => ⟨h6, fun hS => hnot ⟨Sᶜ, hS, compl_compl S⟩⟩⟩
    rw [hQeq, Finset.card_sdiff_of_subset hrem_sub, hGe6_card,
      Finset.card_image_of_injective _ compl_injective, hH3]
  have hPQ : P ∩ Q = if ({a, b} : Finset (Fin 8)) ∈ H then ∅ else {U} := by
    ext S
    by_cases hH : ({a, b} : Finset (Fin 8)) ∈ H
    · simp only [hH, ↓reduceIte, Finset.mem_inter, P, Q, Finset.mem_powerset, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hSU, h6, hnot⟩
      have hSeqU : S = U := Finset.eq_of_subset_of_card_le hSU (by omega)
      exact hnot (by rw [hSeqU, hUcompl]; exact hH)
    · simp only [hH, ↓reduceIte, Finset.mem_inter, P, Q, Finset.mem_powerset, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hSU, h6, _⟩; exact Finset.eq_of_subset_of_card_le hSU (by omega)
      · rintro rfl; exact ⟨Finset.Subset.rfl, by omega, by rwa [hUcompl]⟩
  have hinc := Finset.card_union_add_card_inter P Q
  rw [heq]
  rw [hP, hQ, hPQ] at hinc
  split_ifs at hinc ⊢ <;> simp at hinc <;> omega

theorem k8SubcubeMod_freq_codim2 {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3) {a b : Fin 8} (hab : a ≠ b) (i : Fin 8) :
    elementFreq (k8SubcubeMod H ((Finset.univ.erase a).erase b)) i =
      26 + (H.filter (fun e => i ∈ e)).card +
      (if i ≠ a ∧ i ≠ b then 31 + if ({a, b} : Finset (Fin 8)) ∈ H then 1 else 0 else 0) := by
  let U := (Finset.univ.erase a).erase b
  have hUc : U.card = 6 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  have hUcompl : Uᶜ = {a, b} := by
    ext x; simp only [U, Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_insert, Finset.mem_singleton]; tauto
  let Pi := U.powerset.filter (fun S => i ∈ S)
  let Qi := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ Sᶜ ∉ H ∧ i ∈ S)
  have heq : (k8SubcubeMod H U).filter (fun S => i ∈ S) = Pi ∪ Qi := by
    ext S; simp only [k8SubcubeMod, Pi, Qi, Finset.mem_filter, Finset.mem_union,
      Finset.mem_powerset, Finset.mem_univ, true_and]; tauto
  have hQi_card : Qi.card = 26 + (H.filter (fun e => i ∈ e)).card := by
    let allGe6i := Finset.univ.filter (fun S : Finset (Fin 8) => 6 ≤ S.card ∧ i ∈ S)
    have hGe6i_card : allGe6i.card = 29 := card_fin8_ge6_mem i
    let remi := (H.filter (fun e => i ∉ e)).image compl
    have hsub : remi ⊆ allGe6i := by
      intro S hS; obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
      have ⟨heH, hie⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_compl, Fintype.card_fin, hH2 e heH], Finset.mem_compl.mpr hie⟩
    have hQeq : Qi = allGe6i \ remi := by
      ext S; simp only [Qi, allGe6i, remi, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_image]
      exact ⟨fun ⟨h6, hnot, hiS⟩ => ⟨⟨h6, hiS⟩, fun ⟨e, ⟨heH, _⟩, heq⟩ =>
          hnot (by rw [← heq, compl_compl]; exact heH)⟩,
        fun ⟨⟨h6, hiS⟩, hnot⟩ => ⟨h6, fun hS => hnot ⟨Sᶜ, ⟨hS, by simpa using hiS⟩, compl_compl S⟩, hiS⟩⟩
    have hsum3 := card_filter_add_card_filter_not H (fun e => i ∈ e)
    rw [hQeq, Finset.card_sdiff_of_subset hsub, hGe6i_card,
      Finset.card_image_of_injective _ compl_injective]
    omega
  unfold elementFreq
  rw [heq]
  by_cases hiU : i ≠ a ∧ i ≠ b
  · rw [ite_eq_left_iff.mpr (fun h => absurd hiU h)]
    have hiU' : i ∈ U := Finset.mem_erase.mpr ⟨hiU.2, Finset.mem_erase.mpr ⟨hiU.1, Finset.mem_univ i⟩⟩
    have hPi_card : Pi.card = 32 := by rw [card_powerset_filter_mem U hiU', hUc]; norm_num
    have hPQi : Pi ∩ Qi = if ({a, b} : Finset (Fin 8)) ∈ H then ∅ else {U} := by
      ext S
      by_cases hH : ({a, b} : Finset (Fin 8)) ∈ H
      · simp only [hH, ↓reduceIte, Finset.mem_inter, Pi, Qi, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨⟨hSU, _⟩, h6, hnot, _⟩
        have hSeqU : S = U := Finset.eq_of_subset_of_card_le hSU (by omega)
        exact hnot (by rw [hSeqU, hUcompl]; exact hH)
      · simp only [hH, ↓reduceIte, Finset.mem_inter, Pi, Qi, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hSU, _⟩, h6, _, _⟩; exact Finset.eq_of_subset_of_card_le hSU (by omega)
        · rintro rfl; exact ⟨⟨Finset.Subset.rfl, hiU'⟩, by omega, by rwa [hUcompl], hiU'⟩
    have hinc := Finset.card_union_add_card_inter Pi Qi
    rw [hPi_card, hQi_card, hPQi] at hinc
    split_ifs at hinc ⊢ <;> simp at hinc <;> omega
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hiU), add_zero]
    have hi_notU : i ∉ U := by
      simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]; tauto
    have hPi0 : Pi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
      exact hi_notU (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
    rw [hPi0, Finset.empty_union, hQi_card]

/-- The 5 non-isomorphic 3-edge missing graphs on `Fin 8` (`m1-report.md` §2(c)). -/
def k8Graph3K2 : Finset (Finset (Fin 8)) := {{0, 1}, {2, 3}, {4, 5}}
def k8GraphP3K2 : Finset (Finset (Fin 8)) := {{0, 1}, {1, 2}, {3, 4}}
def k8GraphK13 : Finset (Finset (Fin 8)) := {{0, 1}, {0, 2}, {0, 3}}
def k8GraphP4 : Finset (Finset (Fin 8)) := {{0, 1}, {1, 2}, {2, 3}}
def k8GraphK3 : Finset (Finset (Fin 8)) := {{0, 1}, {1, 2}, {0, 2}}

/-- Helper certifying a weighted sum of `k8SubcubeMod H U` over coatoms (`j : Fin 8`) and optional
codimension-2 subcubes (`(a, b)`) gives exact Farkas bound `≤ num / den < 1/2` AND `¬ IsFC`! -/
private theorem k8_cert_from_coatom_and_codim2 (H : Finset (Finset (Fin 8)))
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3)
    (lamCoat : Fin 8 → ℕ)
    (codim2 : List ((Fin 8 × Fin 8) × ℕ))
    (hcod_ne : ∀ p ∈ codim2, p.1.1 ≠ p.1.2)
    (totSize maxDeg : ℕ)
    (htot : (∑ j : Fin 8, lamCoat j * (154 + (H.filter (fun e => j ∈ e)).card)) +
      (codim2.map (fun p => p.2 * (97 + if ({p.1.1, p.1.2} : Finset (Fin 8)) ∈ H then 1 else 0))).sum =
      totSize)
    (hdeg : ∀ i : Fin 8,
      (∑ j : Fin 8, lamCoat j *
        (if i = j then 26 + (H.filter (fun e => j ∈ e)).card
         else 86 - (H.filter (fun e => i ∉ e ∧ j ∉ e)).card)) +
      (codim2.map (fun p => p.2 * (26 + (H.filter (fun e => i ∈ e)).card +
        if i ≠ p.1.1 ∧ i ≠ p.1.2 then 31 + if ({p.1.1, p.1.2} : Finset (Fin 8)) ∈ H then 1 else 0
        else 0))).sum ≤ maxDeg)
    (hstrict : 2 * maxDeg < totSize) :
    UCMUpperBound (k8Closure25 H) ((maxDeg : ℚ) / (totSize : ℚ)) ∧
    ¬ IsFC (k8SixSets H) := by
  let n2 := codim2.length
  let idxType := Fin 8 ⊕ Fin n2
  let M : idxType → Finset (Finset (Fin 8)) := fun r =>
    match r with
    | Sum.inl j => k8SubcubeMod H (Finset.univ.erase j)
    | Sum.inr t =>
      let p := codim2.get t
      k8SubcubeMod H ((Finset.univ.erase p.1.1).erase p.1.2)
  let lam : idxType → ℕ := fun r =>
    match r with
    | Sum.inl j => lamCoat j
    | Sum.inr t => (codim2.get t).2
  have hM_ucm : ∀ r ∈ (Finset.univ : Finset idxType), lam r ≠ 0 → IsUCM (k8Closure25 H) (M r) := by
    intro r _ _
    cases r with
    | inl j => exact k8SubcubeMod_isUCM hH2 _
    | inr t => exact k8SubcubeMod_isUCM hH2 _
  have hlist_sum : ∀ (l : List ((Fin 8 × Fin 8) × ℕ)) (f : ((Fin 8 × Fin 8) × ℕ) → ℕ),
      ∑ t : Fin l.length, f (l.get t) = (l.map f).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons hd tl ih =>
      rw [List.map_cons, List.sum_cons, ← ih]
      change ∑ t : Fin (tl.length + 1), f ((hd :: tl).get t) = f hd + ∑ t : Fin tl.length, f (tl.get t)
      rw [Fin.sum_univ_succ]; rfl
  have htot_eq : ∑ r : idxType, lam r * (M r).card = totSize := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ j : Fin 8, lam (Sum.inl j) * (M (Sum.inl j)).card =
        ∑ j : Fin 8, lamCoat j * (154 + (H.filter (fun e => j ∈ e)).card) :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [lam, M]; rw [k8SubcubeMod_card_coatom hH2 hH3 j]
    have h2 : ∑ t : Fin n2, lam (Sum.inr t) * (M (Sum.inr t)).card =
        (codim2.map (fun p => p.2 * (97 + if ({p.1.1, p.1.2} : Finset (Fin 8)) ∈ H then 1 else 0))).sum := by
      rw [← hlist_sum codim2]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hne := hcod_ne (codim2.get t) (List.get_mem codim2 t)
      dsimp only [lam, M]; rw [k8SubcubeMod_card_codim2 hH2 hH3 hne]
    rw [h1, h2, htot]
  have hdeg_le : ∀ i : Fin 8, ∑ r : idxType, lam r * elementFreq (M r) i ≤ maxDeg := by
    intro i
    rw [Fintype.sum_sum_type]
    have h1 : ∑ j : Fin 8, lam (Sum.inl j) * elementFreq (M (Sum.inl j)) i =
        ∑ j : Fin 8, lamCoat j *
          (if i = j then 26 + (H.filter (fun e => j ∈ e)).card
           else 86 - (H.filter (fun e => i ∉ e ∧ j ∉ e)).card) :=
      Finset.sum_congr rfl fun j _ => by
        dsimp only [lam, M]; rw [k8SubcubeMod_freq_coatom hH2 hH3 j i]
    have h2 : ∑ t : Fin n2, lam (Sum.inr t) * elementFreq (M (Sum.inr t)) i =
        (codim2.map (fun p => p.2 * (26 + (H.filter (fun e => i ∈ e)).card +
          if i ≠ p.1.1 ∧ i ≠ p.1.2 then 31 + if ({p.1.1, p.1.2} : Finset (Fin 8)) ∈ H then 1 else 0
          else 0))).sum := by
      rw [← hlist_sum codim2]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hne := hcod_ne (codim2.get t) (List.get_mem codim2 t)
      dsimp only [lam, M]; rw [k8SubcubeMod_freq_codim2 hH2 hH3 hne i]
    rw [h1, h2]
    exact hdeg i
  have hpos_r : ∃ r ∈ (Finset.univ : Finset idxType), 0 < lam r := by
    by_contra hall
    push Not at hall
    have h0 : ∑ r : idxType, lam r * (M r).card = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [Nat.eq_zero_of_le_zero (hall r (Finset.mem_univ _))]; simp
    omega
  constructor
  · refine ucmUpperBound_of_farkas Finset.univ M lam hM_ucm hpos_r fun i => ?_
    have h1 : (∑ r : idxType, (lam r : ℚ) * (elementFreq (M r) i : ℚ)) ≤ (maxDeg : ℚ) := by
      have : ((∑ r : idxType, lam r * elementFreq (M r) i : ℕ) : ℚ) ≤ (maxDeg : ℚ) := by
        exact_mod_cast hdeg_le i
      simpa [Nat.cast_sum, Nat.cast_mul] using this
    have h2 : (∑ r : idxType, (lam r : ℚ) * ((M r).card : ℚ)) = (totSize : ℚ) := by
      have : ((∑ r : idxType, lam r * (M r).card : ℕ) : ℚ) = (totSize : ℚ) := by
        exact_mod_cast htot_eq
      simpa [Nat.cast_sum, Nat.cast_mul] using this
    rw [h2, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    exact h1
  · have hnot_cl : ¬ IsFC (k8Closure25 H) :=
      not_isFC_of_farkas_ucm Finset.univ (k8Closure25_isUnionClosed hH2) M lam hM_ucm fun i => by
        rw [htot_eq]; have := hdeg_le i; omega
    have hsub6 : k8SixSets H ⊆ k8Closure25 H := fun S hS => by
      have ⟨hp, hnot⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, le_of_eq (Finset.mem_powersetCard.mp hp).2.symm, hnot⟩)
    rw [isFC_iff_of_generated hsub6 (k8Closure25_generated hH2 hH3)]
    exact hnot_cl

/-- Fast kernel proof of `(∀ e ∈ H, e.card = 2) ∧ H.card = 3` for a 3-edge `Fin 8` graph literal
`{{a, b}, {c, d}, {e, f}}`, avoiding `DecidableEq (Finset (Fin 8))` recursion inside `decide`. -/
private theorem k8Graph_props {a b c d e f : Fin 8}
    (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f)
    (h12 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (h13 : ¬ ((a = e ∧ b = f) ∨ (a = f ∧ b = e)))
    (h23 : ¬ ((c = e ∧ d = f) ∨ (c = f ∧ d = e))) :
    (∀ x ∈ ({{a, b}, {c, d}, {e, f}} : Finset (Finset (Fin 8))), x.card = 2) ∧
    ({{a, b}, {c, d}, {e, f}} : Finset (Finset (Fin 8))).card = 3 := by
  have hp_ne : ∀ {u v w z : Fin 8}, u ≠ v → w ≠ z →
      ¬ ((u = w ∧ v = z) ∨ (u = z ∧ v = w)) →
      ({u, v} : Finset (Fin 8)) ≠ {w, z} := by
    intro u v w z huv hwz hnot heq
    have hu : u ∈ ({w, z} : Finset (Fin 8)) := heq ▸ by simp
    have hv : v ∈ ({w, z} : Finset (Fin 8)) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · exact hnot (Or.inl ⟨rfl, rfl⟩)
    · exact hnot (Or.inr ⟨rfl, rfl⟩)
    · exact huv rfl
  have hp12 : ({a, b} : Finset (Fin 8)) ≠ {c, d} := hp_ne h1 h2 h12
  have hp13 : ({a, b} : Finset (Fin 8)) ≠ {e, f} := hp_ne h1 h3 h13
  have hp23 : ({c, d} : Finset (Fin 8)) ≠ {e, f} := hp_ne h2 h3 h23
  refine ⟨fun x hx => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.card_pair h1
    · exact Finset.card_pair h2
    · exact Finset.card_pair h3
  · rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]), Finset.card_pair hp23]

/-- **Theorem 2(c)(1) — Compact Pure-Integer Farkas Dual Certificates for All 5 Non-Isomorphic
25-Edge Graphs on `Fin 8` (plus 8-Coatom-Only Sufficiency):**
Exact bounds `2369/4741`, `2959/5922`, `987/1975`, `893/1787`, `2707/5420` (all `< 1/2`),
certifying `¬ IsFC` for all 5 graphs without Gurobi (`m1-report.md` §2(c)). -/
theorem k8_five_orbits_farkas_certs :
    (UCMUpperBound (k8Closure25 k8Graph3K2) (2369 / 4741) ∧ ¬ IsFC (k8SixSets k8Graph3K2)) ∧
    (UCMUpperBound (k8Closure25 k8GraphP3K2) (2959 / 5922) ∧ ¬ IsFC (k8SixSets k8GraphP3K2)) ∧
    (UCMUpperBound (k8Closure25 k8GraphK13) (987 / 1975) ∧ ¬ IsFC (k8SixSets k8GraphK13)) ∧
    (UCMUpperBound (k8Closure25 k8GraphP4) (893 / 1787) ∧ ¬ IsFC (k8SixSets k8GraphP4)) ∧
    (UCMUpperBound (k8Closure25 k8GraphK3) (2707 / 5420) ∧ ¬ IsFC (k8SixSets k8GraphK3)) := by
  have hp3K2 := k8Graph_props (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpP3K2 := k8Graph_props (a := 0) (b := 1) (c := 1) (d := 2) (e := 3) (f := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpK13 := k8Graph_props (a := 0) (b := 1) (c := 0) (d := 2) (e := 0) (f := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpP4 := k8Graph_props (a := 0) (b := 1) (c := 1) (d := 2) (e := 2) (f := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpK3 := k8Graph_props (a := 0) (b := 1) (c := 1) (d := 2) (e := 0) (f := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 3K2: 8 coatoms [4,4,4,4,4,4,3,3] + codim2 (6,7) mult 1 -> 2369/4741
    simpa using k8_cert_from_coatom_and_codim2 k8Graph3K2 hp3K2.1 hp3K2.2
      (fun j => if j.1 < 6 then 4 else 3) [((6, 7), 1)] (by decide)
      4741 2369 (by decide) (by decide) (by decide)
  · -- P3+K2: 8 coatoms [5,5,5,5,5,4,4,4] + codim2 (1,7),(5,6) mult 1 each -> 2959/5922
    simpa using k8_cert_from_coatom_and_codim2 k8GraphP3K2 hpP3K2.1 hpP3K2.2
      (fun j => if j.1 < 5 then 5 else 4) [((1, 7), 1), ((5, 6), 1)] (by decide)
      5922 2959 (by decide) (by decide) (by decide)
  · -- K1,3: 8 coatoms [6,5,5,5,4,4,4,4] + codim2 (4,5),(6,7) mult 1 each -> 2961/5925 = 987/1975
    have h := k8_cert_from_coatom_and_codim2 k8GraphK13 hpK13.1 hpK13.2
      (fun j => if j.1 = 0 then 6 else if j.1 < 4 then 5 else 4)
      [((4, 5), 1), ((6, 7), 1)] (by decide)
      5925 2961 (by decide) (by decide) (by decide)
    exact ⟨by convert h.1 using 1; norm_num, h.2⟩
  · -- P4: 8 coatoms [4,5,5,4,4,4,4,4] + codim2 (0,3) mult 1 -> 2679/5361 = 893/1787
    have h := k8_cert_from_coatom_and_codim2 k8GraphP4 hpP4.1 hpP4.2
      (fun j => if j.1 = 1 ∨ j.1 = 2 then 5 else 4) [((0, 3), 1)] (by decide)
      5361 2679 (by decide) (by decide) (by decide)
    exact ⟨by convert h.1 using 1; norm_num, h.2⟩
  · -- K3: 8 coatom subcubes [5,5,5,4,4,4,4,4] -> 2707/5420
    simpa using k8_cert_from_coatom_and_codim2 k8GraphK3 hpK3.1 hpK3.2
      (fun j => if j.1 < 3 then 5 else 4) [] (by decide)
      5420 2707 (by decide) (by decide) (by decide)

/-- **Theorem 2(c)(1) — 8-Coatom-Only Sufficiency on All 5 Orbits at $k = 8$:**
Even without codimension-2 subcubes, pure integer combinations of the 8 coatom subcubes alone
refute `FC` for all 5 non-isomorphic 25-edge graphs on `Fin 8`. -/
theorem k8_eight_coatom_only_suffices :
    ¬ IsFC (k8SixSets k8Graph3K2) ∧
    ¬ IsFC (k8SixSets k8GraphP3K2) ∧
    ¬ IsFC (k8SixSets k8GraphK13) ∧
    ¬ IsFC (k8SixSets k8GraphP4) ∧
    ¬ IsFC (k8SixSets k8GraphK3) := by
  have hp3K2 := k8Graph_props (a := 0) (b := 1) (c := 2) (d := 3) (e := 4) (f := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpP3K2 := k8Graph_props (a := 0) (b := 1) (c := 1) (d := 2) (e := 3) (f := 4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpK13 := k8Graph_props (a := 0) (b := 1) (c := 0) (d := 2) (e := 0) (f := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpP4 := k8Graph_props (a := 0) (b := 1) (c := 1) (d := 2) (e := 2) (f := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hpK3 := k8Graph_props (a := 0) (b := 1) (c := 1) (d := 2) (e := 0) (f := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (k8_cert_from_coatom_and_codim2 k8Graph3K2 hp3K2.1 hp3K2.2
      (fun j => if j.1 < 6 then 8 else 7) [] (by decide)
      9596 4795 (by decide) (by decide) (by decide)).2
  · exact (k8_cert_from_coatom_and_codim2 k8GraphP3K2 hpP3K2.1 hpP3K2.2
      (fun j => if j.1 = 1 then 9 else if j.1 < 5 then 8 else 7) [] (by decide)
      9598 4797 (by decide) (by decide) (by decide)).2
  · exact (k8_cert_from_coatom_and_codim2 k8GraphK13 hpK13.1 hpK13.2
      (fun j => if j.1 = 0 then 8 else if j.1 < 4 then 7 else 6) [] (by decide)
      8207 4102 (by decide) (by decide) (by decide)).2
  · exact (k8_cert_from_coatom_and_codim2 k8GraphP4 hpP4.1 hpP4.2
      (fun j => if j.1 = 1 ∨ j.1 = 2 then 9 else if j.1 < 4 then 8 else 7) [] (by decide)
      9600 4799 (by decide) (by decide) (by decide)).2
  · exact (k8_cert_from_coatom_and_codim2 k8GraphK3 hpK3.1 hpK3.2
      (fun j => if j.1 < 3 then 5 else 4) [] (by decide)
      5420 2707 (by decide) (by decide) (by decide)).2

/-- Extend any injection `f : Fin m ↪ Fin 8` to a permutation `σ : Equiv.Perm (Fin 8)` with
`σ (Fin.castLE hm i) = f i`. -/
private theorem exists_perm_extending {m : ℕ} (hm : m ≤ 8) (f : Fin m ↪ Fin 8) :
    ∃ σ : Equiv.Perm (Fin 8), ∀ i : Fin m, σ ⟨i.1, by omega⟩ = f i := by
  let S : Finset (Fin 8) := Finset.univ.filter (fun x : Fin 8 => x.1 < m)
  let T : Finset (Fin 8) := Finset.univ.image f
  have hScard : S.card = m := by
    have hbij : S.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun x hx => ⟨x.1, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ h; exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
      · intro i _; exact ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hTcard : T.card = m := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hcomp_card : Fintype.card {x : Fin 8 // x ∉ S} = Fintype.card {y : Fin 8 // y ∉ T} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
      hScard, hTcard]
  let eComp : {x : Fin 8 // x ∉ S} ≃ {y : Fin 8 // y ∉ T} := Fintype.equivOfCardEq hcomp_card
  let toF : Fin 8 → Fin 8 := fun x =>
    if h : x ∈ S then f ⟨x.1, (Finset.mem_filter.mp h).2⟩ else (eComp ⟨x, h⟩).1
  have hinj : Function.Injective toF := by
    intro x y hxy
    dsimp only [toF] at hxy
    split_ifs at hxy with hx hy hy
    · have hfin := f.injective hxy
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) hfin)
    · exfalso; exact (eComp ⟨y, hy⟩).2 (hxy ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
    · exfalso; exact (eComp ⟨x, hx⟩).2 (hxy.symm ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
    · have := eComp.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
  refine ⟨Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp hinj), fun i => ?_⟩
  simp only [Equiv.ofBijective_apply, toF]
  have hiS : (⟨i.1, by omega⟩ : Fin 8) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
  simp [hiS]

private theorem list_nodup_of_toFinset_card {α : Type*} [DecidableEq α] (l : List α)
    (h : l.toFinset.card = l.length) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x ∈ xs
    · have heq : (x :: xs).toFinset = xs.toFinset := by
        ext y; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h1 => h1.elim (fun h2 => h2 ▸ hx) id, Or.inr⟩
      have hle := List.toFinset_card_le xs
      rw [heq, List.length_cons] at h
      omega
    · rw [List.nodup_cons]
      refine ⟨hx, ih ?_⟩
      rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hx), List.length_cons] at h
      omega

private theorem k8_perm_K3 {H : Finset (Finset (Fin 8))} (a b c : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (heq : ({{a, b}, {b, c}, {a, c}} : Finset (Finset (Fin 8))) = H) :
    ∃ σ : Equiv.Perm (Fin 8), permFamily σ k8GraphK3 = H := by
  have hnd : [a, b, c].Nodup := by simp [hab, hac, hbc]
  let f : Fin 3 ↪ Fin 8 := ⟨fun i => [a, b, c].get ⟨i.1, by simp⟩,
    fun i j h => Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h))⟩
  obtain ⟨σ, hσ⟩ := exists_perm_extending (by omega) f
  refine ⟨σ, ?_⟩; rw [← heq]
  have h0 : σ 0 = a := hσ 0; have h1 : σ 1 = b := hσ 1; have h2 : σ 2 = c := hσ 2
  ext S; simp [permFamily, permSet, k8GraphK3, h0, h1, h2]

private theorem k8_perm_K13 {H : Finset (Finset (Fin 8))} (a b c d : Fin 8)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (heq : ({{a, b}, {a, c}, {a, d}} : Finset (Finset (Fin 8))) = H) :
    ∃ σ : Equiv.Perm (Fin 8), permFamily σ k8GraphK13 = H := by
  have hnd : [a, b, c, d].Nodup := by simp [h1, h2, h3, h4, h5, h6]
  let f : Fin 4 ↪ Fin 8 := ⟨fun i => [a, b, c, d].get ⟨i.1, by simp⟩,
    fun i j h => Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h))⟩
  obtain ⟨σ, hσ⟩ := exists_perm_extending (by omega) f
  refine ⟨σ, ?_⟩; rw [← heq]
  have h0 : σ 0 = a := hσ 0; have h1' : σ 1 = b := hσ 1
  have h2' : σ 2 = c := hσ 2; have h3' : σ 3 = d := hσ 3
  ext S; simp [permFamily, permSet, k8GraphK13, h0, h1', h2', h3']

private theorem k8_perm_P4 {H : Finset (Finset (Fin 8))} (a b c d : Fin 8)
    (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d)
    (heq : ({{a, b}, {b, c}, {c, d}} : Finset (Finset (Fin 8))) = H) :
    ∃ σ : Equiv.Perm (Fin 8), permFamily σ k8GraphP4 = H := by
  have hnd : [a, b, c, d].Nodup := by simp [h1, h2, h3, h4, h5, h6]
  let f : Fin 4 ↪ Fin 8 := ⟨fun i => [a, b, c, d].get ⟨i.1, by simp⟩,
    fun i j h => Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h))⟩
  obtain ⟨σ, hσ⟩ := exists_perm_extending (by omega) f
  refine ⟨σ, ?_⟩; rw [← heq]
  have h0 : σ 0 = a := hσ 0; have h1' : σ 1 = b := hσ 1
  have h2' : σ 2 = c := hσ 2; have h3' : σ 3 = d := hσ 3
  ext S; simp [permFamily, permSet, k8GraphP4, h0, h1', h2', h3']

private theorem k8_perm_P3K2 {H : Finset (Finset (Fin 8))} (a b c d e : Fin 8)
    (hc5 : ({a, b, c, d, e} : Finset (Fin 8)).card = 5)
    (heq : ({{a, b}, {b, c}, {d, e}} : Finset (Finset (Fin 8))) = H) :
    ∃ σ : Equiv.Perm (Fin 8), permFamily σ k8GraphP3K2 = H := by
  have hnd : [a, b, c, d, e].Nodup :=
    list_nodup_of_toFinset_card [a, b, c, d, e] (by simpa [List.toFinset_cons] using hc5)
  let f : Fin 5 ↪ Fin 8 := ⟨fun i => [a, b, c, d, e].get ⟨i.1, by simp⟩,
    fun i j h => Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h))⟩
  obtain ⟨σ, hσ⟩ := exists_perm_extending (by omega) f
  refine ⟨σ, ?_⟩; rw [← heq]
  have h0 : σ 0 = a := hσ 0; have h1' : σ 1 = b := hσ 1; have h2' : σ 2 = c := hσ 2
  have h3' : σ 3 = d := hσ 3; have h4' : σ 4 = e := hσ 4
  ext S; simp [permFamily, permSet, k8GraphP3K2, h0, h1', h2', h3', h4']

private theorem k8_perm_3K2 {H : Finset (Finset (Fin 8))} (a b c d e g : Fin 8)
    (hc6 : ({a, b, c, d, e, g} : Finset (Fin 8)).card = 6)
    (heq : ({{a, b}, {c, d}, {e, g}} : Finset (Finset (Fin 8))) = H) :
    ∃ σ : Equiv.Perm (Fin 8), permFamily σ k8Graph3K2 = H := by
  have hnd : [a, b, c, d, e, g].Nodup :=
    list_nodup_of_toFinset_card [a, b, c, d, e, g] (by simpa [List.toFinset_cons] using hc6)
  let f : Fin 6 ↪ Fin 8 := ⟨fun i => [a, b, c, d, e, g].get ⟨i.1, by simp⟩,
    fun i j h => Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_get.mp hnd) h))⟩
  obtain ⟨σ, hσ⟩ := exists_perm_extending (by omega) f
  refine ⟨σ, ?_⟩; rw [← heq]
  have h0 : σ 0 = a := hσ 0; have h1' : σ 1 = b := hσ 1; have h2' : σ 2 = c := hσ 2
  have h3' : σ 3 = d := hσ 3; have h4' : σ 4 = e := hσ 4; have h5' : σ 5 = g := hσ 5
  ext S; simp [permFamily, permSet, k8Graph3K2, h0, h1', h2', h3', h4', h5']

private theorem k8_classify_disjoint_e12 {u1 v1 u2 v2 u3 v3 : Fin 8}
    (hne1 : u1 ≠ v1) (hne2 : u2 ≠ v2) (hne3 : u3 ≠ v3)
    (h13 : ({u1, v1} : Finset (Fin 8)) ≠ {u3, v3})
    (h23 : ({u2, v2} : Finset (Fin 8)) ≠ {u3, v3})
    (h12d : Disjoint ({u1, v1} : Finset (Fin 8)) {u2, v2}) :
    let H : Finset (Finset (Fin 8)) := {{u1, v1}, {u2, v2}, {u3, v3}}
    ∃ σ : Equiv.Perm (Fin 8),
      permFamily σ k8Graph3K2 = H ∨
      permFamily σ k8GraphP3K2 = H ∨
      permFamily σ k8GraphK13 = H ∨
      permFamily σ k8GraphP4 = H ∨
      permFamily σ k8GraphK3 = H := by
  intro H
  by_cases h13d : Disjoint ({u1, v1} : Finset (Fin 8)) {u3, v3}
  · by_cases h23d : Disjoint ({u2, v2} : Finset (Fin 8)) {u3, v3}
    · have hc6 : ({u1, v1, u2, v2, u3, v3} : Finset (Fin 8)).card = 6 := by
        have hu : ({u1, v1} : Finset (Fin 8)) ∪ {u2, v2} ∪ {u3, v3} = {u1, v1, u2, v2, u3, v3} := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        rw [← hu, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13d, h23d⟩),
          Finset.card_union_of_disjoint h12d, Finset.card_pair hne1, Finset.card_pair hne2,
          Finset.card_pair hne3]
      obtain ⟨σ, hσ⟩ := k8_perm_3K2 u1 v1 u2 v2 u3 v3 hc6 rfl
      exact ⟨σ, Or.inl hσ⟩
    · rw [Finset.not_disjoint_iff] at h23d
      obtain ⟨b, hb2, hb3⟩ := h23d
      have h2a : ∃ a, a ≠ b ∧ ({u2, v2} : Finset (Fin 8)) = {a, b} := by
        rcases Finset.mem_insert.mp hb2 with rfl | hb2'
        · exact ⟨v2, hne2.symm, Finset.pair_comm _ _⟩
        · rw [Finset.mem_singleton.mp hb2']; exact ⟨u2, hne2, rfl⟩
      have h3c : ∃ c, c ≠ b ∧ ({u3, v3} : Finset (Fin 8)) = {b, c} := by
        rcases Finset.mem_insert.mp hb3 with rfl | hb3'
        · exact ⟨v3, hne3.symm, rfl⟩
        · rw [Finset.mem_singleton.mp hb3']; exact ⟨u3, hne3, Finset.pair_comm _ _⟩
      obtain ⟨a, hab, he2eq⟩ := h2a
      obtain ⟨c, hcb, he3eq⟩ := h3c
      have hac : a ≠ c := fun h => h23 (by rw [he2eq, he3eq, h, Finset.pair_comm])
      have hdisj1 : Disjoint ({a, b, c} : Finset (Fin 8)) {u1, v1} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact Finset.disjoint_right.mp h12d (he2eq ▸ by simp) hx2
        · exact Finset.disjoint_right.mp h12d (he2eq ▸ by simp) hx2
        · exact Finset.disjoint_right.mp h13d (he3eq ▸ by simp) hx2
      have hc5 : ({a, b, c, u1, v1} : Finset (Fin 8)).card = 5 := by
        have hu : ({a, b, c} : Finset (Fin 8)) ∪ {u1, v1} = {a, b, c, u1, v1} := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hc3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hcb.symm]
        rw [← hu, Finset.card_union_of_disjoint hdisj1, hc3, Finset.card_pair hne1]
      have hset : ({{a, b}, {b, c}, {u1, v1}} : Finset (Finset (Fin 8))) = H := by
        dsimp only [H]; rw [he2eq, he3eq]; ext S; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨σ, hσ⟩ := k8_perm_P3K2 a b c u1 v1 hc5 hset
      exact ⟨σ, Or.inr (Or.inl hσ)⟩
  · rw [Finset.not_disjoint_iff] at h13d
    obtain ⟨b, hb1, hb3⟩ := h13d
    have h1a : ∃ a, a ≠ b ∧ ({u1, v1} : Finset (Fin 8)) = {a, b} := by
      rcases Finset.mem_insert.mp hb1 with rfl | hb1'
      · exact ⟨v1, hne1.symm, Finset.pair_comm _ _⟩
      · rw [Finset.mem_singleton.mp hb1']; exact ⟨u1, hne1, rfl⟩
    have h3c : ∃ c, c ≠ b ∧ ({u3, v3} : Finset (Fin 8)) = {b, c} := by
      rcases Finset.mem_insert.mp hb3 with rfl | hb3'
      · exact ⟨v3, hne3.symm, rfl⟩
      · rw [Finset.mem_singleton.mp hb3']; exact ⟨u3, hne3, Finset.pair_comm _ _⟩
    obtain ⟨a, hab, he1eq⟩ := h1a
    obtain ⟨c, hcb, he3eq⟩ := h3c
    have hac : a ≠ c := fun h => h13 (by rw [he1eq, he3eq, h, Finset.pair_comm])
    by_cases h23d : Disjoint ({u2, v2} : Finset (Fin 8)) {b, c}
    · have hdisj2 : Disjoint ({a, b, c} : Finset (Fin 8)) {u2, v2} := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with rfl | rfl | rfl
        · exact Finset.disjoint_left.mp h12d (he1eq ▸ by simp) hx2
        · exact Finset.disjoint_left.mp h12d (he1eq ▸ by simp) hx2
        · exact Finset.disjoint_right.mp h23d (by simp) hx2
      have hc5 : ({a, b, c, u2, v2} : Finset (Fin 8)).card = 5 := by
        have hu : ({a, b, c} : Finset (Fin 8)) ∪ {u2, v2} = {a, b, c, u2, v2} := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        have hc3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hcb.symm]
        rw [← hu, Finset.card_union_of_disjoint hdisj2, hc3, Finset.card_pair hne2]
      have hset : ({{a, b}, {b, c}, {u2, v2}} : Finset (Finset (Fin 8))) = H := by
        dsimp only [H]; rw [he1eq, he3eq]; ext S; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨σ, hσ⟩ := k8_perm_P3K2 a b c u2 v2 hc5 hset
      exact ⟨σ, Or.inr (Or.inl hσ)⟩
    · rw [Finset.not_disjoint_iff] at h23d
      obtain ⟨x, hx2, hxbc⟩ := h23d
      have hxb : x ≠ b := fun h => Finset.disjoint_left.mp h12d (he1eq ▸ by simp) (h ▸ hx2)
      have hxc : x = c := by
        rcases Finset.mem_insert.mp hxbc with h | h
        · exact absurd h hxb
        · exact Finset.mem_singleton.mp h
      have hc2 : c ∈ ({u2, v2} : Finset (Fin 8)) := hxc ▸ hx2
      have h2d : ∃ d, d ≠ c ∧ ({u2, v2} : Finset (Fin 8)) = {c, d} := by
        rcases Finset.mem_insert.mp hc2 with rfl | hc2'
        · exact ⟨v2, hne2.symm, rfl⟩
        · rw [Finset.mem_singleton.mp hc2']; exact ⟨u2, hne2, Finset.pair_comm _ _⟩
      obtain ⟨d, hdc, he2eq⟩ := h2d
      have hda : d ≠ a := fun h =>
        Finset.disjoint_left.mp h12d (he1eq.symm ▸ (by simp : a ∈ ({a, b} : Finset (Fin 8))))
          (he2eq.symm ▸ (h ▸ (by simp : d ∈ ({c, d} : Finset (Fin 8)))))
      have hdb : d ≠ b := fun h =>
        Finset.disjoint_left.mp h12d (he1eq.symm ▸ (by simp : b ∈ ({a, b} : Finset (Fin 8))))
          (he2eq.symm ▸ (h ▸ (by simp : d ∈ ({c, d} : Finset (Fin 8)))))
      have hset : ({{a, b}, {b, c}, {c, d}} : Finset (Finset (Fin 8))) = H := by
        dsimp only [H]; rw [he1eq, he2eq, he3eq]; ext S; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨σ, hσ⟩ := k8_perm_P4 a b c d hab hac hda.symm hcb.symm hdb.symm hdc.symm hset
      exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inl hσ)))⟩

private theorem k8_classify_meeting_e12 {u1 v1 u2 v2 u3 v3 : Fin 8}
    (hne1 : u1 ≠ v1) (hne2 : u2 ≠ v2) (hne3 : u3 ≠ v3)
    (h12 : ({u1, v1} : Finset (Fin 8)) ≠ {u2, v2})
    (h13 : ({u1, v1} : Finset (Fin 8)) ≠ {u3, v3})
    (h23 : ({u2, v2} : Finset (Fin 8)) ≠ {u3, v3})
    (h12d : ¬ Disjoint ({u1, v1} : Finset (Fin 8)) {u2, v2}) :
    let H : Finset (Finset (Fin 8)) := {{u1, v1}, {u2, v2}, {u3, v3}}
    ∃ σ : Equiv.Perm (Fin 8),
      permFamily σ k8Graph3K2 = H ∨
      permFamily σ k8GraphP3K2 = H ∨
      permFamily σ k8GraphK13 = H ∨
      permFamily σ k8GraphP4 = H ∨
      permFamily σ k8GraphK3 = H := by
  intro H
  rw [Finset.not_disjoint_iff] at h12d
  obtain ⟨b, hb1, hb2⟩ := h12d
  have h1a : ∃ a, a ≠ b ∧ ({u1, v1} : Finset (Fin 8)) = {a, b} := by
    rcases Finset.mem_insert.mp hb1 with rfl | hb1'
    · exact ⟨v1, hne1.symm, Finset.pair_comm _ _⟩
    · rw [Finset.mem_singleton.mp hb1']; exact ⟨u1, hne1, rfl⟩
  have h2c : ∃ c, c ≠ b ∧ ({u2, v2} : Finset (Fin 8)) = {b, c} := by
    rcases Finset.mem_insert.mp hb2 with rfl | hb2'
    · exact ⟨v2, hne2.symm, rfl⟩
    · rw [Finset.mem_singleton.mp hb2']; exact ⟨u2, hne2, Finset.pair_comm _ _⟩
  obtain ⟨a, hab, he1eq⟩ := h1a
  obtain ⟨c, hcb, he2eq⟩ := h2c
  have hac : a ≠ c := fun h => h12 (by rw [he1eq, he2eq, h, Finset.pair_comm])
  by_cases h3disj : Disjoint ({a, b, c} : Finset (Fin 8)) {u3, v3}
  · have hc5 : ({a, b, c, u3, v3} : Finset (Fin 8)).card = 5 := by
      have hu : ({a, b, c} : Finset (Fin 8)) ∪ {u3, v3} = {a, b, c, u3, v3} := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
      have hc3 : ({a, b, c} : Finset (Fin 8)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hcb.symm]
      rw [← hu, Finset.card_union_of_disjoint h3disj, hc3, Finset.card_pair hne3]
    have hset : ({{a, b}, {b, c}, {u3, v3}} : Finset (Finset (Fin 8))) = H := by
      dsimp only [H]; rw [he1eq, he2eq]
    obtain ⟨σ, hσ⟩ := k8_perm_P3K2 a b c u3 v3 hc5 hset
    exact ⟨σ, Or.inr (Or.inl hσ)⟩
  · by_cases hb3 : b ∈ ({u3, v3} : Finset (Fin 8))
    · have h3d : ∃ d, d ≠ b ∧ ({u3, v3} : Finset (Fin 8)) = {b, d} := by
        rcases Finset.mem_insert.mp hb3 with rfl | hb3'
        · exact ⟨v3, hne3.symm, rfl⟩
        · rw [Finset.mem_singleton.mp hb3']; exact ⟨u3, hne3, Finset.pair_comm _ _⟩
      obtain ⟨d, hdb, he3eq⟩ := h3d
      have hda : d ≠ a := fun h => h13 (by rw [he1eq, he3eq, h, Finset.pair_comm])
      have hdc : d ≠ c := fun h => h23 (by rw [he2eq, he3eq, h])
      have hset : ({{b, a}, {b, c}, {b, d}} : Finset (Finset (Fin 8))) = H := by
        dsimp only [H]; rw [he1eq, he2eq, he3eq, Finset.pair_comm b a]
      obtain ⟨σ, hσ⟩ := k8_perm_K13 b a c d hab.symm hcb.symm hdb.symm hac hda.symm hdc.symm hset
      exact ⟨σ, Or.inr (Or.inr (Or.inl hσ))⟩
    · by_cases ha3 : a ∈ ({u3, v3} : Finset (Fin 8))
      · have h3d : ∃ d, d ≠ a ∧ ({u3, v3} : Finset (Fin 8)) = {a, d} := by
          rcases Finset.mem_insert.mp ha3 with rfl | ha3'
          · exact ⟨v3, hne3.symm, rfl⟩
          · rw [Finset.mem_singleton.mp ha3']; exact ⟨u3, hne3, Finset.pair_comm _ _⟩
        obtain ⟨d, hda, he3eq⟩ := h3d
        have hdb : d ≠ b := fun h => hb3 (he3eq ▸ h ▸ by simp)
        by_cases hdc : d = c
        · have hset : ({{a, b}, {b, c}, {a, c}} : Finset (Finset (Fin 8))) = H := by
            dsimp only [H]; rw [he1eq, he2eq, he3eq, hdc]
          obtain ⟨σ, hσ⟩ := k8_perm_K3 a b c hab hac hcb.symm hset
          exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inr hσ)))⟩
        · have hset : ({{d, a}, {a, b}, {b, c}} : Finset (Finset (Fin 8))) = H := by
            dsimp only [H]; rw [he1eq, he2eq, he3eq, Finset.pair_comm d a]
            ext S; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          obtain ⟨σ, hσ⟩ := k8_perm_P4 d a b c hda hdb hdc hab hac hcb.symm hset
          exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inl hσ)))⟩
      · rw [Finset.not_disjoint_iff] at h3disj
        obtain ⟨x, hxabc, hx3⟩ := h3disj
        have hxc : x = c := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxabc
          rcases hxabc with rfl | rfl | rfl
          · exact absurd hx3 ha3
          · exact absurd hx3 hb3
          · rfl
        have hc3 : c ∈ ({u3, v3} : Finset (Fin 8)) := hxc ▸ hx3
        have h3d : ∃ d, d ≠ c ∧ ({u3, v3} : Finset (Fin 8)) = {c, d} := by
          rcases Finset.mem_insert.mp hc3 with rfl | hc3'
          · exact ⟨v3, hne3.symm, rfl⟩
          · rw [Finset.mem_singleton.mp hc3']; exact ⟨u3, hne3, Finset.pair_comm _ _⟩
        obtain ⟨d, hdc, he3eq⟩ := h3d
        have hda : d ≠ a := fun h => ha3 (he3eq ▸ h ▸ by simp)
        have hdb : d ≠ b := fun h => hb3 (he3eq ▸ h ▸ by simp)
        have hset : ({{a, b}, {b, c}, {c, d}} : Finset (Finset (Fin 8))) = H := by
          dsimp only [H]; rw [he1eq, he2eq, he3eq]
        obtain ⟨σ, hσ⟩ := k8_perm_P4 a b c d hab hac hda.symm hcb.symm hdb.symm hdc.symm hset
        exact ⟨σ, Or.inr (Or.inr (Or.inr (Or.inl hσ)))⟩

/-- Every 3-edge simple graph `H` on `Fin 8` is permutation-isomorphic to one of the 5 graphs
`3K_2`, `P_3 + K_2`, `K_{1,3}`, `P_4`, or `K_3`. -/
theorem k8_three_edge_graph_classification {H : Finset (Finset (Fin 8))}
    (hH2 : ∀ e ∈ H, e.card = 2) (hH3 : H.card = 3) :
    ∃ σ : Equiv.Perm (Fin 8),
      permFamily σ k8Graph3K2 = H ∨
      permFamily σ k8GraphP3K2 = H ∨
      permFamily σ k8GraphK13 = H ∨
      permFamily σ k8GraphP4 = H ∨
      permFamily σ k8GraphK3 = H := by
  obtain ⟨e1, e2, e3, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hH3
  have he1 : e1.card = 2 := hH2 e1 (by simp)
  have he2 : e2.card = 2 := hH2 e2 (by simp)
  have he3 : e3.card = 2 := hH2 e3 (by simp)
  obtain ⟨u1, v1, hne1, rfl⟩ := Finset.card_eq_two.mp he1
  obtain ⟨u2, v2, hne2, rfl⟩ := Finset.card_eq_two.mp he2
  obtain ⟨u3, v3, hne3, rfl⟩ := Finset.card_eq_two.mp he3
  by_cases h12d : Disjoint ({u1, v1} : Finset (Fin 8)) {u2, v2}
  · exact k8_classify_disjoint_e12 hne1 hne2 hne3 h13 h23 h12d
  · exact k8_classify_meeting_e12 hne1 hne2 hne3 h12 h13 h23 h12d

/-- **Theorem 2(c)(1) — Universal Solver-Free Certification of `FC(6, 8) ≥ 26`:**
Every 25-element family of 6-subsets of `Fin 8` is Non-`FC` (`¬ IsFC T`). -/
theorem k8_all_25_sixSets_not_isFC {T : Finset (Finset (Fin 8))}
    (hT6 : ∀ S ∈ T, S.card = 6) (hTcard : T.card = 25) : ¬ IsFC T := by
  let all6 : Finset (Finset (Fin 8)) := (Finset.univ : Finset (Fin 8)).powersetCard 6
  have hTsub : T ⊆ all6 := fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT6 S hS⟩
  have hall6_card : all6.card = 28 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  let H : Finset (Finset (Fin 8)) := (all6 \ T).image compl
  have hH2 : ∀ e ∈ H, e.card = 2 := by
    intro e he; obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
    have hS6 := (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2
    rw [Finset.card_compl, Fintype.card_fin, hS6]
  have hH3 : H.card = 3 := by
    rw [Finset.card_image_of_injective _ compl_injective, Finset.card_sdiff_of_subset hTsub,
      hall6_card, hTcard]
  have hTeq : T = k8SixSets H := by
    ext S
    simp only [k8SixSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      H, Finset.mem_image, Finset.mem_sdiff, all6]
    constructor
    · intro hST
      exact ⟨hT6 S hST, fun ⟨S', ⟨_, hS'not⟩, hcomp⟩ => hS'not (by rwa [compl_injective hcomp])⟩
    · rintro ⟨hS6, hnot⟩
      by_contra hSnot
      exact hnot ⟨S, ⟨hS6, hSnot⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := k8_three_edge_graph_classification hH2 hH3
  have hperm6 : ∀ G : Finset (Finset (Fin 8)), permFamily σ G = H →
      permFamily σ (k8SixSets G) = k8SixSets H := by
    intro G hG
    ext S
    rw [mem_permFamily_iff]
    simp only [k8SixSets, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      permSet_card]
    have hcomp_perm : (permSet σ.symm S)ᶜ = permSet σ.symm Sᶜ := by
      ext i
      simp only [Finset.mem_compl, permSet, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro hnot
        refine ⟨σ i, ?_, Equiv.symm_apply_apply σ i⟩
        intro hmem; exact hnot ⟨σ i, hmem, Equiv.symm_apply_apply σ i⟩
      · rintro ⟨x, hxnot, rfl⟩ ⟨y, hyS, hyx⟩
        have hxy : y = x := σ.symm.injective hyx
        exact hxnot (hxy ▸ hyS)
    rw [hcomp_perm, ← mem_permFamily_iff σ G Sᶜ, hG]
  have h5 := k8_five_orbits_farkas_certs
  rw [hTeq]
  rcases hσ with h | h | h | h | h
  · rw [← hperm6 _ h, isFC_permFamily_iff]; exact h5.1.2
  · rw [← hperm6 _ h, isFC_permFamily_iff]; exact h5.2.1.2
  · rw [← hperm6 _ h, isFC_permFamily_iff]; exact h5.2.2.1.2
  · rw [← hperm6 _ h, isFC_permFamily_iff]; exact h5.2.2.2.1.2
  · rw [← hperm6 _ h, isFC_permFamily_iff]; exact h5.2.2.2.2.2

/-! ### Part 3B: $k = 9$ — Compact 173-Set $\mathbb{Z}_9$ Module (`86/173`) vs 293-Set Coatom (`431/879`) -/

/-- The compact **173-set** codimension-2 $\mathbb{Z}_9$-shifted union-closed module
`A_173(shift) = 2^{cyclicInterval 9 7 shift} ∪ {S ⊆ Fin 9 : 7 ≤ |S|}` in `UCM(U_{7, 9})`. -/
def moduleA173 (shift : Fin 9) : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S : Finset (Fin 9) => S ⊆ cyclicInterval 9 7 shift ∨ 7 ≤ S.card)

/-- The 293-set coatom module `A_293(shift) = 2^{cyclicInterval 9 8 shift} ∪ {S : 7 ≤ |S|}`
noted by `dabeeruhlaq12-cell` (`431/879 < 1/2`), for exact side-by-side comparison. -/
def moduleA293 (shift : Fin 9) : Finset (Finset (Fin 9)) :=
  Finset.univ.filter (fun S : Finset (Fin 9) => S ⊆ cyclicInterval 9 8 shift ∨ 7 ≤ S.card)

theorem moduleA173_isUCM (shift : Fin 9) : IsUCM (upperLayer 9 7) (moduleA173 shift) := by
  have hUC : IsUnionClosed (moduleA173 shift) := by
    intro A hA B hB
    have hA' := (Finset.mem_filter.mp hA).2
    have hB' := (Finset.mem_filter.mp hB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases hA' with hAU | hA7
    · rcases hB' with hBU | hB7
      · exact Or.inl (Finset.union_subset hAU hBU)
      · exact Or.inr (le_trans hB7 (Finset.card_le_card Finset.subset_union_right))
    · exact Or.inr (le_trans hA7 (Finset.card_le_card Finset.subset_union_left))
  have hsub : upperLayer 9 7 ⊆ moduleA173 shift := by
    intro B hB
    rw [mem_upperLayer_iff] at hB
    rcases hB with rfl | h7
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.empty_subset _)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h7⟩
  exact ⟨⟨⟨∅, hsub (empty_mem_upperLayer 9 7)⟩, fun X hX Y hY => hUC X hX Y (hsub hY)⟩, hUC⟩

theorem moduleA173_card (shift : Fin 9) : (moduleA173 shift).card = 173 := by
  let U := cyclicInterval 9 7 shift
  have hUc : U.card = 7 := cyclicInterval_card (by omega) shift
  let P := U.powerset
  let Q := Finset.univ.filter (fun S : Finset (Fin 9) => 7 ≤ S.card)
  have heq : moduleA173 shift = P ∪ Q := by
    ext S; simp [moduleA173, U, P, Q, Finset.mem_powerset]
  have hP : P.card = 128 := by rw [Finset.card_powerset, hUc]; norm_num
  have hQ : Q.card = 46 := by
    have hsplit : Q = (Finset.univ : Finset (Fin 9)).powersetCard 7 ∪
        (Finset.univ : Finset (Fin 9)).powersetCard 8 ∪
        (Finset.univ : Finset (Fin 9)).powersetCard 9 := by
      ext S; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_powersetCard, Finset.subset_univ]
      have hle : S.card ≤ 9 := by simpa using Finset.card_le_univ S
      omega
    have hd1 : Disjoint ((Finset.univ : Finset (Fin 9)).powersetCard 7)
        ((Finset.univ : Finset (Fin 9)).powersetCard 8) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
    have hd2 : Disjoint ((Finset.univ : Finset (Fin 9)).powersetCard 7 ∪
        (Finset.univ : Finset (Fin 9)).powersetCard 8)
        ((Finset.univ : Finset (Fin 9)).powersetCard 9) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have h9 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h1 with h7 | h8
      · have := (Finset.mem_powersetCard.mp h7).2; omega
      · have := (Finset.mem_powersetCard.mp h8).2; omega
    rw [hsplit, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    decide
  have hPQ : P ∩ Q = {U} := by
    ext S
    simp only [Finset.mem_inter, P, Q, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hSU, h7⟩; exact Finset.eq_of_subset_of_card_le hSU (by omega)
    · rintro rfl; exact ⟨Finset.Subset.rfl, by omega⟩
  have hinc := Finset.card_union_add_card_inter P Q
  rw [heq]
  rw [hP, hQ, hPQ, Finset.card_singleton] at hinc
  omega

theorem moduleA173_freq (shift i : Fin 9) :
    elementFreq (moduleA173 shift) i =
      37 + if i ∈ cyclicInterval 9 7 shift then 63 else 0 := by
  let U := cyclicInterval 9 7 shift
  have hUc : U.card = 7 := cyclicInterval_card (by omega) shift
  let Pi := U.powerset.filter (fun S => i ∈ S)
  let Qi := Finset.univ.filter (fun S : Finset (Fin 9) => 7 ≤ S.card ∧ i ∈ S)
  have heq : (moduleA173 shift).filter (fun S => i ∈ S) = Pi ∪ Qi := by
    ext S
    simp only [moduleA173, Pi, Qi, Finset.mem_filter, Finset.mem_union,
      Finset.mem_powerset, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun h => Or.inl ⟨h, h2⟩) (fun h => Or.inr ⟨h, h2⟩),
      fun h => h.elim (fun ⟨h1, h2⟩ => ⟨Or.inl h1, h2⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
  have hQi_card : Qi.card = 37 := by
    let E := Finset.univ.erase i
    have hEc : E.card = 8 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hbij : Qi.card = (E.powersetCard 6 ∪ E.powersetCard 7 ∪ E.powersetCard 8).card := by
      refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
      · intro S hS
        have ⟨h7, hiS⟩ := (Finset.mem_filter.mp hS).2
        have hle9 : S.card ≤ 9 := by simpa using Finset.card_le_univ S
        have hsub : S.erase i ⊆ E := Finset.erase_subset_erase i (Finset.subset_univ S)
        have herc : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hiS
        simp only [Finset.mem_union, Finset.mem_powersetCard]
        by_cases h7' : S.card = 7
        · exact Or.inl (Or.inl ⟨hsub, by omega⟩)
        · by_cases h8' : S.card = 8
          · exact Or.inl (Or.inr ⟨hsub, by omega⟩)
          · exact Or.inr ⟨hsub, by omega⟩
      · intro S₁ hS₁ S₂ hS₂ heq'
        rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2.2,
          ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2.2, heq']
      · intro T hT
        have hTsub : T ⊆ E := by
          simp only [Finset.mem_union, Finset.mem_powersetCard] at hT
          rcases hT with (⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩ <;> exact h
        have hiT : i ∉ T := fun h => (Finset.notMem_erase i Finset.univ) (hTsub h)
        have hT6 : 6 ≤ T.card := by
          simp only [Finset.mem_union, Finset.mem_powersetCard] at hT
          rcases hT with (⟨_, hc⟩ | ⟨_, hc⟩) | ⟨_, hc⟩ <;> omega
        refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [Finset.card_insert_of_notMem hiT]; omega, Finset.mem_insert_self i T⟩,
          Finset.erase_insert hiT⟩
    have hd1 : Disjoint (E.powersetCard 6) (E.powersetCard 7) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
    have hd2 : Disjoint (E.powersetCard 6 ∪ E.powersetCard 7) (E.powersetCard 8) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have h8 := (Finset.mem_powersetCard.mp h2).2
      rcases Finset.mem_union.mp h1 with h6 | h7
      · have := (Finset.mem_powersetCard.mp h6).2; omega
      · have := (Finset.mem_powersetCard.mp h7).2; omega
    rw [hbij, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard, hEc]
    decide
  unfold elementFreq
  rw [heq]
  split_ifs with hiU
  · have hPi : Pi.card = 64 := by rw [card_powerset_filter_mem U hiU, hUc]; norm_num
    have hPQi : Pi ∩ Qi = {U} := by
      ext S
      simp only [Finset.mem_inter, Pi, Qi, Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hSU, _⟩, h7, _⟩; exact Finset.eq_of_subset_of_card_le hSU (by omega)
      · rintro rfl; exact ⟨⟨Finset.Subset.rfl, hiU⟩, by omega, hiU⟩
    have hinc := Finset.card_union_add_card_inter Pi Qi
    rw [hPi, hQi_card, hPQi, Finset.card_singleton] at hinc
    omega
  · simp only [add_zero]
    have hPi0 : Pi = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
      exact hiU (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
    rw [hPi0, Finset.empty_union, hQi_card]

/-- **Theorem 2(c)(2) — Compact 173-Set $\mathbb{Z}_9$-Symmetric Farkas Refutation on `U_{7, 9}`:**
9 cyclic shifts of `moduleA173` (`173` sets each, total `1557`, uniform atom degree `774`, exact
ratio `774 / 1557 = 86 / 173 < 1 / 2`) prove `UCMUpperBound (upperLayer 9 7) (86 / 173)`,
`¬ IsFC (upperLayer 9 7)`, and Pulaj–Wood's `¬ IsFC (C([9], 7))` (undefined `FC(7, 9)`)! -/
theorem k9_u79_moduleA173_refutation :
    (∀ shift : Fin 9, IsUCM (upperLayer 9 7) (moduleA173 shift) ∧ (moduleA173 shift).card = 173) ∧
    (∑ shift : Fin 9, (moduleA173 shift).card = 1557) ∧
    (∀ i : Fin 9, ∑ shift : Fin 9, elementFreq (moduleA173 shift) i = 774) ∧
    UCMUpperBound (upperLayer 9 7) (86 / 173) ∧
    ¬ IsFC (upperLayer 9 7) ∧
    ¬ IsFC ((Finset.univ : Finset (Fin 9)).powersetCard 7) := by
  have htot : ∑ shift : Fin 9, (moduleA173 shift).card = 1557 := by
    simp [moduleA173_card]
  have hdeg : ∀ i : Fin 9, ∑ shift : Fin 9, elementFreq (moduleA173 shift) i = 774 := by
    intro i
    simp_rw [moduleA173_freq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
      count_shifts_mem_cyclicInterval (by omega : 7 ≤ 9) i]
  have hub : UCMUpperBound (upperLayer 9 7) (86 / 173) := by
    refine ucmUpperBound_of_farkas (Finset.univ : Finset (Fin 9)) moduleA173 (fun _ => 1)
      (fun shift _ _ => moduleA173_isUCM shift) ⟨0, Finset.mem_univ _, by omega⟩ fun i => ?_
    simp only [Nat.cast_one, one_mul, ← Nat.cast_sum, hdeg i, htot]
    norm_num
  have hnot_u79 : ¬ IsFC (upperLayer 9 7) :=
    not_isFC_of_farkas_ucm (Finset.univ : Finset (Fin 9)) (upperLayer_isUnionClosed 9 7)
      moduleA173 (fun _ => 1) (fun shift _ _ => moduleA173_isUCM shift) fun i => by
        simp only [one_mul, hdeg i, htot]; omega
  have hnot_7sets : ¬ IsFC ((Finset.univ : Finset (Fin 9)).powersetCard 7) := by
    have hsub : (Finset.univ : Finset (Fin 9)).powersetCard 7 ⊆ upperLayer 9 7 := by
      intro S hS; rw [mem_upperLayer_iff]
      exact Or.inr (le_of_eq (Finset.mem_powersetCard.mp hS).2.symm)
    have hgen : ∀ F : Finset (Finset (Fin 9)), IsUnionClosed F → ∅ ∈ F →
        (Finset.univ : Finset (Fin 9)).powersetCard 7 ⊆ F → upperLayer 9 7 ⊆ F := by
      intro F hUC h0 h7F S hS
      rw [mem_upperLayer_iff] at hS
      rcases hS with rfl | hcard
      · exact h0
      · let Ts := S.powersetCard 7
        have hTsub : Ts ⊆ F := fun U hU =>
          h7F (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hU).2⟩)
        obtain ⟨U0, hU0S, hU0c⟩ := Finset.exists_subset_card_eq hcard
        have hTne : Ts.Nonempty := ⟨U0, Finset.mem_powersetCard.mpr ⟨hU0S, hU0c⟩⟩
        have hbi : Ts.biUnion id = S := by
          ext x; simp only [Finset.mem_biUnion, id_eq, Ts, Finset.mem_powersetCard]
          constructor
          · rintro ⟨U, ⟨hUS, _⟩, hxU⟩; exact hUS hxU
          · intro hxS
            have h6 : 6 ≤ (S.erase x).card := by rw [Finset.card_erase_of_mem hxS]; omega
            obtain ⟨V, hVS, hVc⟩ := Finset.exists_subset_card_eq h6
            have hxV : x ∉ V := fun h => (Finset.notMem_erase x S) (hVS h)
            refine ⟨insert x V, ⟨Finset.insert_subset_iff.mpr
              ⟨hxS, Finset.Subset.trans hVS (Finset.erase_subset x S)⟩,
              by rw [Finset.card_insert_of_notMem hxV, hVc]⟩, Finset.mem_insert_self x V⟩
        rw [← hbi]
        exact biUnion_subset_mem_of_isUnionClosed hUC Ts hTsub hTne
    rw [isFC_iff_of_generated hsub hgen]
    exact hnot_u79
  exact ⟨fun shift => ⟨moduleA173_isUCM shift, moduleA173_card shift⟩,
    htot, hdeg, hub, hnot_u79, hnot_7sets⟩

/-- Comparison with the 293-set coatom witness `moduleA293` (`431 / 879 < 86 / 173 < 1 / 2`,
`120` more sets per module than `moduleA173`, crediting `dabeeruhlaq12-cell`). -/
theorem k9_moduleA293_comparison (shift : Fin 9) :
    (moduleA293 shift).card = 293 ∧
    (moduleA173 shift).card + 120 = (moduleA293 shift).card ∧
    (431 / 879 : ℚ) < 86 / 173 ∧ (86 / 173 : ℚ) < 1 / 2 := by
  have h293 : (moduleA293 shift).card = 293 := by
    let U := cyclicInterval 9 8 shift
    have hUc : U.card = 8 := cyclicInterval_card (by omega) shift
    let P := U.powerset
    let Q := Finset.univ.filter (fun S : Finset (Fin 9) => 7 ≤ S.card)
    have heq : moduleA293 shift = P ∪ Q := by
      ext S; simp [moduleA293, U, P, Q, Finset.mem_powerset]
    have hP : P.card = 256 := by rw [Finset.card_powerset, hUc]; norm_num
    have hQ : Q.card = 46 := by
      have hsplit : Q = (Finset.univ : Finset (Fin 9)).powersetCard 7 ∪
          (Finset.univ : Finset (Fin 9)).powersetCard 8 ∪
          (Finset.univ : Finset (Fin 9)).powersetCard 9 := by
        ext S; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_powersetCard, Finset.subset_univ]
        have hle : S.card ≤ 9 := by simpa using Finset.card_le_univ S
        omega
      have hd1 : Disjoint ((Finset.univ : Finset (Fin 9)).powersetCard 7)
          ((Finset.univ : Finset (Fin 9)).powersetCard 8) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have := (Finset.mem_powersetCard.mp h1).2; have := (Finset.mem_powersetCard.mp h2).2; omega
      have hd2 : Disjoint ((Finset.univ : Finset (Fin 9)).powersetCard 7 ∪
          (Finset.univ : Finset (Fin 9)).powersetCard 8)
          ((Finset.univ : Finset (Fin 9)).powersetCard 9) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have h9 := (Finset.mem_powersetCard.mp h2).2
        rcases Finset.mem_union.mp h1 with h7 | h8
        · have := (Finset.mem_powersetCard.mp h7).2; omega
        · have := (Finset.mem_powersetCard.mp h8).2; omega
      rw [hsplit, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
      decide
    have hPQ : (P ∩ Q).card = 9 := by
      have h1 : P ∩ Q = insert U (U.powersetCard 7) := by
        ext S
        simp only [Finset.mem_inter, P, Q, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hSU, h7⟩
          have hle := Finset.card_le_card hSU
          by_cases h8 : S.card = 8
          · left; exact Finset.eq_of_subset_of_card_le hSU (by omega)
          · right; exact ⟨hSU, by omega⟩
        · rintro (rfl | ⟨hSU, h7⟩)
          · exact ⟨Finset.Subset.rfl, by omega⟩
          · exact ⟨hSU, by omega⟩
      have hUnot : U ∉ U.powersetCard 7 := by
        intro h; have := (Finset.mem_powersetCard.mp h).2; omega
      rw [h1, Finset.card_insert_of_notMem hUnot, Finset.card_powersetCard, hUc]; decide
    have hinc := Finset.card_union_add_card_inter P Q
    rw [heq]; rw [hP, hQ, hPQ] at hinc; omega
  exact ⟨h293, by rw [moduleA173_card, h293], by norm_num, by norm_num⟩

/-! ### Part 3C: Coatom Cutoff (`k = 5` All-Coatoms `FC` vs `k = 6` 38-Set Non-`FC` Module) -/

/-- **Coatom Cutoff at $k = 5$ (`FC(4, 5) = 5`):**
Pure analytical proof that `upperLayer 5 4` (`∅` + all five 4-sets + `[5]`) has
`c_Poonen = 1/2` and is `FC`. -/
theorem k5_coatoms_isFC : HasExactUCMValue (upperLayer 5 4) (1 / 2) ∧ IsFC (upperLayer 5 4) := by
  have hlo : UCMLowerBound (upperLayer 5 4) (1 / 2) := by
    refine ⟨uniformWeight 5, isWeightSimplex_uniformWeight (by omega), fun A hA => ?_⟩
    have huniv : (Finset.univ : Finset (Fin 5)) ∈ A :=
      univ_mem_of_isMod_univ (mem_upperLayer_iff.mpr (Or.inr (by simp))) hA.1
    have hUC : IsUnionClosed A := hA.2
    let A0 := A.filter (fun S => S.card = 0)
    let A1 := A.filter (fun S => S.card = 1)
    let A2 := A.filter (fun S => S.card = 2)
    let A3 := A.filter (fun S => S.card = 3)
    let A4 := A.filter (fun S => S.card = 4)
    let A5 := A.filter (fun S => S.card = 5)
    have hsum_eq : ∑ S ∈ A, (2 * (S.card : ℤ) - 5) =
        -5 * (A0.card : ℤ) - 3 * (A1.card : ℤ) - (A2.card : ℤ) + (A3.card : ℤ) +
        3 * (A4.card : ℤ) + 5 * (A5.card : ℤ) := by
      have hcard_in : ∀ S ∈ A, S.card ∈ Finset.range 6 := fun S _ => by
        have hle : S.card ≤ 5 := by simpa using Finset.card_le_univ S
        exact Finset.mem_range.mpr (by omega)
      rw [← Finset.sum_fiberwise_of_maps_to hcard_in]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hlayer : ∀ m : ℕ, ∑ S ∈ A.filter (fun S => S.card = m), (2 * (S.card : ℤ) - 5) =
          (2 * (m : ℤ) - 5) * ((A.filter (fun S => S.card = m)).card : ℤ) := by
        intro m
        have hterm : ∀ S ∈ A.filter (fun S => S.card = m), (2 * (S.card : ℤ) - 5) = 2 * (m : ℤ) - 5 :=
          fun S hS => by rw [(Finset.mem_filter.mp hS).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      simp_rw [hlayer]
      dsimp only [A0, A1, A2, A3, A4, A5]
      push_cast; ring
    have hA5 : A5.card = 1 := by
      have heq : A5 = {Finset.univ} := by
        ext S; simp only [A5, Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨_, hc⟩ => Finset.eq_univ_of_card S (by simpa using hc),
          fun h => h ▸ ⟨huniv, by simp⟩⟩
      rw [heq, Finset.card_singleton]
    have hA1_le5 : A1.card ≤ 5 := by
      have hsub : A1 ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 1 :=
        fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      exact le_trans (Finset.card_le_card hsub) (by decide)
    have hA2_le10 : A2.card ≤ 10 := by
      have hsub : A2 ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 2 :=
        fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩
      exact le_trans (Finset.card_le_card hsub) (by decide)
    have hA0_le1 : A0.card ≤ 1 := by
      have hsub : A0 ⊆ {∅} := fun S hS =>
        Finset.mem_singleton.mpr (Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2)
      exact le_trans (Finset.card_le_card hsub) (by simp)
    -- Helper: if S ∈ A, then for every v ∉ S, univ.erase v = S ∪ univ.erase v ∈ A4!
    have hcoat_from : ∀ S ∈ A, 5 - S.card ≤ A4.card := by
      intro S hSA
      have hsub : (Sᶜ).image (fun v => Finset.univ.erase v) ⊆ A4 := by
        intro X hX; obtain ⟨v, hvSc, rfl⟩ := Finset.mem_image.mp hX
        have hvS : v ∉ S := Finset.mem_compl.mp hvSc
        have h4mem : Finset.univ.erase v ∈ upperLayer 5 4 :=
          mem_upperLayer_iff.mpr (Or.inr (by
            rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]))
        have hu : S ∪ Finset.univ.erase v = Finset.univ.erase v := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true]
          exact ⟨fun h => h.elim (fun hxS hxv => hvS (hxv ▸ hxS)) id, Or.inr⟩
        refine Finset.mem_filter.mpr ⟨hu ▸ hA.1.2 S hSA _ h4mem, ?_⟩
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hinj : Function.Injective (fun v : Fin 5 => Finset.univ.erase v) := by
        intro u v huv; dsimp only at huv; by_contra hne
        have : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩
        rw [← huv] at this; exact (Finset.notMem_erase u Finset.univ) this
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_compl, Fintype.card_fin] at hc
      exact hc
    -- Core bound: 3 * A4 - 5 * A0 ≥ 12 (if A0 = 1 then A4 = 5 -> 15 - 5 = 10; wait: if A0 = 0 and A1 ≥ 1 -> A4 ≥ 4 -> 12; if A0 = 0 and A1 = 0 -> if A2 ≥ 1 then A4 ≥ 3 -> 9 + 5 - 10 = 4)!
    have hnonneg : 0 ≤ ∑ S ∈ A, (2 * (S.card : ℤ) - 5) := by
      rw [hsum_eq, hA5]
      by_cases hA1_0 : A1.card = 0
      · -- No singletons!
        by_cases hA0_0 : A0.card = 0
        · by_cases hA2_0 : A2.card = 0
          · omega
          · obtain ⟨P, hP⟩ := Finset.card_pos.mp (by omega : 0 < A2.card)
            have hA4_ge3 : 3 ≤ A4.card := by
              have h := hcoat_from P (Finset.mem_filter.mp hP).1
              rw [(Finset.mem_filter.mp hP).2] at h; omega
            omega
        · have h0A : (∅ : Finset (Fin 5)) ∈ A := by
            obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
            have hXe : X = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hX).2
            exact hXe ▸ (Finset.mem_filter.mp hX).1
          have hA4_ge5 : 5 ≤ A4.card := by simpa using hcoat_from ∅ h0A
          omega
      · -- At least 1 singleton! So either A0 = 1 (A4 = 5, 3*A4 - 5*A0 = 10) or A0 = 0 (A4 ≥ 4, 3*A4 - 5*A0 ≥ 12)!
        have hBase15 : 15 ≤ 3 * (A4.card : ℤ) + 5 - 5 * (A0.card : ℤ) := by
          by_cases hA0_0 : A0.card = 0
          · obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
            have hA4_ge4 : 4 ≤ A4.card := by
              have h := hcoat_from X (Finset.mem_filter.mp hX).1
              rw [(Finset.mem_filter.mp hX).2] at h; omega
            omega
          · obtain ⟨X, hX⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
            have hXe : X = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hX).2
            have hA4_ge5 : 5 ≤ A4.card := by simpa using hcoat_from ∅ (hXe ▸ (Finset.mem_filter.mp hX).1)
            omega
        let S1 : Finset (Fin 5) := Finset.univ.filter (fun i => ({i} : Finset (Fin 5)) ∈ A)
        have hS1_eq : S1.card = A1.card := by
          refine Finset.card_bij (fun i _ => ({i} : Finset (Fin 5))) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).2, Finset.card_singleton i⟩
          · intro i _ j _ h; exact Finset.singleton_injective h
          · intro X hX; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hX).2
            exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).1⟩, rfl⟩
        -- Every 3-subset of S1 lies in A3!
        have hA3_ge_choose : Nat.choose S1.card 3 ≤ A3.card := by
          have hsub : S1.powersetCard 3 ⊆ A3 := by
            intro T hT; have ⟨hTS1, hT3⟩ := Finset.mem_powersetCard.mp hT
            have hbi : (T.image (fun i => ({i} : Finset (Fin 5)))).biUnion id = T := by ext x; simp
            have hTA : T ∈ A := by
              rw [← hbi]
              exact biUnion_subset_mem_of_isUnionClosed hUC _
                (fun Y hY => by obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hY; exact (Finset.mem_filter.mp (hTS1 hiT)).2)
                ((Finset.card_pos.mp (by omega : 0 < T.card)).image _)
            exact Finset.mem_filter.mpr ⟨hTA, hT3⟩
          simpa [Finset.card_powersetCard] using Finset.card_le_card hsub
        -- Case split on A1.card ∈ {1, 2, 3, 4, 5}!
        have h15 : S1.card = 1 ∨ S1.card = 2 ∨ S1.card = 3 ∨ S1.card = 4 ∨ S1.card = 5 := by omega
        rcases h15 with hs | hs | hs | hs | hs
        · omega
        · -- s = 2: need A2 - A3 ≤ 9; if A2 = 10 then all 2-sets in A so all 3-sets in A (A3 = 10)!
          by_cases h10 : A2.card = 10
          · have hall2 : ∀ P : Finset (Fin 5), P.card = 2 → P ∈ A := by
              have heq : A2 = (Finset.univ : Finset (Fin 5)).powersetCard 2 :=
                Finset.eq_of_subset_of_card_le
                  (fun S hS => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hS).2⟩)
                  (by rw [h10]; decide)
              intro P hP; exact (Finset.mem_filter.mp (heq ▸ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hP⟩)).1
            have hA3_ge1 : 1 ≤ A3.card := by
              have h123 : ({0, 1, 2} : Finset (Fin 5)) ∈ A3 := by
                have hu : ({0, 1} : Finset (Fin 5)) ∪ {1, 2} = {0, 1, 2} := by decide
                exact Finset.mem_filter.mpr ⟨hu ▸ hUC _ (hall2 {0, 1} (by decide)) _ (hall2 {1, 2} (by decide)), by decide⟩
              exact Finset.card_pos.mpr ⟨_, h123⟩
            omega
          · omega
        · -- s = 3: need A2 - A3 ≤ 6; already A3 ≥ C(3,3) = 1! If A2 ≥ 8, at least 5 pairs touch S1ᶜ (size 2),
          -- so at least 4 cross pairs {a, v} (a ∈ S1, v ∉ S1), generating ≥ 3 MORE 3-sets (total A3 ≥ 4)!
          have hA3_ge1 : 1 ≤ A3.card := by
            rw [hs, show Nat.choose 3 3 = 1 by decide] at hA3_ge_choose; exact hA3_ge_choose
          by_cases hA2_le7 : A2.card ≤ 7
          · omega
          · -- At least 8 pairs in A2! Count cross pairs C = {P ∈ A2 | (P ∩ S1).card = 1}:
            -- Total pairs inside S1 is C(3,2) = 3, inside S1ᶜ (size 2) is 1, so |C| ≥ 8 - 4 = 4!
            let Cross := A2.filter (fun P => (P ∩ S1).card = 1)
            have hCross_ge4 : 4 ≤ Cross.card := by
              let NonCross := A2.filter (fun P => (P ∩ S1).card ≠ 1)
              have hNC_sub : NonCross ⊆ S1.powersetCard 2 ∪ (S1ᶜ).powersetCard 2 := by
                intro P hP
                have ⟨hPA2, hne1⟩ := Finset.mem_filter.mp hP
                have hP2 : P.card = 2 := (Finset.mem_filter.mp hPA2).2
                have hle : (P ∩ S1).card ≤ 2 := hP2 ▸ Finset.card_le_card Finset.inter_subset_left
                by_cases h0 : (P ∩ S1).card = 0
                · exact Finset.mem_union_right _ (Finset.mem_powersetCard.mpr ⟨fun x hxP =>
                    Finset.mem_compl.mpr fun hxS1 => by
                      have : x ∈ P ∩ S1 := Finset.mem_inter.mpr ⟨hxP, hxS1⟩
                      rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty _ this, hP2⟩)
                · exact Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨by
                    have heq : P ∩ S1 = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
                    exact heq ▸ Finset.inter_subset_right, hP2⟩)
              have hNC_le4 : NonCross.card ≤ 4 := by
                have hsc : (S1ᶜ).card = 2 := by
                  have := Finset.card_add_card_compl S1; rw [Fintype.card_fin] at this; omega
                calc
                  NonCross.card ≤ (S1.powersetCard 2 ∪ (S1ᶜ).powersetCard 2).card := Finset.card_le_card hNC_sub
                  _ ≤ (S1.powersetCard 2).card + ((S1ᶜ).powersetCard 2).card := Finset.card_union_le _ _
                  _ = 4 := by rw [Finset.card_powersetCard, Finset.card_powersetCard, hs, hsc]; decide
              have hsum := card_filter_add_card_filter_not A2 (fun P => (P ∩ S1).card = 1)
              change Cross.card + NonCross.card = A2.card at hsum
              omega
            -- Every v ∉ S1 with ≥ 1 cross pair {u, v} generates 2 distinct 3-sets {a, u, v} (a ∈ S1 \ {u})!
            -- Since |S1ᶜ| = 2 and |Cross| ≥ 4, BOTH v1, v2 ∈ S1ᶜ have a cross pair (since each v has ≤ 3 cross pairs!),
            -- generating 2 + 2 = 4 NEW 3-sets (disjoint from S1), so A3.card ≥ 1 + 4 = 5!
            have hsc2 : (S1ᶜ).card = 2 := by
              have := Finset.card_add_card_compl S1; rw [Fintype.card_fin] at this; omega
            obtain ⟨v1, v2, hv12, hSc_eq⟩ := Finset.card_eq_two.mp hsc2
            have hv_has : ∀ v ∈ S1ᶜ, ∃ u ∈ S1, ({u, v} : Finset (Fin 5)) ∈ A := by
              intro v hvSc
              by_contra hnone
              push Not at hnone
              let w : Fin 5 := if v = v1 then v2 else v1
              have hwSc : w ∈ S1ᶜ := by rw [hSc_eq]; dsimp [w]; split_ifs <;> simp
              have hCross_sub : Cross ⊆ S1.image (fun u => ({u, w} : Finset (Fin 5))) := by
                intro P hP
                have ⟨hPA2, h1⟩ := Finset.mem_filter.mp hP
                have ⟨hPA, hP2⟩ := Finset.mem_filter.mp hPA2
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
                have huP : u ∈ P := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).1
                have huS1 : u ∈ S1 := (Finset.mem_inter.mp (hu ▸ Finset.mem_singleton_self u)).2
                have her1 : (P.erase u).card = 1 := by rw [Finset.card_erase_of_mem huP, hP2]
                obtain ⟨y, hy⟩ := Finset.card_eq_one.mp her1
                have hyP : y ∈ P := (Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)).2
                have hyu : y ≠ u := (Finset.mem_erase.mp (hy ▸ Finset.mem_singleton_self y)).1
                have hySc : y ∈ S1ᶜ := by
                  refine Finset.mem_compl.mpr fun hyS1 => ?_
                  have : y ∈ P ∩ S1 := Finset.mem_inter.mpr ⟨hyP, hyS1⟩
                  rw [hu, Finset.mem_singleton] at this; exact hyu this
                have hPeq : P = {u, y} := by rw [← Finset.insert_erase huP, hy]
                have hyw : y = w := by
                  rw [hSc_eq, Finset.mem_insert, Finset.mem_singleton] at hvSc hySc
                  dsimp [w]
                  rcases hvSc with rfl | rfl <;> rcases hySc with rfl | rfl
                  · exact absurd (hPeq ▸ hPA) (hnone u huS1)
                  · simp
                  · simp [hv12.symm]
                  · exact absurd (hPeq ▸ hPA) (hnone u huS1)
                exact Finset.mem_image.mpr ⟨u, huS1, hyw ▸ hPeq.symm⟩
              have hle3 : Cross.card ≤ 3 :=
                le_trans (Finset.card_le_card hCross_sub) (le_trans Finset.card_image_le (by omega))
              omega
            obtain ⟨u1, hu1S1, h1A⟩ := hv_has v1 (by simp [hSc_eq])
            obtain ⟨u2, hu2S1, h2A⟩ := hv_has v2 (by simp [hSc_eq])
            have hv1n : v1 ∉ S1 := Finset.mem_compl.mp (by simp [hSc_eq])
            have hv2n : v2 ∉ S1 := Finset.mem_compl.mp (by simp [hSc_eq])
            let G1 := (S1.erase u1).image (fun a => ({a, u1, v1} : Finset (Fin 5)))
            let G2 := (S1.erase u2).image (fun a => ({a, u2, v2} : Finset (Fin 5)))
            have hG1_sub : G1 ⊆ A3 := by
              intro T hT; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
              have ⟨hau, haS1⟩ := Finset.mem_erase.mp ha
              have hav1 : a ≠ v1 := fun h => hv1n (h ▸ haS1)
              have hu1v1 : u1 ≠ v1 := fun h => hv1n (h ▸ hu1S1)
              refine Finset.mem_filter.mpr ⟨?_, ?_⟩
              · rw [← Finset.singleton_union]; exact hUC {a} (Finset.mem_filter.mp haS1).2 _ h1A
              · rw [Finset.card_insert_of_notMem (by simp [hau, hav1]), Finset.card_pair hu1v1]
            have hG2_sub : G2 ⊆ A3 := by
              intro T hT; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
              have ⟨hau, haS1⟩ := Finset.mem_erase.mp ha
              have hav2 : a ≠ v2 := fun h => hv2n (h ▸ haS1)
              have hu2v2 : u2 ≠ v2 := fun h => hv2n (h ▸ hu2S1)
              refine Finset.mem_filter.mpr ⟨?_, ?_⟩
              · rw [← Finset.singleton_union]; exact hUC {a} (Finset.mem_filter.mp haS1).2 _ h2A
              · rw [Finset.card_insert_of_notMem (by simp [hau, hav2]), Finset.card_pair hu2v2]
            have hd12 : Disjoint G1 G2 := by
              rw [Finset.disjoint_left]; intro T h1 h2
              obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
              obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp h2
              have : v1 ∈ ({b, u2, v2} : Finset (Fin 5)) := hbeq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | rfl | rfl
              · exact hv1n (Finset.mem_erase.mp hb).2
              · exact hv1n hu2S1
              · exact hv12 rfl
            have hG1c : G1.card = 2 := by
              rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hu1S1, hs]
              intro a ha b _ heq; dsimp only at heq
              have : a ∈ ({b, u1, v1} : Finset (Fin 5)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h | h
              · rfl
              · exact absurd h (Finset.mem_erase.mp ha).1
              · exact absurd (h ▸ (Finset.mem_erase.mp ha).2) hv1n
            have hG2c : G2.card = 2 := by
              rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem hu2S1, hs]
              intro a ha b _ heq; dsimp only at heq
              have : a ∈ ({b, u2, v2} : Finset (Fin 5)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h | h
              · rfl
              · exact absurd h (Finset.mem_erase.mp ha).1
              · exact absurd (h ▸ (Finset.mem_erase.mp ha).2) hv2n
            have hA3_ge4 : 4 ≤ A3.card := by
              have hle := Finset.card_le_card (Finset.union_subset hG1_sub hG2_sub)
              rw [Finset.card_union_of_disjoint hd12, hG1c, hG2c] at hle; exact hle
            omega
        · -- s = 4: A3 ≥ C(4, 3) = 4! So need A2 - A3 ≤ 3 -> if A2 ≤ 7 done! If A2 ≥ 8, at least 2 pairs touch v ∉ S1!
          have hA3_ge4 : 4 ≤ A3.card := by
            rw [hs, show Nat.choose 4 3 = 4 by decide] at hA3_ge_choose; exact hA3_ge_choose
          by_cases hA2_le7 : A2.card ≤ 7
          · omega
          · have hsc1 : (S1ᶜ).card = 1 := by
              have := Finset.card_add_card_compl S1; rw [Fintype.card_fin] at this; omega
            obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hsc1
            have hvnot : v ∉ S1 := Finset.mem_compl.mp (hv ▸ Finset.mem_singleton_self v)
            have hex_u : ∃ u ∈ S1, ({u, v} : Finset (Fin 5)) ∈ A := by
              by_contra hnone; push Not at hnone
              have hsub : A2 ⊆ S1.powersetCard 2 := by
                intro P hP; have ⟨hPA, hP2⟩ := Finset.mem_filter.mp hP
                refine Finset.mem_powersetCard.mpr ⟨?_, hP2⟩
                intro x hxP; by_contra hxnot
                have hxv : x = v := Finset.mem_singleton.mp (hv ▸ Finset.mem_compl.mpr hxnot)
                subst hxv
                have her1 : (P.erase x).card = 1 := by rw [Finset.card_erase_of_mem hxP, hP2]
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp her1
                have huP : u ∈ P := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).2
                have hux : u ≠ x := (Finset.mem_erase.mp (hu ▸ Finset.mem_singleton_self u)).1
                have huS1 : u ∈ S1 := by
                  by_contra hunot
                  exact hux (Finset.mem_singleton.mp (hv ▸ Finset.mem_compl.mpr hunot))
                have hPeq : P = {u, x} := by rw [← Finset.insert_erase hxP, hu, Finset.pair_comm]
                exact hnone u huS1 (hPeq ▸ hPA)
              have hle6 : A2.card ≤ 6 := by
                have hc := Finset.card_le_card hsub
                rw [Finset.card_powersetCard, hs] at hc
                exact le_trans hc (by decide)
              omega
            obtain ⟨u, huS1, huvA⟩ := hex_u
            let Gv := (S1.erase u).image (fun a => ({a, u, v} : Finset (Fin 5)))
            have hGv_sub : Gv ⊆ A3 := by
              intro T hT; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
              have ⟨hau, haS1⟩ := Finset.mem_erase.mp ha
              have hav : a ≠ v := fun h => hvnot (h ▸ haS1)
              have huv : u ≠ v := fun h => hvnot (h ▸ huS1)
              refine Finset.mem_filter.mpr ⟨by rw [← Finset.singleton_union]; exact hUC {a} (Finset.mem_filter.mp haS1).2 _ huvA,
                by rw [Finset.card_insert_of_notMem (by simp [hau, hav]), Finset.card_pair huv]⟩
            have hdisj : Disjoint (S1.powersetCard 3) Gv := by
              rw [Finset.disjoint_left]; intro T h1 h2
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
              exact hvnot ((Finset.mem_powersetCard.mp h1).1 (by simp))
            have hS1_sub3 : S1.powersetCard 3 ⊆ A3 := by
              intro T hT; have ⟨hTS1, hT3⟩ := Finset.mem_powersetCard.mp hT
              have hbi : (T.image (fun i => ({i} : Finset (Fin 5)))).biUnion id = T := by ext x; simp
              refine Finset.mem_filter.mpr ⟨?_, hT3⟩
              rw [← hbi]
              exact biUnion_subset_mem_of_isUnionClosed hUC _
                (fun Y hY => by obtain ⟨i, hiT, rfl⟩ := Finset.mem_image.mp hY; exact (Finset.mem_filter.mp (hTS1 hiT)).2)
                ((Finset.card_pos.mp (by omega : 0 < T.card)).image _)
            have hGvc : Gv.card = 3 := by
              rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem huS1, hs]
              intro a ha b _ heq; dsimp only at heq
              have : a ∈ ({b, u, v} : Finset (Fin 5)) := heq ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with rfl | h | h
              · rfl
              · exact absurd h (Finset.mem_erase.mp ha).1
              · exact absurd (h ▸ (Finset.mem_erase.mp ha).2) hvnot
            have hA3_ge7 : 7 ≤ A3.card := by
              have hle := Finset.card_le_card (Finset.union_subset hS1_sub3 hGv_sub)
              rw [Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, hs, hGvc,
                show Nat.choose 4 3 = 4 by decide] at hle
              exact hle
            omega
        · -- s = 5: A3 ≥ C(5, 3) = 10, so 15 - 15 - A2 + A3 ≥ 0!
          have hA3_ge10 : 10 ≤ A3.card := by
            rw [hs, show Nat.choose 5 3 = 10 by decide] at hA3_ge_choose; exact hA3_ge_choose
          omega
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hnonneg
    have hq : (5 : ℚ) * (A.card : ℚ) ≤ 2 * (∑ S ∈ A, (S.card : ℚ)) := by
      have hq' : (0 : ℚ) ≤ ((2 * ∑ S ∈ A, (S.card : ℤ) - (A.card : ℤ) * 5 : ℤ) : ℚ) := by
        exact_mod_cast hnonneg
      push_cast at hq'; linarith
    rw [weightedFreqSum_uniformWeight]; linarith
  exact ⟨⟨hlo, ucmUpperBound_half (upperLayer 5 4)⟩, isFC_of_ucmLowerBound_half hlo⟩

/-- **Coatom Cutoff at $k = 6$ (`FC(5, 6) = ∞`):**
6 shifts of the 38-set coatom module `2^{[6] \ {j}} ∪ {|S| ≥ 5}` give total weight
`6 * 38 = 228` and uniform atom degree `111`, ratio `111 / 228 = 37 / 76 < 1 / 2`, refuting `IsFC`. -/
def moduleA38 (j : Fin 6) : Finset (Finset (Fin 6)) :=
  Finset.univ.filter (fun S : Finset (Fin 6) => S ⊆ Finset.univ.erase j ∨ 5 ≤ S.card)

theorem k6_coatoms_not_isFC :
    (∀ j : Fin 6, IsUCM (upperLayer 6 5) (moduleA38 j) ∧ (moduleA38 j).card = 38) ∧
    (∑ j : Fin 6, (moduleA38 j).card = 228) ∧
    (∀ i : Fin 6, ∑ j : Fin 6, elementFreq (moduleA38 j) i = 111) ∧
    UCMUpperBound (upperLayer 6 5) (37 / 76) ∧
    ¬ IsFC (upperLayer 6 5) := by
  have hucm : ∀ j : Fin 6, IsUCM (upperLayer 6 5) (moduleA38 j) := by
    intro j
    have hUC : IsUnionClosed (moduleA38 j) := by
      intro A hA B hB
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases (Finset.mem_filter.mp hA).2 with hAU | hA5
      · rcases (Finset.mem_filter.mp hB).2 with hBU | hB5
        · exact Or.inl (Finset.union_subset hAU hBU)
        · exact Or.inr (le_trans hB5 (Finset.card_le_card Finset.subset_union_right))
      · exact Or.inr (le_trans hA5 (Finset.card_le_card Finset.subset_union_left))
    have hsub : upperLayer 6 5 ⊆ moduleA38 j := fun B hB => by
      rw [mem_upperLayer_iff] at hB
      rcases hB with rfl | h5
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.empty_subset _)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h5⟩
    exact ⟨⟨⟨∅, hsub (empty_mem_upperLayer 6 5)⟩, fun X hX Y hY => hUC X hX Y (hsub hY)⟩, hUC⟩
  have hcard : ∀ j : Fin 6, (moduleA38 j).card = 38 := by
    intro j
    let U := (Finset.univ : Finset (Fin 6)).erase j
    let P := U.powerset
    let Q := Finset.univ.filter (fun S : Finset (Fin 6) => 5 ≤ S.card)
    have hUc : U.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have heq : moduleA38 j = P ∪ Q := by
      ext S; simp [moduleA38, P, Q, U, Finset.mem_powerset]
    have hP : P.card = 32 := by rw [Finset.card_powerset, hUc]; norm_num
    have hQ : Q.card = 7 := by
      have hQeq : Q = (Finset.univ : Finset (Fin 6)).powersetCard 5 ∪
          (Finset.univ : Finset (Fin 6)).powersetCard 6 := by
        ext S; simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_powersetCard, Finset.subset_univ]
        have hle : S.card ≤ 6 := by simpa using Finset.card_le_univ S
        omega
      have hd : Disjoint ((Finset.univ : Finset (Fin 6)).powersetCard 5)
          ((Finset.univ : Finset (Fin 6)).powersetCard 6) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have := (Finset.mem_powersetCard.mp h1).2
        have := (Finset.mem_powersetCard.mp h2).2; omega
      rw [hQeq, Finset.card_union_of_disjoint hd, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
    have hPQ : P ∩ Q = {U} := by
      ext S
      simp only [Finset.mem_inter, P, Q, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hSU, h5⟩; exact Finset.eq_of_subset_of_card_le hSU (by omega)
      · rintro rfl; exact ⟨Finset.Subset.rfl, by omega⟩
    have hinc := Finset.card_union_add_card_inter P Q
    rw [heq]
    rw [hP, hQ, hPQ, Finset.card_singleton] at hinc
    omega
  have htot : ∑ j : Fin 6, (moduleA38 j).card = 228 := by simp [hcard]
  have hfreq_one : ∀ j i : Fin 6, elementFreq (moduleA38 j) i = if i = j then 6 else 21 := by
    intro j i
    let U := (Finset.univ : Finset (Fin 6)).erase j
    let Pi := U.powerset.filter (fun S => i ∈ S)
    let Qi := Finset.univ.filter (fun S : Finset (Fin 6) => 5 ≤ S.card ∧ i ∈ S)
    have hUc : U.card = 5 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have heq : (moduleA38 j).filter (fun S => i ∈ S) = Pi ∪ Qi := by
      ext S; simp only [moduleA38, Pi, Qi, U, Finset.mem_filter, Finset.mem_union,
        Finset.mem_powerset, Finset.mem_univ, true_and]; tauto
    have hQi : Qi.card = 6 := by
      let Ui := (Finset.univ : Finset (Fin 6)).erase i
      have hbij : Qi.card = (Ui.powersetCard 4 ∪ Ui.powersetCard 5).card := by
        refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
        · intro S hS
          obtain ⟨h5, hiS⟩ := (Finset.mem_filter.mp hS).2
          have hle : S.card ≤ 6 := by simpa using Finset.card_le_univ S
          have hsub : S.erase i ⊆ Ui := fun x hx =>
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩
          have hc := Finset.card_erase_of_mem hiS
          simp only [Finset.mem_union, Finset.mem_powersetCard]
          by_cases h5e : S.card = 5
          · left; exact ⟨hsub, by omega⟩
          · right; exact ⟨hsub, by omega⟩
        · intro S₁ hS₁ S₂ hS₂ h
          rw [← Finset.insert_erase (Finset.mem_filter.mp hS₁).2.2,
            ← Finset.insert_erase (Finset.mem_filter.mp hS₂).2.2, h]
        · intro V hV
          simp only [Finset.mem_union, Finset.mem_powersetCard] at hV
          have hsub : V ⊆ Ui := by rcases hV with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
          have hiV : i ∉ V := fun h => (Finset.notMem_erase i Finset.univ) (hsub h)
          have hV4 : 4 ≤ V.card := by rcases hV with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
          refine ⟨insert i V, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
            Finset.mem_insert_self _ _⟩, Finset.erase_insert hiV⟩
          rw [Finset.card_insert_of_notMem hiV]; omega
      have hd : Disjoint (Ui.powersetCard 4) (Ui.powersetCard 5) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        have := (Finset.mem_powersetCard.mp h1).2
        have := (Finset.mem_powersetCard.mp h2).2; omega
      rw [hbij, Finset.card_union_of_disjoint hd, Finset.card_powersetCard,
        Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]; decide
    unfold elementFreq
    rw [heq]
    by_cases hio : i = j
    · subst hio
      simp only [↓reduceIte]
      have hPi0 : Pi = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro S hS
        exact (Finset.notMem_erase i Finset.univ)
          (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hS).2)
      rw [hPi0, Finset.empty_union, hQi]
    · simp only [hio, ↓reduceIte]
      have hiU : i ∈ U := Finset.mem_erase.mpr ⟨hio, Finset.mem_univ i⟩
      have hPi : Pi.card = 16 := by rw [card_powerset_filter_mem U hiU, hUc]; norm_num
      have hPQi : Pi ∩ Qi = {U} := by
        ext S
        simp only [Finset.mem_inter, Pi, Qi, Finset.mem_filter, Finset.mem_powerset,
          Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hSU, _⟩, h5, _⟩; exact Finset.eq_of_subset_of_card_le hSU (by omega)
        · rintro rfl; exact ⟨⟨Finset.Subset.rfl, hiU⟩, by omega, hiU⟩
      have hinc := Finset.card_union_add_card_inter Pi Qi
      rw [hPi, hQi, hPQi, Finset.card_singleton] at hinc
      omega
  have hdeg : ∀ i : Fin 6, ∑ j : Fin 6, elementFreq (moduleA38 j) i = 111 := by
    intro i
    simp_rw [hfreq_one]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hconst : ∀ j ∈ (Finset.univ : Finset (Fin 6)).erase i,
        (if i = j then 6 else 21) = 21 := by
      intro j hj
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp [hne]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    decide
  have hub : UCMUpperBound (upperLayer 6 5) (37 / 76) := by
    refine ucmUpperBound_of_farkas (Finset.univ : Finset (Fin 6)) moduleA38 (fun _ => 1)
      (fun j _ _ => hucm j) ⟨0, Finset.mem_univ _, by omega⟩ fun i => ?_
    simp only [Nat.cast_one, one_mul, ← Nat.cast_sum, hdeg i, htot]
    norm_num
  have hnot : ¬ IsFC (upperLayer 6 5) :=
    not_isFC_of_farkas_ucm (Finset.univ : Finset (Fin 6)) (upperLayer_isUnionClosed 6 5)
      moduleA38 (fun _ => 1) (fun j _ _ => hucm j) fun i => by
        simp only [one_mul, hdeg i, htot]; omega
  exact ⟨fun j => ⟨hucm j, hcard j⟩, htot, hdeg, hub, hnot⟩

end FranklUnionClosed
