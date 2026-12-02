/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FranklUnionClosed

import Mathlib.Tactic

/-!
# Sanity Receipts (`FranklUnionClosed.Sanity`)

Named theorems only (zero `example`), zero `sorry`, zero `native_decide`, standard
axioms only (`propext`, `Classical.choice`, `Quot.sound`).

1. **Non-vacuity witnesses:** A named theorem whose type is definitionally the
   canonical non-vacuity proposition `∃ b₁, …, ∃ bₙ, True` for every binder-bearing
   theorem in `Challenge.lean` (56 binder-bearing theorems, including unfolded
   project-local universal heads `IsFC`, `IsUnionClosed`, `UCMUpperBound`, and
   `UCMPlusUpperBound`).
2. **Affirmative & negative definition tests:** Both a positive (affirmative) and a
   negative (`¬ …` / `≠`) named theorem referencing every one of the 76 public
   definitions in `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace FranklUnionClosed.Sanity

open FranklUnionClosed
open scoped BigOperators

/-! ## Private Witness Helpers -/

private theorem k8Graph3K2_edges_card_2 : ∀ e ∈ k8Graph3K2, e.card = 2 := by
  intro e he
  simp only [k8Graph3K2, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> decide

private theorem k8SixSets_3K2_card_25 : (k8SixSets k8Graph3K2).card = 25 := by
  let all6 : Finset (Finset (Fin 8)) := (Finset.univ : Finset (Fin 8)).powersetCard 6
  let miss : Finset (Finset (Fin 8)) := k8Graph3K2.image compl
  have heq : k8SixSets k8Graph3K2 = all6 \ miss := by
    ext S
    simp only [k8SixSets, all6, miss, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨hS6, hnot⟩
      exact ⟨hS6, fun ⟨e, he, hce⟩ => hnot (by rw [← hce, compl_compl]; exact he)⟩
    · rintro ⟨hS6, hnot⟩
      exact ⟨hS6, fun hSc => hnot ⟨Sᶜ, hSc, compl_compl S⟩⟩
  have hsub : miss ⊆ all6 := by
    intro S hS
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hS
    have he2 : e.card = 2 := k8Graph3K2_edges_card_2 e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, he2]⟩
  have hall6 : all6.card = 28 := by
    dsimp only [all6]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
  have hmiss : miss.card = 3 := by
    dsimp only [miss]
    rw [Finset.card_image_of_injective _ compl_injective]; decide
  rw [heq, Finset.card_sdiff_of_subset hsub, hall6, hmiss]

private theorem ucm3_hc0 (A : Finset (Finset (Fin 3))) (hA : IsUCM (baseMin 3) A) :
    (4 / 9 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum (uniformWeight 3) A := by
  have h49 := (ucm3_complete_spectrum A hA).1
  have hq : (4 : ℚ) * (A.card : ℚ) ≤ 3 * ∑ S ∈ A, (S.card : ℚ) := by
    have : ((4 * A.card : ℕ) : ℚ) ≤ ((3 * ∑ S ∈ A, S.card : ℕ) : ℚ) := by exact_mod_cast h49
    simpa [Nat.cast_sum] using this
  rw [weightedFreqSum_uniformWeight]; linarith

private theorem ucm3_hcPlus (A : Finset (Finset (Fin 3))) (hA : IsUCMPlus (baseMin 3) A) :
    (4 / 7 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum (uniformWeight 3) A := by
  have h47 := (ucm3_complete_spectrum A hA.1).2.1 hA.2
  have hq : (12 : ℚ) * (A.card : ℚ) ≤ 7 * ∑ S ∈ A, (S.card : ℚ) := by
    have : ((12 * A.card : ℕ) : ℚ) ≤ ((7 * ∑ S ∈ A, S.card : ℕ) : ℚ) := by exact_mod_cast h47
    simpa [Nat.cast_sum] using this
  rw [weightedFreqSum_uniformWeight]; linarith

/-! ## 1. Non-Vacuity Witnesses (56 Binder-Bearing Theorems in `Challenge.lean`) -/

theorem frankl_three_formulations_equiv_nonvacuous :
    ∃ (α : Type) (_ : DecidableEq α), True :=
  ⟨Fin 1, inferInstance, trivial⟩

theorem weightedAvg_ge_half_implies_frankl_nonvacuous :
    ∃ (k : ℕ) (w : Fin k → ℚ) (_ : IsWeightSimplex w) (A : Finset (Finset (Fin k)))
      (_ : (1 / 2 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum w A), True :=
  ⟨2, uniformWeight 2, isWeightSimplex_uniformWeight (by omega), Finset.univ,
    by rw [weightedFreqSum_powerset_univ (isWeightSimplex_uniformWeight (by omega))], trivial⟩

theorem isFC_of_ucmLowerBound_half_nonvacuous :
    ∃ (k : ℕ) (B : Finset (Finset (Fin k))) (_ : UCMLowerBound B (1 / 2))
      (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsFCExtension B F) (_ : ∃ X ∈ F, X.Nonempty), True :=
  ⟨2, baseMin 2, minima_spectrum_k2_to_k8.1.1.1, PUnit, inferInstance, Finset.univ,
    ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩,
    ⟨Finset.univ, Finset.mem_univ _, ⟨Sum.inl 0, Finset.mem_univ _⟩⟩, trivial⟩

theorem isFC_of_modLowerBound_half_nonvacuous :
    ∃ (k : ℕ) (B : Finset (Finset (Fin k))) (_ : ModLowerBound B (1 / 2))
      (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsFCExtension B F) (_ : ∃ X ∈ F, X.Nonempty), True :=
  ⟨2, upperLayer 2 2, upperLayer_modLowerBound_half (k := 2) (r := 2) (by omega) (by omega),
    PUnit, inferInstance, Finset.univ,
    ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩,
    ⟨Finset.univ, Finset.mem_univ _, ⟨Sum.inl 0, Finset.mem_univ _⟩⟩, trivial⟩

theorem not_isFC_of_farkas_ucm_nonvacuous :
    ∃ (k : ℕ) (ι : Type) (s : Finset ι) (B : Finset (Finset (Fin k)))
      (_ : IsUnionClosed B) (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
      (_ : ∀ r ∈ s, lam r ≠ 0 → IsUCM B (M r))
      (_ : ∀ i : Fin k, 2 * ∑ r ∈ s, lam r * elementFreq (M r) i < ∑ r ∈ s, lam r * (M r).card),
      True :=
  ⟨6, Fin 6, Finset.univ, upperLayer 6 5, upperLayer_isUnionClosed 6 5, moduleA38, fun _ => 1,
    fun r _ _ => (k6_coatoms_not_isFC.1 r).1,
    fun i => by
      simp only [one_mul]
      rw [k6_coatoms_not_isFC.2.2.1 i, k6_coatoms_not_isFC.2.1]
      decide,
    trivial⟩

theorem isFC_permFamily_iff_nonvacuous :
    ∃ (k : ℕ) (σ : Equiv.Perm (Fin k)) (B : Finset (Finset (Fin k))), True :=
  ⟨2, Equiv.refl _, baseMin 2, trivial⟩

theorem isFC_insert_empty_iff_nonvacuous :
    ∃ (k : ℕ) (B : Finset (Finset (Fin k))), True :=
  ⟨2, baseMin 2, trivial⟩

theorem isFC_iff_of_generated_nonvacuous :
    ∃ (k : ℕ) (B_raw B : Finset (Finset (Fin k))) (_ : B_raw ⊆ B)
      (_ : ∀ (F : Finset (Finset (Fin k))), IsUnionClosed F → ∅ ∈ F → B_raw ⊆ F → B ⊆ F), True :=
  ⟨2, baseMin 2, baseMin 2, Finset.Subset.rfl, fun _ _ _ h => h, trivial⟩

theorem sum_excess_nonneg_of_picardFlow_nonvacuous :
    ∃ (k : ℕ) (B : Finset (Finset (Fin k)))
      (e : Finset (Fin k) → ℚ) (f : Finset (Fin k) → Finset (Fin k) → ℚ)
      (_ : ∀ S T, 0 ≤ f S T)
      (_ : ∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A)
      (_ : ∀ S, 0 ≤ e S + (∑ T, f S T) - (∑ T, f T S))
      (A : Finset (Finset (Fin k))) (_ : IsMod B A), True :=
  ⟨1, baseMin 1, fun _ => 0, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
    fun _ => by simp, Finset.univ, isMod_univ (baseMin 1), trivial⟩

theorem modLowerBound_of_picardFlow_nonvacuous :
    ∃ (k : ℕ) (B : Finset (Finset (Fin k)))
      (w : Fin k → ℚ) (_ : IsWeightSimplex w) (τ : ℚ)
      (f : Finset (Fin k) → Finset (Fin k) → ℚ)
      (_ : ∀ S T, 0 ≤ f S T)
      (_ : ∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A)
      (_ : ∀ S, 0 ≤ (setWeight w S - τ) + (∑ T, f S T) - (∑ T, f T S)), True :=
  ⟨1, baseMin 1, uniformWeight 1, isWeightSimplex_uniformWeight (by omega), 0, fun _ _ => 0,
    fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
    fun S => by
      simp only [sub_zero, Finset.sum_const_zero, add_zero]
      unfold setWeight
      exact Finset.sum_nonneg fun i _ => (isWeightSimplex_uniformWeight (k := 1) (by omega)).1 i,
    trivial⟩

theorem upperLayer_picard_dichotomy_nonvacuous :
    ∃ (k r : ℕ) (_ : 2 ≤ k) (_ : 1 ≤ r) (_ : r ≤ k), True :=
  ⟨2, 1, le_rfl, le_rfl, by omega, trivial⟩

theorem upperLayer_isFC_nonvacuous :
    ∃ (k r : ℕ) (_ : 2 ≤ k) (_ : r ≤ k / 2 + 1)
      (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsFCExtension (upperLayer k r) F) (_ : ∃ X ∈ F, X.Nonempty), True :=
  ⟨2, 2, le_rfl, by decide, PUnit, inferInstance, Finset.univ,
    ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩,
    ⟨Finset.univ, Finset.mem_univ _, ⟨Sum.inl 0, Finset.mem_univ _⟩⟩, trivial⟩

theorem picard_fc_of_contains_middle_layer_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (B : Finset (Finset (Fin k)))
      (_ : IsUnionClosed B) (_ : ∅ ∈ B)
      (_ : ∀ S : Finset (Fin k), S.card = k / 2 + 1 → S ∈ B), True :=
  ⟨2, le_rfl, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    fun _ _ => Finset.mem_univ _, trivial⟩

theorem star3_card_nonvacuous : ∃ (d : ℕ), True :=
  ⟨3, trivial⟩

theorem star3Closure_isUnionClosed_nonvacuous :
    ∃ (d : ℕ) (A : Finset (Fin (d + 1))) (_ : A ∈ star3Closure d)
      (B : Finset (Fin (d + 1))) (_ : B ∈ star3Closure d), True :=
  ⟨3, ∅, Finset.mem_insert_self _ _, ∅, Finset.mem_insert_self _ _, trivial⟩

theorem star3Closure_generated_nonvacuous :
    ∃ (d : ℕ) (F : Finset (Finset (Fin (d + 1))))
      (_ : IsUnionClosed F) (_ : ∅ ∈ F) (_ : star3 d ⊆ F), True :=
  ⟨3, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    Finset.subset_univ _, trivial⟩

theorem cStar_lt_half_nonvacuous : ∃ (d : ℕ) (_ : 3 ≤ d), True :=
  ⟨3, le_rfl, trivial⟩

theorem star3_hasExactModValue_nonvacuous : ∃ (d : ℕ) (_ : 3 ≤ d), True :=
  ⟨3, le_rfl, trivial⟩

theorem fcMod_3_quadratic_separation_nonvacuous : ∃ (k : ℕ) (_ : 3 ≤ k), True :=
  ⟨4, by decide, trivial⟩

theorem b7Closure_isUnionClosed_nonvacuous :
    ∃ (A : Finset (Fin 5)) (_ : A ∈ b7Closure) (B : Finset (Fin 5)) (_ : B ∈ b7Closure), True :=
  ⟨∅, Finset.mem_insert_self _ _, ∅, Finset.mem_insert_self _ _, trivial⟩

theorem b7Closure_generated_nonvacuous :
    ∃ (F : Finset (Finset (Fin 5))) (_ : IsUnionClosed F) (_ : ∅ ∈ F) (_ : b7Triples ⊆ F), True :=
  ⟨Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    Finset.subset_univ _, trivial⟩

theorem eight_triples_fin5_modLowerBound_half_nonvacuous :
    ∃ (T B : Finset (Finset (Fin 5))) (_ : ∀ S ∈ T, S.card = 3)
      (_ : T.card = 8) (_ : T ⊆ B) (_ : IsUnionClosed B), True := by
  let ex2 : Finset (Finset (Fin 5)) := {{0, 1, 2}, {0, 1, 3}}
  let T : Finset (Finset (Fin 5)) := ((Finset.univ : Finset (Fin 5)).powersetCard 3) \ ex2
  have hsub : ex2 ⊆ (Finset.univ : Finset (Fin 5)).powersetCard 3 := by
    intro S hS
    simp only [ex2, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl <;> exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
  have hcard : T.card = 8 := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hex2 : ex2.card = 2 := by decide
    rw [hex2]; decide
  exact ⟨T, Finset.univ, fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp hS).1).2,
    hcard, Finset.subset_univ _, fun _ _ _ _ => Finset.mem_univ _, trivial⟩

theorem fanoClosure_isUnionClosed_nonvacuous :
    ∃ (A : Finset (Fin 7)) (_ : A ∈ fanoClosure) (B : Finset (Fin 7)) (_ : B ∈ fanoClosure), True :=
  ⟨∅, Finset.mem_insert_self _ _, ∅, Finset.mem_insert_self _ _, trivial⟩

theorem fanoClosure_generated_nonvacuous :
    ∃ (F : Finset (Finset (Fin 7))) (_ : IsUnionClosed F) (_ : ∅ ∈ F) (_ : fanoBlocks ⊆ F), True :=
  ⟨Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    Finset.subset_univ _, trivial⟩

theorem fano_isFC_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin 7 ⊕ W)))
      (_ : IsFCExtension fanoBlocks F) (_ : ∃ X ∈ F, X.Nonempty), True :=
  ⟨PUnit, inferInstance, Finset.univ,
    ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩,
    ⟨Finset.univ, Finset.mem_univ _, ⟨Sum.inl 0, Finset.mem_univ _⟩⟩, trivial⟩

theorem ag23Closure_isUnionClosed_nonvacuous :
    ∃ (A : Finset (Fin 9)) (_ : A ∈ ag23Closure) (B : Finset (Fin 9)) (_ : B ∈ ag23Closure), True :=
  have h0 : (∅ : Finset (Fin 9)) ∈ ag23Closure :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only [maskOfFinset, Finset.sum_empty]; decide⟩
  ⟨∅, h0, ∅, h0, trivial⟩

theorem ag23Closure_generated_nonvacuous :
    ∃ (F : Finset (Finset (Fin 9))) (_ : IsUnionClosed F) (_ : ∅ ∈ F) (_ : ag23Blocks ⊆ F), True :=
  ⟨Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    Finset.subset_univ _, trivial⟩

theorem ag23_isFC_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin 9 ⊕ W)))
      (_ : IsFCExtension ag23Blocks F) (_ : ∃ X ∈ F, X.Nonempty), True :=
  ⟨PUnit, inferInstance, Finset.univ,
    ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩,
    ⟨Finset.univ, Finset.mem_univ _, ⟨Sum.inl 0, Finset.mem_univ _⟩⟩, trivial⟩

theorem spanning_base_monotone_nonvacuous :
    ∃ (k : ℕ) (B : Finset (Finset (Fin k)))
      (_ : IsUnionClosed B) (_ : ∅ ∈ B) (_ : familyUniverse B = Finset.univ), True :=
  ⟨2, baseMin 2, by unfold IsUnionClosed; decide, Finset.mem_insert_self _ _, by decide, trivial⟩

theorem baseMin_hasExactModValue_nonvacuous : ∃ (k : ℕ) (_ : 2 ≤ k), True :=
  ⟨2, le_rfl, trivial⟩

theorem baseMin_unique_mod_minimizer_nonvacuous :
    ∃ (k : ℕ) (_ : 3 ≤ k) (B : Finset (Finset (Fin k)))
      (_ : IsUnionClosed B) (_ : ∅ ∈ B) (_ : familyUniverse B = Finset.univ)
      (_ : B ≠ baseMin k), True :=
  ⟨3, le_rfl, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    by
      ext i
      rw [mem_familyUniverse_iff]
      exact ⟨fun _ => Finset.mem_univ i, fun hi => ⟨Finset.univ, Finset.mem_univ _, hi⟩⟩,
    fun h => by
      have hc := congrArg Finset.card h
      have h1 : (Finset.univ : Finset (Finset (Fin 3))).card = 8 := by decide
      have h2 : (baseMin 3).card = 2 := by decide
      omega,
    trivial⟩

theorem k2_spanning_base_mod_tie_nonvacuous :
    ∃ (B : Finset (Finset (Fin 2)))
      (_ : IsUnionClosed B) (_ : ∅ ∈ B) (_ : familyUniverse B = Finset.univ), True :=
  ⟨baseMin 2, by unfold IsUnionClosed; decide, Finset.mem_insert_self _ _, by decide, trivial⟩

theorem baseMin_ucmUpperBound_subcube_nonvacuous :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (_ : 1 ≤ m) (_ : m < k)
      (w : Fin k → ℚ) (_ : IsWeightSimplex w), True :=
  ⟨2, 1, le_rfl, le_rfl, by omega, uniformWeight 2, isWeightSimplex_uniformWeight (by omega), trivial⟩

theorem baseMin_ucmPlusUpperBound_subcube_nonvacuous :
    ∃ (k m : ℕ) (_ : 2 ≤ k) (_ : 1 ≤ m) (_ : m < k)
      (w : Fin k → ℚ) (_ : IsWeightSimplex w), True :=
  ⟨2, 1, le_rfl, le_rfl, by omega, uniformWeight 2, isWeightSimplex_uniformWeight (by omega), trivial⟩

theorem baseMin_ucmPlusUpperBound_full_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (w : Fin k → ℚ) (_ : IsWeightSimplex w), True :=
  ⟨2, le_rfl, uniformWeight 2, isWeightSimplex_uniformWeight (by omega), trivial⟩

theorem k8Closure25_isUnionClosed_nonvacuous :
    ∃ (H : Finset (Finset (Fin 8))) (_ : ∀ e ∈ H, e.card = 2)
      (A : Finset (Fin 8)) (_ : A ∈ k8Closure25 H)
      (B : Finset (Fin 8)) (_ : B ∈ k8Closure25 H), True :=
  ⟨k8Graph3K2, k8Graph3K2_edges_card_2, ∅, Finset.mem_insert_self _ _, ∅, Finset.mem_insert_self _ _, trivial⟩

theorem k8Closure25_generated_nonvacuous :
    ∃ (H : Finset (Finset (Fin 8))) (_ : ∀ e ∈ H, e.card = 2) (_ : H.card = 3)
      (F : Finset (Finset (Fin 8))) (_ : IsUnionClosed F) (_ : ∅ ∈ F) (_ : k8SixSets H ⊆ F), True :=
  ⟨k8Graph3K2, k8Graph3K2_edges_card_2, by decide, Finset.univ, fun _ _ _ _ => Finset.mem_univ _,
    Finset.mem_univ _, Finset.subset_univ _, trivial⟩

theorem k8_three_edge_graph_classification_nonvacuous :
    ∃ (H : Finset (Finset (Fin 8))) (_ : ∀ e ∈ H, e.card = 2) (_ : H.card = 3), True :=
  ⟨k8Graph3K2, k8Graph3K2_edges_card_2, by decide, trivial⟩

theorem k8_all_25_sixSets_not_isFC_nonvacuous :
    ∃ (T : Finset (Finset (Fin 8))) (_ : ∀ S ∈ T, S.card = 6) (_ : T.card = 25), True :=
  ⟨k8SixSets k8Graph3K2,
    fun _ hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2,
    k8SixSets_3K2_card_25, trivial⟩

theorem k9_moduleA293_comparison_nonvacuous : ∃ (shift : Fin 9), True :=
  ⟨0, trivial⟩

theorem pureTrace_isUnionClosed_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsUnionClosed F) (A : Finset W) (_ : A ∈ pureTrace F)
      (B : Finset W) (_ : B ∈ pureTrace F), True :=
  ⟨1, Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _,
    ∅, empty_mem_pureTrace (Finset.mem_univ _),
    ∅, empty_mem_pureTrace (Finset.mem_univ _), trivial⟩

theorem fiber_subset_union_pureTrace_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsUnionClosed F) (Y Z : Finset W)
      (_ : Y ∈ traceFamily F) (_ : Z ∈ pureTrace F), True :=
  ⟨1, Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, ∅, ∅,
    (Finset.mem_filter.mp (empty_mem_pureTrace (Finset.mem_univ _))).1,
    empty_mem_pureTrace (Finset.mem_univ _), trivial⟩

theorem fiberCard_mono_on_pureTrace_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsUnionClosed F) (Y₁ Y₂ : Finset W)
      (_ : Y₁ ∈ pureTrace F) (_ : Y₂ ∈ pureTrace F) (_ : Y₁ ⊆ Y₂), True :=
  ⟨1, Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, ∅, ∅,
    empty_mem_pureTrace (Finset.mem_univ _), empty_mem_pureTrace (Finset.mem_univ _),
    Finset.Subset.rfl, trivial⟩

theorem superlevel_isUpset_and_isUnionClosed_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsUnionClosed F) (t : ℕ), True :=
  ⟨1, Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, 1, trivial⟩

theorem pureTrace_upset_layer_cake_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin k ⊕ W)))
      (_ : IsUnionClosed F) (S_W : Finset W) (v : W → ℚ) (_ : ∀ w ∈ S_W, 0 ≤ v w)
      (_ : ∀ U : Finset (Finset W), U.Nonempty → IsUpset (pureTrace F) U →
        (1 / 2 : ℚ) * (U.card : ℚ) ≤ ∑ w ∈ S_W, v w * (elementFreq U w : ℚ)), True := by
  refine ⟨1, Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _,
    {0}, fun _ => 1, fun _ _ => zero_le_one, ?_, trivial⟩
  intro U _ hUp
  have hpt : pureTrace (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) =
      (Finset.univ : Finset (Fin 1)).powerset := by
    ext Y
    rw [mem_pureTrace_iff, Finset.mem_powerset]
    exact ⟨fun _ => Finset.subset_univ Y, fun _ => Finset.mem_univ _⟩
  rw [hpt] at hUp
  have h := upset_frankl_boolean_cube (Finset.univ : Finset (Fin 1)) (Finset.mem_univ 0) hUp
  simp only [Finset.sum_singleton, one_mul]
  have hq : (U.card : ℚ) ≤ 2 * (elementFreq U 0 : ℚ) := by exact_mod_cast h
  linarith

theorem upset_frankl_boolean_cube_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (W0 : Finset W) (y : W) (_ : y ∈ W0)
      (U : Finset (Finset W)) (_ : IsUpset W0.powerset U), True :=
  ⟨Fin 1, inferInstance, Finset.univ, 0, Finset.mem_univ 0, Finset.univ.powerset,
    ⟨Finset.Subset.rfl, fun _ _ _ hZ _ => hZ⟩, trivial⟩

theorem upset_frankl_of_singleton_mem_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (G0 : Finset (Finset W)) (_ : IsUnionClosed G0)
      (a : W) (_ : ({a} : Finset W) ∈ G0) (U : Finset (Finset W)) (_ : IsUpset G0 U), True :=
  ⟨Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, 0, Finset.mem_univ _,
    Finset.univ, ⟨Finset.Subset.rfl, fun _ _ _ hZ _ => hZ⟩, trivial⟩

theorem upset_frankl_card_universe_le_four_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (G0 : Finset (Finset W)) (_ : IsUnionClosed G0)
      (_ : ∅ ∈ G0) (_ : 2 ≤ G0.card) (_ : (familyUniverse G0).card ≤ 4), True :=
  ⟨Fin 1, inferInstance, Finset.univ, fun _ _ _ _ => Finset.mem_univ _, Finset.mem_univ _,
    by decide, by decide, trivial⟩

theorem upset_frankl_all_w3_bases_nonvacuous :
    ∃ (G0 : Finset (Finset (Fin 3))) (_ : IsUnionClosed G0) (_ : ∅ ∈ G0) (_ : 2 ≤ G0.card), True :=
  ⟨baseMin 3, by unfold IsUnionClosed; decide, Finset.mem_insert_self _ _, by decide, trivial⟩

theorem upset_frankl_all_w4_bases_nonvacuous :
    ∃ (G0 : Finset (Finset (Fin 4))) (_ : IsUnionClosed G0) (_ : ∅ ∈ G0) (_ : 2 ≤ G0.card), True :=
  ⟨baseMin 4,
    fun A hA B hB => by
      simp only [baseMin, Finset.mem_insert, Finset.mem_singleton] at hA hB ⊢
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp,
    Finset.mem_insert_self _ _,
    by
      have hne : (∅ : Finset (Fin 4)) ≠ Finset.univ := by decide
      rw [baseMin, Finset.card_pair hne],
    trivial⟩

theorem two_regime_seesaw_bound_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (B : Finset (Finset (Fin k)))
      (F : Finset (Finset (Fin k ⊕ W))) (_ : IsFCExtension B F)
      (w : Fin k → ℚ) (c0 cPlus : ℚ)
      (_ : ∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A)
      (_ : ∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A), True :=
  ⟨3, Fin 3, inferInstance, baseMin 3, witnessF19, witnessF19_certified.1,
    uniformWeight 3, 4 / 9, 4 / 7, ucm3_hc0, ucm3_hcPlus, trivial⟩

theorem two_regime_seesaw_M0_lower_nonvacuous :
    ∃ (k : ℕ) (W : Type) (_ : DecidableEq W) (B : Finset (Finset (Fin k)))
      (F : Finset (Finset (Fin k ⊕ W))) (_ : IsFCExtension B F)
      (w : Fin k → ℚ) (_ : IsWeightSimplex w) (c0 cPlus : ℚ)
      (_ : ∀ A, IsUCM B A → c0 * (A.card : ℚ) ≤ weightedFreqSum w A)
      (_ : ∀ A, IsUCMPlus B A → cPlus * (A.card : ℚ) ≤ weightedFreqSum w A)
      (_ : ∀ i : Fin k, 2 * elementFreq F (Sum.inl i) < F.card), True :=
  ⟨3, Fin 3, inferInstance, baseMin 3, witnessF19, witnessF19_certified.1,
    uniformWeight 3, isWeightSimplex_uniformWeight (by omega), 4 / 9, 4 / 7,
    ucm3_hc0, ucm3_hcPlus,
    fun i => by rw [witnessF19_certified.2.1, witnessF19_certified.2.2.1 i]; decide, trivial⟩

theorem ucm3_complete_spectrum_nonvacuous :
    ∃ (A : Finset (Finset (Fin 3))) (_ : IsUCM (baseMin 3) A), True :=
  ⟨Finset.univ, isUCM_univ (baseMin 3), trivial⟩

theorem k3_seesaw_constant_fraction_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin 3 ⊕ W)))
      (_ : IsFCExtension (baseMin 3) F)
      (_ : ∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card), True :=
  ⟨Fin 3, inferInstance, witnessF19, witnessF19_certified.1,
    fun i => by rw [witnessF19_certified.2.1, witnessF19_certified.2.2.1 i]; decide, trivial⟩

theorem pairwise_excess_k3_forces_empty_and_singleton_nonvacuous :
    ∃ (A : Finset (Finset (Fin 3))) (_ : (Finset.univ : Finset (Fin 3)) ∈ A)
      (j1 j2 j3 : Fin 3) (_ : j1 ≠ j2) (_ : j1 ≠ j3) (_ : j2 ≠ j3)
      (_ : twoE3 A j1 + twoE3 A j2 < 0), True :=
  ⟨{∅, {0}, Finset.univ}, by decide, 1, 2, 0, by decide, by decide, by decide, by decide, trivial⟩

theorem all_universe_minimality_19_nonvacuous :
    ∃ (W : Type) (_ : DecidableEq W) (F : Finset (Finset (Fin 3 ⊕ W)))
      (_ : IsFCExtension (baseMin 3) F)
      (_ : ∀ i : Fin 3, 2 * elementFreq F (Sum.inl i) < F.card), True :=
  ⟨Fin 3, inferInstance, witnessF19, witnessF19_certified.1,
    fun i => by rw [witnessF19_certified.2.1, witnessF19_certified.2.2.1 i]; decide, trivial⟩

/-! ## 2. Affirmative & Negative Definition Tests (All 76 `Challenge.lean` Definitions) -/

/-! ### Foundations (`Basic`, 32 definitions) -/

theorem sanity_IsUnionClosed_pos : IsUnionClosed (baseMin 2) := by
  unfold IsUnionClosed; decide
theorem sanity_IsUnionClosed_neg : ¬ IsUnionClosed ({{0}, {1}} : Finset (Finset (Fin 2))) := by
  unfold IsUnionClosed; decide

theorem sanity_elementFreq_pos : elementFreq (baseMin 2) (0 : Fin 2) = 1 := by decide
theorem sanity_elementFreq_neg : elementFreq (baseMin 2) (0 : Fin 2) ≠ 2 := by decide

theorem sanity_familyUniverse_pos : familyUniverse (baseMin 2) = Finset.univ := by decide
theorem sanity_familyUniverse_neg : familyUniverse ({∅} : Finset (Finset (Fin 2))) ≠ Finset.univ := by decide

theorem sanity_SatisfiesFrankl_pos : SatisfiesFrankl (baseMin 2) := by
  exact ⟨0, by decide, by decide⟩
theorem sanity_SatisfiesFrankl_neg : ¬ SatisfiesFrankl ({∅} : Finset (Finset (Fin 2))) := by
  rintro ⟨x, hx, _⟩
  simp [familyUniverse] at hx

theorem sanity_SatisfiesFranklOn_pos : SatisfiesFranklOn (baseMin 2) := ⟨0, by decide⟩
theorem sanity_SatisfiesFranklOn_neg : ¬ SatisfiesFranklOn ({∅} : Finset (Finset (Fin 2))) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> exact absurd hi (by decide)

theorem sanity_baseMin_pos : (baseMin 2).card = 2 := by decide
theorem sanity_baseMin_neg : (baseMin 2).card ≠ 3 := by decide

theorem sanity_IsMod_pos : IsMod (baseMin 2) (Finset.univ : Finset (Finset (Fin 2))) := isMod_univ _
theorem sanity_IsMod_neg : ¬ IsMod (baseMin 2) ({∅} : Finset (Finset (Fin 2))) := by
  rintro ⟨_, hcl⟩
  have h := hcl ∅ (by decide) Finset.univ (by decide)
  exact absurd h (by decide)

theorem sanity_IsUCM_pos : IsUCM (baseMin 2) (Finset.univ : Finset (Finset (Fin 2))) := isUCM_univ _
theorem sanity_IsUCM_neg : ¬ IsUCM (baseMin 2) ({{0}, {1}} : Finset (Finset (Fin 2))) := by
  rintro ⟨_, huc⟩
  have h := huc {0} (by decide) {1} (by decide)
  exact absurd h (by decide)

theorem sanity_IsUCMPlus_pos :
    IsUCMPlus (baseMin 2) ((Finset.univ : Finset (Finset (Fin 2))).erase ∅) := by
  refine ⟨⟨⟨⟨Finset.univ, by decide⟩, fun X hX _ _ => ?_⟩, fun A hA _ _ => ?_⟩, Finset.notMem_erase _ _⟩
  · have hX0 : X ≠ ∅ := (Finset.mem_erase.mp hX).1
    exact Finset.mem_erase.mpr ⟨fun h => hX0 (Finset.union_eq_empty.mp h).1, Finset.mem_univ _⟩
  · have hA0 : A ≠ ∅ := (Finset.mem_erase.mp hA).1
    exact Finset.mem_erase.mpr ⟨fun h => hA0 (Finset.union_eq_empty.mp h).1, Finset.mem_univ _⟩
theorem sanity_IsUCMPlus_neg : ¬ IsUCMPlus (baseMin 2) (Finset.univ : Finset (Finset (Fin 2))) := by
  rintro ⟨_, h0⟩
  exact h0 (Finset.mem_univ _)

theorem sanity_IsWeightSimplex_pos : IsWeightSimplex (uniformWeight 2) :=
  isWeightSimplex_uniformWeight (by omega)
theorem sanity_IsWeightSimplex_neg : ¬ IsWeightSimplex (fun _ : Fin 2 => (0 : ℚ)) := by
  rintro ⟨_, hsum⟩
  simp at hsum

theorem sanity_setWeight_pos : setWeight (uniformWeight 2) ({0} : Finset (Fin 2)) = 1 / 2 := by
  rw [setWeight_uniformWeight]; norm_num
theorem sanity_setWeight_neg : setWeight (uniformWeight 2) ({0} : Finset (Fin 2)) ≠ 1 := by
  rw [setWeight_uniformWeight]; norm_num

theorem sanity_weightedFreqSum_pos : weightedFreqSum (uniformWeight 2) (baseMin 2) = 1 := by
  have hne : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  rw [weightedFreqSum_uniformWeight, baseMin, Finset.sum_pair hne]
  simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin]
  norm_num
theorem sanity_weightedFreqSum_neg : weightedFreqSum (uniformWeight 2) (baseMin 2) ≠ 0 := by
  rw [sanity_weightedFreqSum_pos]; norm_num

theorem sanity_ModLowerBound_pos : ModLowerBound (upperLayer 2 2) (1 / 2) :=
  upperLayer_modLowerBound_half (k := 2) (r := 2) (by omega) (by omega)
theorem sanity_ModLowerBound_neg : ¬ ModLowerBound fanoClosure (1 / 2) :=
  steiner_sts7_vs_sts9_phase_transition.2.1

theorem sanity_ModUpperBound_pos : ModUpperBound fanoClosure (60 / 121) :=
  fano_hasExactModValue.2
theorem sanity_ModUpperBound_neg : ¬ ModUpperBound (upperLayer 2 2) (1 / 4) := by
  intro hub
  have hle := modLowerBound_le_upperBound
    (upperLayer_modLowerBound_half (k := 2) (r := 2) (by omega) (by omega)) hub
  norm_num at hle

theorem sanity_HasExactModValue_pos : HasExactModValue fanoClosure (60 / 121) :=
  fano_hasExactModValue
theorem sanity_HasExactModValue_neg : ¬ HasExactModValue fanoClosure (1 / 2) := by
  intro h
  have heq := HasExactModValue.unique fano_hasExactModValue h
  norm_num at heq

theorem sanity_UCMLowerBound_pos : UCMLowerBound (baseMin 2) (1 / 2) :=
  minima_spectrum_k2_to_k8.1.1.1
theorem sanity_UCMLowerBound_neg : ¬ UCMLowerBound (baseMin 3) (1 / 2) := by
  intro hlo
  have hle := ucmLowerBound_le_upperBound hlo minima_spectrum_k2_to_k8.2.1.1.2
  norm_num at hle

theorem sanity_UCMUpperBound_pos : UCMUpperBound (baseMin 3) (4 / 9) :=
  minima_spectrum_k2_to_k8.2.1.1.2
theorem sanity_UCMUpperBound_neg : ¬ UCMUpperBound (baseMin 2) (1 / 4) := by
  intro hub
  have hle := ucmLowerBound_le_upperBound minima_spectrum_k2_to_k8.1.1.1 hub
  norm_num at hle

theorem sanity_HasExactUCMValue_pos : HasExactUCMValue (baseMin 3) (4 / 9) :=
  minima_spectrum_k2_to_k8.2.1.1
theorem sanity_HasExactUCMValue_neg : ¬ HasExactUCMValue (baseMin 3) (1 / 2) := by
  intro h
  have heq := HasExactUCMValue.unique minima_spectrum_k2_to_k8.2.1.1 h
  norm_num at heq

theorem sanity_UCMPlusLowerBound_pos : UCMPlusLowerBound (baseMin 3) (4 / 7) :=
  minima_spectrum_k2_to_k8.2.1.2.1
theorem sanity_UCMPlusLowerBound_neg : ¬ UCMPlusLowerBound (baseMin 3) (2 / 3) := by
  intro hlo
  have hle := ucmPlusLowerBound_le_upperBound hlo minima_spectrum_k2_to_k8.2.1.2.2
  norm_num at hle

theorem sanity_UCMPlusUpperBound_pos : UCMPlusUpperBound (baseMin 3) (4 / 7) :=
  minima_spectrum_k2_to_k8.2.1.2.2
theorem sanity_UCMPlusUpperBound_neg : ¬ UCMPlusUpperBound (baseMin 3) (1 / 2) := by
  intro hub
  have hle := ucmPlusLowerBound_le_upperBound minima_spectrum_k2_to_k8.2.1.2.1 hub
  norm_num at hle

theorem sanity_HasExactUCMPlusValue_pos : HasExactUCMPlusValue (baseMin 3) (4 / 7) :=
  minima_spectrum_k2_to_k8.2.1.2
theorem sanity_HasExactUCMPlusValue_neg : ¬ HasExactUCMPlusValue (baseMin 3) (1 / 2) := by
  intro h
  have heq := HasExactUCMPlusValue.unique minima_spectrum_k2_to_k8.2.1.2 h
  norm_num at heq

theorem sanity_embedLeft_pos :
    Sum.inl (0 : Fin 2) ∈ embedLeft (W := Fin 1) ({0} : Finset (Fin 2)) :=
  (mem_embedLeft_inl _ _).mpr (Finset.mem_singleton_self _)
theorem sanity_embedLeft_neg :
    ¬ (Sum.inr (0 : Fin 1) ∈ embedLeft (W := Fin 1) ({0} : Finset (Fin 2))) :=
  not_mem_embedLeft_inr _ _

theorem sanity_leftPart_pos :
    leftPart ({Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 1)} : Finset (Fin 2 ⊕ Fin 1)) = {0} := by decide
theorem sanity_leftPart_neg :
    leftPart ({Sum.inr (0 : Fin 1)} : Finset (Fin 2 ⊕ Fin 1)) ≠ {0} := by decide

theorem sanity_rightPart_pos :
    rightPart ({Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 1)} : Finset (Fin 2 ⊕ Fin 1)) = {0} := by decide
theorem sanity_rightPart_neg :
    rightPart ({Sum.inl (0 : Fin 2)} : Finset (Fin 2 ⊕ Fin 1)) ≠ {0} := by decide

theorem sanity_traceFamily_pos :
    (∅ : Finset (Fin 1)) ∈ traceFamily (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) := by decide
theorem sanity_traceFamily_neg :
    traceFamily (∅ : Finset (Finset (Fin 1 ⊕ Fin 1))) ≠ Finset.univ := by decide

theorem sanity_fiber_pos :
    (∅ : Finset (Fin 1)) ∈ fiber (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) ∅ := by decide
theorem sanity_fiber_neg :
    fiber (∅ : Finset (Finset (Fin 1 ⊕ Fin 1))) ∅ ≠ Finset.univ := by decide

theorem sanity_IsFCExtension_pos : IsFCExtension (baseMin 3) witnessF19 :=
  witnessF19_certified.1
theorem sanity_IsFCExtension_neg :
    ¬ IsFCExtension (baseMin 2) (∅ : Finset (Finset (Fin 2 ⊕ Fin 1))) := by
  rintro ⟨_, hsub⟩
  exact Finset.notMem_empty _ (hsub ∅ (Finset.mem_insert_self _ _))

theorem sanity_IsFC_pos : IsFC fanoBlocks := fano_isFC
theorem sanity_IsFC_neg : ¬ IsFC (upperLayer 6 5) := k6_coatoms_not_isFC.2.2.2.2

theorem sanity_permSet_pos : permSet (Equiv.refl (Fin 2)) ({0} : Finset (Fin 2)) = {0} := by
  ext x; simp [permSet]
theorem sanity_permSet_neg : permSet (Equiv.refl (Fin 2)) ({0} : Finset (Fin 2)) ≠ {1} := by
  rw [sanity_permSet_pos]; decide

theorem sanity_permFamily_pos : permFamily (Equiv.refl (Fin 2)) (baseMin 2) = baseMin 2 := by
  have hset : ∀ S : Finset (Fin 2), permSet (Equiv.refl (Fin 2)) S = S := fun S => by
    ext x; simp [permSet]
  ext S; simp [permFamily, hset]
theorem sanity_permFamily_neg : permFamily (Equiv.refl (Fin 2)) (baseMin 2) ≠ ∅ := by
  rw [sanity_permFamily_pos]; decide

theorem sanity_finsetOfMask_pos : finsetOfMask 3 5 = ({0, 2} : Finset (Fin 3)) := by decide
theorem sanity_finsetOfMask_neg : finsetOfMask 3 5 ≠ ({0, 1} : Finset (Fin 3)) := by decide

theorem sanity_maskOfFinset_pos : maskOfFinset ({0, 2} : Finset (Fin 3)) = 5 := by decide
theorem sanity_maskOfFinset_neg : maskOfFinset ({0, 2} : Finset (Fin 3)) ≠ 3 := by decide

/-! ### Theorem 1 Definitions (`PicardAndSteiner`, 17 definitions) -/

theorem sanity_upperLayer_pos : (upperLayer 2 2).card = 2 := by decide
theorem sanity_upperLayer_neg : (upperLayer 2 2).card ≠ 3 := by decide

theorem sanity_star3_pos : (star3 3).card = 3 := by rw [star3_card]; decide
theorem sanity_star3_neg : (star3 3).card ≠ 4 := by rw [star3_card]; decide

theorem sanity_star3Closure_pos : (∅ : Finset (Fin 4)) ∈ star3Closure 3 :=
  Finset.mem_insert_self _ _
theorem sanity_star3Closure_neg : ¬ (({0} : Finset (Fin 4)) ∈ star3Closure 3) := by
  simp [star3Closure]

theorem sanity_star3Num_pos : star3Num 3 = 10 := by norm_num [star3Num]
theorem sanity_star3Num_neg : star3Num 3 ≠ 11 := by norm_num [star3Num]

theorem sanity_star3Denom_pos : star3Denom 3 = 21 := by norm_num [star3Denom]
theorem sanity_star3Denom_neg : star3Denom 3 ≠ 20 := by norm_num [star3Denom]

theorem sanity_cStar_pos : cStar 3 = 10 / 21 := by norm_num [cStar, star3Num, star3Denom]
theorem sanity_cStar_neg : cStar 3 ≠ 1 / 2 := by norm_num [cStar, star3Num, star3Denom]

theorem sanity_b7Missing_pos : b7Missing.card = 3 := by decide
theorem sanity_b7Missing_neg : b7Missing.card ≠ 4 := by decide

theorem sanity_b7Triples_pos : b7Triples.card = 7 := b7Triples_card
theorem sanity_b7Triples_neg : b7Triples.card ≠ 8 := by rw [b7Triples_card]; decide

theorem sanity_b7Closure_pos : (∅ : Finset (Fin 5)) ∈ b7Closure := Finset.mem_insert_self _ _
theorem sanity_b7Closure_neg : ¬ (({0, 3, 4} : Finset (Fin 5)) ∈ b7Closure) := by
  simp [b7Closure, b7Missing]

theorem sanity_fanoBlocks_pos : fanoBlocks.card = 7 := fano_basic_counts.1
theorem sanity_fanoBlocks_neg : fanoBlocks.card ≠ 8 := by rw [fano_basic_counts.1]; decide

theorem sanity_fanoHyperovals_pos : fanoHyperovals.card = 7 := fanoHyperovals_card
theorem sanity_fanoHyperovals_neg : fanoHyperovals.card ≠ 6 := by rw [fanoHyperovals_card]; decide

theorem sanity_fanoClosure_pos : fanoClosure.card = 37 := fano_basic_counts.2.1
theorem sanity_fanoClosure_neg : fanoClosure.card ≠ 36 := by rw [fano_basic_counts.2.1]; decide

theorem sanity_fanoCut121_pos : fanoCut121.card = 121 := fano_basic_counts.2.2.2
theorem sanity_fanoCut121_neg : fanoCut121.card ≠ 120 := by rw [fano_basic_counts.2.2.2]; decide

theorem sanity_ag23GensMasks_pos : ag23GensMasks.length = 12 := rfl
theorem sanity_ag23GensMasks_neg : ag23GensMasks.length ≠ 11 := by decide

theorem sanity_ag23Blocks_pos : ag23Blocks.card = 12 := ag23_is_steiner_triple_system.1
theorem sanity_ag23Blocks_neg : ag23Blocks.card ≠ 11 := by
  rw [ag23_is_steiner_triple_system.1]; decide

theorem sanity_ag23MaskInClosure_pos : ag23MaskInClosure 0 = true := by decide
theorem sanity_ag23MaskInClosure_neg : ag23MaskInClosure 1 ≠ true := by decide

theorem sanity_ag23Closure_pos : ag23Closure.card = 197 := ag23_closure_size_197
theorem sanity_ag23Closure_neg : ag23Closure.card ≠ 196 := by rw [ag23_closure_size_197]; decide

/-! ### Theorem 2 Definitions (`MinimaxAndCodim2`, 11 definitions) -/

theorem sanity_cyclicInterval_pos : (cyclicInterval 4 2 0).card = 2 := by decide
theorem sanity_cyclicInterval_neg : (cyclicInterval 4 2 0).card ≠ 3 := by decide

theorem sanity_k8SixSets_pos : (k8SixSets k8Graph3K2).card = 25 := k8SixSets_3K2_card_25
theorem sanity_k8SixSets_neg : (k8SixSets k8Graph3K2).card ≠ 26 := by
  rw [k8SixSets_3K2_card_25]; decide

theorem sanity_k8Closure25_pos : (∅ : Finset (Fin 8)) ∈ k8Closure25 k8Graph3K2 :=
  Finset.mem_insert_self _ _
theorem sanity_k8Closure25_neg : ¬ (({0} : Finset (Fin 8)) ∈ k8Closure25 k8Graph3K2) := by
  simp [k8Closure25]

theorem sanity_k8Graph3K2_pos : k8Graph3K2.card = 3 := by decide
theorem sanity_k8Graph3K2_neg : k8Graph3K2.card ≠ 4 := by decide

theorem sanity_k8GraphP3K2_pos : k8GraphP3K2.card = 3 := by decide
theorem sanity_k8GraphP3K2_neg : k8GraphP3K2.card ≠ 4 := by decide

theorem sanity_k8GraphK13_pos : k8GraphK13.card = 3 := by decide
theorem sanity_k8GraphK13_neg : k8GraphK13.card ≠ 4 := by decide

theorem sanity_k8GraphP4_pos : k8GraphP4.card = 3 := by decide
theorem sanity_k8GraphP4_neg : k8GraphP4.card ≠ 4 := by decide

theorem sanity_k8GraphK3_pos : k8GraphK3.card = 3 := by decide
theorem sanity_k8GraphK3_neg : k8GraphK3.card ≠ 4 := by decide

theorem sanity_moduleA173_pos : (moduleA173 0).card = 173 := (k9_u79_moduleA173_refutation.1 0).2
theorem sanity_moduleA173_neg : (moduleA173 0).card ≠ 172 := by
  rw [(k9_u79_moduleA173_refutation.1 0).2]; decide

theorem sanity_moduleA293_pos : (moduleA293 0).card = 293 := (k9_moduleA293_comparison 0).1
theorem sanity_moduleA293_neg : (moduleA293 0).card ≠ 292 := by
  rw [(k9_moduleA293_comparison 0).1]; decide

theorem sanity_moduleA38_pos : (moduleA38 0).card = 38 := (k6_coatoms_not_isFC.1 0).2
theorem sanity_moduleA38_neg : (moduleA38 0).card ≠ 37 := by
  rw [(k6_coatoms_not_isFC.1 0).2]; decide

/-! ### Theorem 3 Definitions (`CrossFiberSeesaw`, 16 definitions) -/

theorem sanity_pureTrace_pos :
    (∅ : Finset (Fin 1)) ∈ pureTrace (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) :=
  empty_mem_pureTrace (Finset.mem_univ _)
theorem sanity_pureTrace_neg :
    pureTrace (∅ : Finset (Finset (Fin 1 ⊕ Fin 1))) ≠ Finset.univ := by decide

theorem sanity_emptyFreeTrace_pos :
    emptyFreeTrace (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) = ∅ := by decide
theorem sanity_emptyFreeTrace_neg :
    emptyFreeTrace ({Finset.univ} : Finset (Finset (Fin 1 ⊕ Fin 1))) ≠ ∅ := by decide

theorem sanity_M0_pos : M0 (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) = 4 := by decide
theorem sanity_M0_neg : M0 (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) ≠ 0 := by decide

theorem sanity_MPlus_pos : MPlus (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) = 0 := by decide
theorem sanity_MPlus_neg : MPlus ({Finset.univ} : Finset (Finset (Fin 1 ⊕ Fin 1))) ≠ 0 := by decide

theorem sanity_IsUpset_pos : IsUpset (baseMin 2) ({Finset.univ} : Finset (Finset (Fin 2))) := by
  refine ⟨by decide, fun Y hY Z _ hYZ => ?_⟩
  rw [Finset.mem_singleton] at hY ⊢
  subst hY
  exact Finset.Subset.antisymm (Finset.subset_univ Z) hYZ
theorem sanity_IsUpset_neg : ¬ IsUpset (baseMin 2) ({∅} : Finset (Finset (Fin 2))) := by
  rintro ⟨_, hup⟩
  have h := hup ∅ (by decide) Finset.univ (by decide) (Finset.empty_subset _)
  exact absurd h (by decide)

theorem sanity_superlevel_pos :
    (∅ : Finset (Fin 1)) ∈ superlevel (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) 1 := by decide
theorem sanity_superlevel_neg :
    superlevel (Finset.univ : Finset (Finset (Fin 1 ⊕ Fin 1))) 3 ≠ Finset.univ := by decide

theorem sanity_twoE3_pos : twoE3 (baseMin 3) 0 = 0 := by decide
theorem sanity_twoE3_neg : twoE3 (baseMin 3) 0 ≠ 1 := by decide

theorem sanity_twoS3_pos : twoS3 (baseMin 3) = 0 := by decide
theorem sanity_twoS3_neg : twoS3 (baseMin 3) ≠ -1 := by decide

theorem sanity_familyOfFibers_pos :
    (familyOfFibers [(baseMin 1, (∅ : Finset (Fin 1)))]).card = 2 := by decide
theorem sanity_familyOfFibers_neg :
    (familyOfFibers [(baseMin 1, (∅ : Finset (Fin 1)))]).card ≠ 1 := by decide

theorem sanity_decodeFam3_pos : (decodeFam3 129).card = 2 := by decide
theorem sanity_decodeFam3_neg : (decodeFam3 129).card ≠ 3 := by decide

theorem sanity_witnessF19Spec_pos : witnessF19Spec.length = 5 := rfl
theorem sanity_witnessF19Spec_neg : witnessF19Spec.length ≠ 4 := by decide

theorem sanity_witnessF19_pos : witnessF19.card = 19 := witnessF19_certified.2.1
theorem sanity_witnessF19_neg : witnessF19.card ≠ 18 := by rw [witnessF19_certified.2.1]; decide

theorem sanity_witnessF21Spec_pos : witnessF21Spec.length = 5 := rfl
theorem sanity_witnessF21Spec_neg : witnessF21Spec.length ≠ 4 := by decide

theorem sanity_witnessF21_pos : witnessF21.card = 21 := witnessF21_certified.2.1
theorem sanity_witnessF21_neg : witnessF21.card ≠ 20 := by rw [witnessF21_certified.2.1]; decide

theorem sanity_witnessF29Spec_pos : witnessF29Spec.length = 9 := rfl
theorem sanity_witnessF29Spec_neg : witnessF29Spec.length ≠ 8 := by decide

theorem sanity_witnessF29_pos : witnessF29.card = 29 := witnessF29_certified.2.1
theorem sanity_witnessF29_neg : witnessF29.card ≠ 28 := by rw [witnessF29_certified.2.1]; decide

end FranklUnionClosed.Sanity
