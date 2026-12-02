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
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Logic.Equiv.Basic

import Mathlib.Tactic

/-!
# Frankl's Union-Closed Sets Conjecture: Core Foundations, Cone Hierarchy, & Picard Flow Duality

Provides the core pure-kernel framework for `FranklUnionClosed`:

1. **Union-Closed Families & $\emptyset$-Normalization:** `IsUnionClosed`, `elementFreq`,
   `familyUniverse`, `SatisfiesFrankl`, and the exact logical equivalence of the three
   standard formulations of Frankl's 1979 conjecture (`frankl_three_formulations_equiv`).
2. **Three-Tier Poonen Cone Hierarchy (`charter.md` Prop. 0.1):** `IsMod`, `IsUCM`,
   `IsUCMPlus`, `IsEqMod`, exact inclusions `IsEqMod → IsUCM → IsMod` and
   `IsUCMPlus → IsUCM`, and spanning-base monotonicity (`baseMin_subset_of_spanning`).
3. **Poonen Weights, Rational Averaging, & Exact Minimax Predicates:** `IsWeightSimplex`,
   `weightedFreqSum`, `weightedAvg_ge_half_implies_frankl`, exact rational lower/upper/exact
   threshold predicates (`ModLowerBound`, `ModUpperBound`, `HasExactModValue`, and `UCM`/`UCMPlus`
   analogues), permutation invariance, and Farkas dual upper-bound lemmas.
4. **Frankl-Completeness (`IsFC`), Poonen Sufficiency, & Constructive Coatom Blowup:**
   Unconditional proof over all finite types `W` that `UCMLowerBound B (1/2) → IsFC B`
   (`isFC_of_ucmLowerBound_half`), Picard `FC` soundness (`isFC_of_modLowerBound_half`),
   and constructive Poonen coatom refutation `not_isFC_of_farkas_ucm` turning any integer
   Farkas dual certificate into an explicit finite union-closed extension refuting `IsFC`.
5. **Picard Directed-Closure Flow Duality & `BTree` Sparse Integer Flow Verifier:**
   General rational flow duality (`sum_excess_nonneg_of_picardFlow`, `modLowerBound_of_picardFlow`)
   and a depth-`k` complete binary-tree kernel verifier (`verifySparsePicardFlow`) for fast,
   pure-kernel (`native_decide`-free) verification of sparse integer Picard flow certificates
   up to $k = 9$ (`512` vertices).

Generated and checked by AI systems.
-/

@[expose] public section

namespace FranklUnionClosed

open scoped BigOperators

/-! ## 1. Union-Closed Set Families, Frequencies, & $\emptyset$-Normalization -/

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

theorem mem_familyUniverse_iff {α : Type*} [DecidableEq α] {F : Finset (Finset α)} {x : α} :
    x ∈ familyUniverse F ↔ ∃ A ∈ F, x ∈ A := by
  simp [familyUniverse]

theorem card_filter_add_card_filter_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2

theorem isUnionClosed_insert_empty {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hF : IsUnionClosed F) : IsUnionClosed (insert ∅ F) := by
  intro A hA B hB
  rcases Finset.mem_insert.mp hA with rfl | hA'
  · simpa using hB
  · rcases Finset.mem_insert.mp hB with rfl | hB'
    · simpa using hA
    · exact Finset.mem_insert_of_mem (hF A hA' B hB')

theorem elementFreq_insert_empty {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    elementFreq (insert ∅ F) x = elementFreq F x := by
  unfold elementFreq
  rw [Finset.filter_insert]
  simp

theorem familyUniverse_insert_empty {α : Type*} [DecidableEq α] (F : Finset (Finset α)) :
    familyUniverse (insert ∅ F) = familyUniverse F := by
  ext x
  simp [mem_familyUniverse_iff]

theorem frankl_empty_normalization_iff {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (h0 : ∅ ∉ F) (x : α) :
    F.card < 2 * elementFreq F x ↔ (insert ∅ F).card ≤ 2 * elementFreq (insert ∅ F) x := by
  rw [Finset.card_insert_of_notMem h0, elementFreq_insert_empty]
  omega

/-- Exact logical equivalence of the three formulations of Frankl's 1979 conjecture on any
ground type `α` (`charter.md` §1). -/
theorem frankl_three_formulations_equiv (α : Type*) [DecidableEq α] :
    ((∀ F : Finset (Finset α), IsUnionClosed F → (∃ A ∈ F, A.Nonempty) → SatisfiesFrankl F) ↔
     (∀ F : Finset (Finset α), IsUnionClosed F → ∅ ∈ F → 2 ≤ F.card → SatisfiesFrankl F)) ∧
    ((∀ F : Finset (Finset α), IsUnionClosed F → ∅ ∈ F → 2 ≤ F.card → SatisfiesFrankl F) ↔
     (∀ F : Finset (Finset α), IsUnionClosed F → F.Nonempty → ∅ ∉ F →
        ∃ x ∈ familyUniverse F, F.card < 2 * elementFreq F x)) := by
  constructor
  · constructor
    · intro h1 F hUC h0 hcard
      have hne : ∃ A ∈ F, A.Nonempty := by
        have hlt : 1 < F.card := by omega
        obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hlt
        by_cases hA0 : A = ∅
        · refine ⟨B, hB, Finset.nonempty_iff_ne_empty.mpr ?_⟩
          rintro rfl
          exact hAB hA0
        · exact ⟨A, hA, Finset.nonempty_iff_ne_empty.mpr hA0⟩
      exact h1 F hUC hne
    · intro h2 F hUC ⟨A, hA, hAne⟩
      have hA0 : A ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hAne
      have hUC' : IsUnionClosed (insert ∅ F) := isUnionClosed_insert_empty hUC
      have hcard' : 2 ≤ (insert ∅ F).card := by
        have hsub : ({∅, A} : Finset (Finset α)) ⊆ insert ∅ F := by
          intro X hX
          rcases Finset.mem_insert.mp hX with rfl | hX'
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton.mp hX']
            exact Finset.mem_insert_of_mem hA
        have h2pair : ({∅, A} : Finset (Finset α)).card = 2 :=
          Finset.card_pair (Ne.symm hA0)
        simpa [h2pair] using Finset.card_le_card hsub
      obtain ⟨x, hxU, hxdeg⟩ := h2 (insert ∅ F) hUC' (Finset.mem_insert_self _ _) hcard'
      rw [familyUniverse_insert_empty] at hxU
      rw [elementFreq_insert_empty] at hxdeg
      exact ⟨x, hxU, le_trans (Finset.card_le_card (Finset.subset_insert ∅ F)) hxdeg⟩
  · constructor
    · intro h2 F hUC hFne h0
      have hUC' : IsUnionClosed (insert ∅ F) := isUnionClosed_insert_empty hUC
      have hcard' : 2 ≤ (insert ∅ F).card := by
        rw [Finset.card_insert_of_notMem h0]
        have := Finset.Nonempty.card_pos hFne
        omega
      obtain ⟨x, hxU, hxdeg⟩ := h2 (insert ∅ F) hUC' (Finset.mem_insert_self _ _) hcard'
      rw [familyUniverse_insert_empty] at hxU
      exact ⟨x, hxU, (frankl_empty_normalization_iff h0 x).mpr hxdeg⟩
    · intro h3 F hUC h0 hcard
      let F0 := F.erase ∅
      have hF0_not0 : ∅ ∉ F0 := Finset.notMem_erase ∅ F
      have hF0_ne : F0.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have h1 : F.card = 1 := by
          have := Finset.card_erase_add_one h0
          rw [show F.erase ∅ = ∅ from hemp, Finset.card_empty] at this
          omega
        omega
      have hF0_UC : IsUnionClosed F0 := by
        intro A hA B hB
        have hA' := Finset.mem_erase.mp hA
        have hB' := Finset.mem_erase.mp hB
        refine Finset.mem_erase.mpr ⟨?_, hUC A hA'.2 B hB'.2⟩
        intro hAB0
        exact hA'.1 (Finset.union_eq_empty.mp hAB0).1
      obtain ⟨x, hxU, hxlt⟩ := h3 F0 hF0_UC hF0_ne hF0_not0
      have hins : insert ∅ F0 = F := Finset.insert_erase h0
      rw [← hins]
      refine ⟨x, ?_, (frankl_empty_normalization_iff hF0_not0 x).mp hxlt⟩
      rwa [familyUniverse_insert_empty]

theorem elementFreq_le_card {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) :
    elementFreq F x ≤ F.card :=
  Finset.card_filter_le F (fun A => x ∈ A)

theorem sum_elementFreq_eq_sum_card {k : ℕ} (A : Finset (Finset (Fin k))) :
    ∑ i : Fin k, elementFreq A i = ∑ S ∈ A, S.card := by
  unfold elementFreq
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp

theorem biUnion_subset_mem_of_isUnionClosed {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hUC : IsUnionClosed F) : ∀ T : Finset (Finset α), T ⊆ F → T.Nonempty → T.biUnion id ∈ F := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro _ hne; exact absurd hne Finset.not_nonempty_empty
  | @insert X S hXS ih =>
    intro hsub _
    have hXF : X ∈ F := hsub (Finset.mem_insert_self X S)
    have hSF : S ⊆ F := fun Y hY => hsub (Finset.mem_insert_of_mem hY)
    by_cases hS : S.Nonempty
    · rw [Finset.biUnion_insert, id_eq]
      exact hUC X hXF (S.biUnion id) (ih hSF hS)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simpa using hXF

theorem biUnion_mem_of_isUnionClosed {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hUC : IsUnionClosed F) (hF : F.Nonempty) : F.biUnion id ∈ F :=
  biUnion_subset_mem_of_isUnionClosed hUC F Finset.Subset.rfl hF

theorem univ_mem_of_isUnionClosed_spanning {k : ℕ} {B : Finset (Finset (Fin k))}
    (hUC : IsUnionClosed B) (hB : B.Nonempty) (hspan : familyUniverse B = Finset.univ) :
    Finset.univ ∈ B := by
  have h := biUnion_mem_of_isUnionClosed hUC hB
  change familyUniverse B ∈ B at h
  rwa [hspan] at h

/-! ## 2. Three-Tier Poonen Cone Hierarchy (`Mod`, `UCM`, `UCM_+`, `Eq`) -/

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

/-- `A ∈ Eq(B)`: Poonen's un-errata'd equality cone `A ⊎ B = A` (plus self-union closure). -/
def IsEqMod {k : ℕ} (B A : Finset (Finset (Fin k))) : Prop :=
  IsUCM B A ∧ ∀ Z ∈ A, ∃ X ∈ A, ∃ Y ∈ B, X ∪ Y = Z

theorem IsEqMod.toUCM {k : ℕ} {B A : Finset (Finset (Fin k))} (h : IsEqMod B A) : IsUCM B A :=
  h.1

theorem IsUCM.toMod {k : ℕ} {B A : Finset (Finset (Fin k))} (h : IsUCM B A) : IsMod B A :=
  h.1

theorem IsUCMPlus.toUCM {k : ℕ} {B A : Finset (Finset (Fin k))} (h : IsUCMPlus B A) : IsUCM B A :=
  h.1

theorem IsMod.anti {k : ℕ} {B₁ B₂ A : Finset (Finset (Fin k))} (hsub : B₁ ⊆ B₂)
    (hA : IsMod B₂ A) : IsMod B₁ A :=
  ⟨hA.1, fun X hX Y hY => hA.2 X hX Y (hsub hY)⟩

theorem IsUCM.anti {k : ℕ} {B₁ B₂ A : Finset (Finset (Fin k))} (hsub : B₁ ⊆ B₂)
    (hA : IsUCM B₂ A) : IsUCM B₁ A :=
  ⟨hA.1.anti hsub, hA.2⟩

theorem IsUCMPlus.anti {k : ℕ} {B₁ B₂ A : Finset (Finset (Fin k))} (hsub : B₁ ⊆ B₂)
    (hA : IsUCMPlus B₂ A) : IsUCMPlus B₁ A :=
  ⟨hA.1.anti hsub, hA.2⟩

theorem univ_mem_of_isMod_univ {k : ℕ} {B A : Finset (Finset (Fin k))}
    (huniv : Finset.univ ∈ B) (hA : IsMod B A) : Finset.univ ∈ A := by
  obtain ⟨X, hX⟩ := hA.1
  have hu : X ∪ Finset.univ = Finset.univ := by ext i; simp
  simpa [hu] using hA.2 X hX Finset.univ huniv

theorem baseMin_subset_of_spanning {k : ℕ} {B : Finset (Finset (Fin k))}
    (hUC : IsUnionClosed B) (h0 : ∅ ∈ B) (hspan : familyUniverse B = Finset.univ) :
    baseMin k ⊆ B := by
  intro X hX
  rcases Finset.mem_insert.mp hX with rfl | hX'
  · exact h0
  · rw [Finset.mem_singleton.mp hX']
    exact univ_mem_of_isUnionClosed_spanning hUC ⟨∅, h0⟩ hspan

theorem isMod_baseMin_iff {k : ℕ} (A : Finset (Finset (Fin k))) :
    IsMod (baseMin k) A ↔ Finset.univ ∈ A := by
  constructor
  · intro hA
    exact univ_mem_of_isMod_univ (by simp [baseMin]) hA
  · intro huniv
    refine ⟨⟨Finset.univ, huniv⟩, fun X hX Y hY => ?_⟩
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · simpa using hX
    · rw [Finset.mem_singleton.mp hY']
      have hu : X ∪ Finset.univ = Finset.univ := by ext i; simp
      rwa [hu]

theorem isUCM_baseMin_iff {k : ℕ} (A : Finset (Finset (Fin k))) :
    IsUCM (baseMin k) A ↔ Finset.univ ∈ A ∧ IsUnionClosed A := by
  rw [IsUCM, isMod_baseMin_iff]

theorem isUCMPlus_baseMin_iff {k : ℕ} (A : Finset (Finset (Fin k))) :
    IsUCMPlus (baseMin k) A ↔ Finset.univ ∈ A ∧ IsUnionClosed A ∧ ∅ ∉ A := by
  rw [IsUCMPlus, isUCM_baseMin_iff, and_assoc]

theorem isUCM_univ {k : ℕ} (B : Finset (Finset (Fin k))) :
    IsUCM B (Finset.univ : Finset (Finset (Fin k))) :=
  ⟨⟨⟨∅, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩,
   fun _ _ _ _ => Finset.mem_univ _⟩

theorem isMod_univ {k : ℕ} (B : Finset (Finset (Fin k))) :
    IsMod B (Finset.univ : Finset (Finset (Fin k))) :=
  (isUCM_univ B).toMod

/-! ## 3. Poonen Weights, Rational Averaging, & Exact Minimax Predicates -/

/-- A rational probability weight vector `w ∈ Δ_{k-1}` on `Fin k`. -/
def IsWeightSimplex {k : ℕ} (w : Fin k → ℚ) : Prop :=
  (∀ i : Fin k, 0 ≤ w i) ∧ ∑ i : Fin k, w i = 1

/-- The uniform weight `w_i = 1 / k` on `Fin k`. -/
def uniformWeight (k : ℕ) : Fin k → ℚ :=
  fun _ => 1 / (k : ℚ)

theorem isWeightSimplex_uniformWeight {k : ℕ} (hk : 0 < k) :
    IsWeightSimplex (uniformWeight k) := by
  refine ⟨fun _ => div_nonneg zero_le_one (Nat.cast_nonneg k), ?_⟩
  simp only [uniformWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  field_simp [hk0]

/-- Weight of a subset `S ⊆ Fin k` under weight vector `w`. -/
def setWeight {k : ℕ} (w : Fin k → ℚ) (S : Finset (Fin k)) : ℚ :=
  ∑ i ∈ S, w i

/-- Total weighted element frequency `∑_i w_i * d_A(i)`. -/
def weightedFreqSum {k : ℕ} (w : Fin k → ℚ) (A : Finset (Finset (Fin k))) : ℚ :=
  ∑ i : Fin k, w i * (elementFreq A i : ℚ)

theorem weightedFreqSum_eq_sum_setWeight {k : ℕ} (w : Fin k → ℚ)
    (A : Finset (Finset (Fin k))) :
    weightedFreqSum w A = ∑ S ∈ A, setWeight w S := by
  unfold weightedFreqSum setWeight elementFreq
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hfilt : (Finset.univ.filter (fun i : Fin k => i ∈ S)) = S := by
    ext i; simp
  calc
    ∑ i : Fin k, w i * (↑(if i ∈ S then (1 : ℕ) else 0) : ℚ)
      = ∑ i : Fin k, if i ∈ S then w i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin k => i ∈ S), w i := by
          rw [Finset.sum_filter]
    _ = ∑ i ∈ S, w i := by rw [hfilt]

theorem weightedFreqSum_uniformWeight {k : ℕ} (A : Finset (Finset (Fin k))) :
    weightedFreqSum (uniformWeight k) A = (∑ S ∈ A, (S.card : ℚ)) / (k : ℚ) := by
  unfold weightedFreqSum uniformWeight
  rw [← Finset.mul_sum, ← Nat.cast_sum, sum_elementFreq_eq_sum_card, Nat.cast_sum]
  ring

theorem setWeight_uniformWeight {k : ℕ} (S : Finset (Fin k)) :
    setWeight (uniformWeight k) S = (S.card : ℚ) / (k : ℚ) := by
  unfold setWeight uniformWeight
  simp [div_eq_mul_inv, mul_comm]

theorem exists_freq_ge_of_weightedFreqSum_ge {k : ℕ} {w : Fin k → ℚ}
    (hw : IsWeightSimplex w) {A : Finset (Finset (Fin k))} {c : ℚ}
    (havg : c * (A.card : ℚ) ≤ weightedFreqSum w A) :
    ∃ i : Fin k, c * (A.card : ℚ) ≤ (elementFreq A i : ℚ) := by
  by_contra hlt
  push Not at hlt
  have hsum_lt : weightedFreqSum w A < c * (A.card : ℚ) := by
    have hk : ∃ i0 : Fin k, 0 < w i0 := by
      by_contra h0
      push Not at h0
      have hzero : ∑ i : Fin k, w i = 0 :=
        Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw.1 i)
      linarith [hw.2]
    obtain ⟨i0, hi0⟩ := hk
    calc
      weightedFreqSum w A = ∑ i : Fin k, w i * (elementFreq A i : ℚ) := rfl
      _ < ∑ i : Fin k, w i * (c * (A.card : ℚ)) := by
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i0, Finset.mem_univ _, ?_⟩
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hlt i)) (hw.1 i)
          · exact mul_lt_mul_of_pos_left (hlt i0) hi0
      _ = (∑ i : Fin k, w i) * (c * (A.card : ℚ)) := by rw [← Finset.sum_mul]
      _ = c * (A.card : ℚ) := by rw [hw.2, one_mul]
  linarith

/-- Rational weighted averaging lemma: if `w ∈ Δ_{k-1}` achieves weighted average at least `1/2`
on `A`, then some coordinate `i : Fin k` has frequency at least `|A| / 2`. -/
theorem weightedAvg_ge_half_implies_frankl {k : ℕ} {w : Fin k → ℚ}
    (hw : IsWeightSimplex w) {A : Finset (Finset (Fin k))}
    (havg : (1 / 2 : ℚ) * (A.card : ℚ) ≤ weightedFreqSum w A) :
    SatisfiesFranklOn A := by
  obtain ⟨i, hi⟩ := exists_freq_ge_of_weightedFreqSum_ge hw havg
  refine ⟨i, ?_⟩
  have hq : (A.card : ℚ) ≤ 2 * (elementFreq A i : ℚ) := by linarith
  exact_mod_cast hq

theorem elementFreq_univ {k : ℕ} (i : Fin k) :
    elementFreq (Finset.univ : Finset (Finset (Fin k))) i = 2 ^ (k - 1) := by
  unfold elementFreq
  have hbij : (Finset.univ.filter (fun S : Finset (Fin k) => i ∈ S)).card =
      ((Finset.univ.erase i).powerset).card := by
    refine Finset.card_bij (fun S _ => S.erase i) ?_ ?_ ?_
    · intro S _
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have hi1 : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have hi2 : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
    · intro T hT
      have hTsub : T ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hT
      have hiT : i ∉ T := fun h => (Finset.notMem_erase i Finset.univ) (hTsub h)
      refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
        Finset.erase_insert hiT⟩
  rw [hbij, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

theorem two_mul_elementFreq_univ {k : ℕ} (i : Fin k) :
    2 * elementFreq (Finset.univ : Finset (Finset (Fin k))) i =
      (Finset.univ : Finset (Finset (Fin k))).card := by
  rw [elementFreq_univ, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hk : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']

theorem weightedFreqSum_powerset_univ {k : ℕ} {w : Fin k → ℚ} (hw : IsWeightSimplex w) :
    weightedFreqSum w (Finset.univ : Finset (Finset (Fin k))) =
      (1 / 2 : ℚ) * ((Finset.univ : Finset (Finset (Fin k))).card : ℚ) := by
  unfold weightedFreqSum
  have hfreq : ∀ i : Fin k, (elementFreq (Finset.univ : Finset (Finset (Fin k))) i : ℚ) =
      (1 / 2 : ℚ) * ((Finset.univ : Finset (Finset (Fin k))).card : ℚ) := by
    intro i
    have h2 := two_mul_elementFreq_univ i
    have hq : (2 : ℚ) * (elementFreq (Finset.univ : Finset (Finset (Fin k))) i : ℚ) =
        ((Finset.univ : Finset (Finset (Fin k))).card : ℚ) := by exact_mod_cast h2
    linarith
  simp_rw [hfreq, ← Finset.sum_mul, hw.2, one_mul]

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

theorem ModLowerBound.toUCM {k : ℕ} {B : Finset (Finset (Fin k))} {c : ℚ}
    (h : ModLowerBound B c) : UCMLowerBound B c :=
  let ⟨w, hw, hA⟩ := h; ⟨w, hw, fun A hucm => hA A hucm.toMod⟩

theorem UCMLowerBound.toUCMPlus {k : ℕ} {B : Finset (Finset (Fin k))} {c : ℚ}
    (h : UCMLowerBound B c) : UCMPlusLowerBound B c :=
  let ⟨w, hw, hA⟩ := h; ⟨w, hw, fun A hucmp => hA A hucmp.toUCM⟩

theorem UCMUpperBound.toMod {k : ℕ} {B : Finset (Finset (Fin k))} {c : ℚ}
    (h : UCMUpperBound B c) : ModUpperBound B c := fun w hw =>
  let ⟨A, hA, hle⟩ := h w hw; ⟨A, hA.toMod, hle⟩

theorem UCMPlusUpperBound.toUCM {k : ℕ} {B : Finset (Finset (Fin k))} {c : ℚ}
    (h : UCMPlusUpperBound B c) : UCMUpperBound B c := fun w hw =>
  let ⟨A, hA, hle⟩ := h w hw; ⟨A, hA.toUCM, hle⟩

theorem ModLowerBound.mono {k : ℕ} {B₁ B₂ : Finset (Finset (Fin k))} {c : ℚ}
    (hsub : B₁ ⊆ B₂) (h : ModLowerBound B₁ c) : ModLowerBound B₂ c :=
  let ⟨w, hw, hA⟩ := h; ⟨w, hw, fun A hmod => hA A (hmod.anti hsub)⟩

theorem UCMLowerBound.mono {k : ℕ} {B₁ B₂ : Finset (Finset (Fin k))} {c : ℚ}
    (hsub : B₁ ⊆ B₂) (h : UCMLowerBound B₁ c) : UCMLowerBound B₂ c :=
  let ⟨w, hw, hA⟩ := h; ⟨w, hw, fun A hucm => hA A (hucm.anti hsub)⟩

theorem UCMPlusLowerBound.mono {k : ℕ} {B₁ B₂ : Finset (Finset (Fin k))} {c : ℚ}
    (hsub : B₁ ⊆ B₂) (h : UCMPlusLowerBound B₁ c) : UCMPlusLowerBound B₂ c :=
  let ⟨w, hw, hA⟩ := h; ⟨w, hw, fun A hucmp => hA A (hucmp.anti hsub)⟩

theorem ucmUpperBound_half {k : ℕ} (B : Finset (Finset (Fin k))) :
    UCMUpperBound B (1 / 2) := fun _ hw =>
  ⟨Finset.univ, isUCM_univ B, le_of_eq (weightedFreqSum_powerset_univ hw)⟩

theorem modUpperBound_half {k : ℕ} (B : Finset (Finset (Fin k))) :
    ModUpperBound B (1 / 2) :=
  (ucmUpperBound_half B).toMod

theorem modLowerBound_le_upperBound {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (h1 : ModLowerBound B c₁) (h2 : ModUpperBound B c₂) : c₁ ≤ c₂ := by
  obtain ⟨w, hw, hlo⟩ := h1
  obtain ⟨A, hA, hhi⟩ := h2 w hw
  have hpos : (0 : ℚ) < (A.card : ℚ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hA.1)
  have hmul : c₁ * (A.card : ℚ) ≤ c₂ * (A.card : ℚ) := le_trans (hlo A hA) hhi
  exact le_of_mul_le_mul_right hmul hpos

theorem ucmLowerBound_le_upperBound {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (h1 : UCMLowerBound B c₁) (h2 : UCMUpperBound B c₂) : c₁ ≤ c₂ := by
  obtain ⟨w, hw, hlo⟩ := h1
  obtain ⟨A, hA, hhi⟩ := h2 w hw
  have hpos : (0 : ℚ) < (A.card : ℚ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hA.1.1)
  have hmul : c₁ * (A.card : ℚ) ≤ c₂ * (A.card : ℚ) := le_trans (hlo A hA) hhi
  exact le_of_mul_le_mul_right hmul hpos

theorem ucmPlusLowerBound_le_upperBound {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (h1 : UCMPlusLowerBound B c₁) (h2 : UCMPlusUpperBound B c₂) : c₁ ≤ c₂ := by
  obtain ⟨w, hw, hlo⟩ := h1
  obtain ⟨A, hA, hhi⟩ := h2 w hw
  have hpos : (0 : ℚ) < (A.card : ℚ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hA.1.1.1)
  have hmul : c₁ * (A.card : ℚ) ≤ c₂ * (A.card : ℚ) := le_trans (hlo A hA) hhi
  exact le_of_mul_le_mul_right hmul hpos

theorem HasExactModValue.unique {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (h1 : HasExactModValue B c₁) (h2 : HasExactModValue B c₂) : c₁ = c₂ :=
  le_antisymm (modLowerBound_le_upperBound h1.1 h2.2) (modLowerBound_le_upperBound h2.1 h1.2)

theorem HasExactUCMValue.unique {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (h1 : HasExactUCMValue B c₁) (h2 : HasExactUCMValue B c₂) : c₁ = c₂ :=
  le_antisymm (ucmLowerBound_le_upperBound h1.1 h2.2) (ucmLowerBound_le_upperBound h2.1 h1.2)

theorem HasExactUCMPlusValue.unique {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (h1 : HasExactUCMPlusValue B c₁) (h2 : HasExactUCMPlusValue B c₂) : c₁ = c₂ :=
  le_antisymm (ucmPlusLowerBound_le_upperBound h1.1 h2.2)
    (ucmPlusLowerBound_le_upperBound h2.1 h1.2)

theorem not_modLowerBound_of_upperBound_lt {k : ℕ} {B : Finset (Finset (Fin k))} {c₁ c₂ : ℚ}
    (hhi : ModUpperBound B c₁) (hlt : c₁ < c₂) : ¬ ModLowerBound B c₂ :=
  fun hlo => not_le.mpr hlt (modLowerBound_le_upperBound hlo hhi)

/-- Generic Farkas dual upper bound: a non-negative integer combination of modules in a cone `P`
whose weighted degree on every coordinate `i` is at most `c` times its total weighted size
forces `∃ A, P A ∧ weightedFreqSum w A ≤ c * |A|` for every `w ∈ Δ_{k-1}`. -/
theorem exists_ratio_le_of_farkas {k : ℕ} {ι : Type*} (s : Finset ι)
    (P : Finset (Finset (Fin k)) → Prop) (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
    (hP : ∀ r ∈ s, lam r ≠ 0 → P (M r))
    (hpos : ∃ r ∈ s, 0 < lam r)
    {c : ℚ}
    (hdeg : ∀ i : Fin k,
      (∑ r ∈ s, (lam r : ℚ) * (elementFreq (M r) i : ℚ)) ≤
        c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ)))
    {w : Fin k → ℚ} (hw : IsWeightSimplex w) :
    ∃ A, P A ∧ weightedFreqSum w A ≤ c * (A.card : ℚ) := by
  have hsum :
      ∑ r ∈ s, (lam r : ℚ) * weightedFreqSum w (M r) ≤
        ∑ r ∈ s, (lam r : ℚ) * (c * ((M r).card : ℚ)) := by
    calc
      ∑ r ∈ s, (lam r : ℚ) * weightedFreqSum w (M r)
        = ∑ r ∈ s, ∑ i : Fin k, (lam r : ℚ) * (w i * (elementFreq (M r) i : ℚ)) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            unfold weightedFreqSum
            rw [Finset.mul_sum]
      _ = ∑ i : Fin k, w i * (∑ r ∈ s, (lam r : ℚ) * (elementFreq (M r) i : ℚ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ ∑ i : Fin k, w i * (c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ))) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdeg i) (hw.1 i)
      _ = (∑ i : Fin k, w i) * (c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ))) := by
            rw [← Finset.sum_mul]
      _ = c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ)) := by rw [hw.2, one_mul]
      _ = ∑ r ∈ s, (lam r : ℚ) * (c * ((M r).card : ℚ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => by ring
  by_contra hnone
  push Not at hnone
  obtain ⟨r0, hr0s, hr0pos⟩ := hpos
  have hstrict :
      ∑ r ∈ s, (lam r : ℚ) * (c * ((M r).card : ℚ)) <
        ∑ r ∈ s, (lam r : ℚ) * weightedFreqSum w (M r) := by
    refine Finset.sum_lt_sum (fun r hr => ?_) ⟨r0, hr0s, ?_⟩
    · by_cases hlr : lam r = 0
      · simp [hlr]
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hnone (M r) (hP r hr hlr))) (Nat.cast_nonneg _)
    · exact mul_lt_mul_of_pos_left (hnone (M r0) (hP r0 hr0s (Nat.ne_of_gt hr0pos)))
        (Nat.cast_pos.mpr hr0pos)
  linarith

theorem modUpperBound_of_farkas {k : ℕ} {ι : Type*} (s : Finset ι)
    {B : Finset (Finset (Fin k))} (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
    (hM : ∀ r ∈ s, lam r ≠ 0 → IsMod B (M r))
    (hpos : ∃ r ∈ s, 0 < lam r) {c : ℚ}
    (hdeg : ∀ i : Fin k,
      (∑ r ∈ s, (lam r : ℚ) * (elementFreq (M r) i : ℚ)) ≤
        c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ))) :
    ModUpperBound B c :=
  fun _ hw => exists_ratio_le_of_farkas s (IsMod B) M lam hM hpos hdeg hw

theorem ucmUpperBound_of_farkas {k : ℕ} {ι : Type*} (s : Finset ι)
    {B : Finset (Finset (Fin k))} (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
    (hM : ∀ r ∈ s, lam r ≠ 0 → IsUCM B (M r))
    (hpos : ∃ r ∈ s, 0 < lam r) {c : ℚ}
    (hdeg : ∀ i : Fin k,
      (∑ r ∈ s, (lam r : ℚ) * (elementFreq (M r) i : ℚ)) ≤
        c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ))) :
    UCMUpperBound B c :=
  fun _ hw => exists_ratio_le_of_farkas s (IsUCM B) M lam hM hpos hdeg hw

theorem ucmPlusUpperBound_of_farkas {k : ℕ} {ι : Type*} (s : Finset ι)
    {B : Finset (Finset (Fin k))} (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
    (hM : ∀ r ∈ s, lam r ≠ 0 → IsUCMPlus B (M r))
    (hpos : ∃ r ∈ s, 0 < lam r) {c : ℚ}
    (hdeg : ∀ i : Fin k,
      (∑ r ∈ s, (lam r : ℚ) * (elementFreq (M r) i : ℚ)) ≤
        c * (∑ r ∈ s, (lam r : ℚ) * ((M r).card : ℚ))) :
    UCMPlusUpperBound B c :=
  fun _ hw => exists_ratio_le_of_farkas s (IsUCMPlus B) M lam hM hpos hdeg hw

/-! ## 4. Fiber Decomposition, Frankl-Completeness (`IsFC`), & Constructive Coatom Blowup -/

/-- Embed a subset of `Fin k` into the left component of `Fin k ⊕ W`. -/
def embedLeft {k : ℕ} {W : Type*} [DecidableEq W] (S : Finset (Fin k)) : Finset (Fin k ⊕ W) :=
  S.map Function.Embedding.inl

/-- Extract the `Fin k`-part of a subset of `Fin k ⊕ W`. -/
def leftPart {k : ℕ} {W : Type*} [DecidableEq W] (X : Finset (Fin k ⊕ W)) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Sum.inl i ∈ X)

/-- Extract the `W`-part (outside trace) of a subset of `Fin k ⊕ W`. -/
def rightPart {k : ℕ} {W : Type*} [DecidableEq W] (X : Finset (Fin k ⊕ W)) : Finset W :=
  X.biUnion fun u => match u with | Sum.inl _ => ∅ | Sum.inr w => {w}

theorem mem_embedLeft_inl {k : ℕ} {W : Type*} [DecidableEq W]
    (S : Finset (Fin k)) (i : Fin k) :
    Sum.inl i ∈ embedLeft (W := W) S ↔ i ∈ S := by
  simp [embedLeft]

theorem not_mem_embedLeft_inr {k : ℕ} {W : Type*} [DecidableEq W]
    (S : Finset (Fin k)) (w : W) :
    Sum.inr w ∉ embedLeft (W := W) S := by
  simp [embedLeft]

theorem embedLeft_empty {k : ℕ} {W : Type*} [DecidableEq W] :
    embedLeft (k := k) (W := W) ∅ = ∅ := by
  simp [embedLeft]

theorem embedLeft_union {k : ℕ} {W : Type*} [DecidableEq W] (S T : Finset (Fin k)) :
    embedLeft (W := W) (S ∪ T) = embedLeft S ∪ embedLeft T := by
  ext x
  cases x with
  | inl i => simp [embedLeft]
  | inr w => simp [embedLeft]

theorem mem_leftPart {k : ℕ} {W : Type*} [DecidableEq W]
    (X : Finset (Fin k ⊕ W)) (i : Fin k) :
    i ∈ leftPart X ↔ Sum.inl i ∈ X := by
  simp [leftPart]

theorem mem_rightPart {k : ℕ} {W : Type*} [DecidableEq W]
    (X : Finset (Fin k ⊕ W)) (w : W) :
    w ∈ rightPart X ↔ Sum.inr w ∈ X := by
  unfold rightPart
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨u, hu, hwu⟩
    cases u with
    | inl _ => simp at hwu
    | inr w' =>
      dsimp only at hwu
      rw [Finset.mem_singleton.mp hwu]
      exact hu
  · intro hw
    exact ⟨Sum.inr w, hw, Finset.mem_singleton_self w⟩

theorem leftPart_disjSum {k : ℕ} {W : Type*} [DecidableEq W]
    (S : Finset (Fin k)) (Y : Finset W) :
    leftPart (S.disjSum Y) = S := by
  ext i
  simp [mem_leftPart]

theorem rightPart_disjSum {k : ℕ} {W : Type*} [DecidableEq W]
    (S : Finset (Fin k)) (Y : Finset W) :
    rightPart (S.disjSum Y) = Y := by
  ext w
  simp [mem_rightPart]

theorem disjSum_leftPart_rightPart {k : ℕ} {W : Type*} [DecidableEq W]
    (X : Finset (Fin k ⊕ W)) :
    (leftPart X).disjSum (rightPart X) = X := by
  ext u
  cases u with
  | inl i => simp [mem_leftPart]
  | inr w => simp [mem_rightPart]

theorem disjSum_union_disjSum {k : ℕ} {W : Type*} [DecidableEq W]
    (S₁ S₂ : Finset (Fin k)) (Y₁ Y₂ : Finset W) :
    S₁.disjSum Y₁ ∪ S₂.disjSum Y₂ = (S₁ ∪ S₂).disjSum (Y₁ ∪ Y₂) := by
  ext u
  cases u <;> simp

theorem disjSum_empty_eq_embedLeft {k : ℕ} {W : Type*} [DecidableEq W]
    (S : Finset (Fin k)) :
    S.disjSum (∅ : Finset W) = embedLeft S := by
  ext u
  cases u with
  | inl i => simp [embedLeft]
  | inr w => simp [embedLeft]

theorem leftPart_union {k : ℕ} {W : Type*} [DecidableEq W]
    (X₁ X₂ : Finset (Fin k ⊕ W)) :
    leftPart (X₁ ∪ X₂) = leftPart X₁ ∪ leftPart X₂ := by
  ext i
  simp [mem_leftPart]

theorem rightPart_union {k : ℕ} {W : Type*} [DecidableEq W]
    (X₁ X₂ : Finset (Fin k ⊕ W)) :
    rightPart (X₁ ∪ X₂) = rightPart X₁ ∪ rightPart X₂ := by
  ext w
  simp [mem_rightPart]

/-- The outside trace semilattice `G = {F \ [k] : F ∈ F}`. -/
def traceFamily {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) : Finset (Finset W) :=
  F.image rightPart

/-- The inside fiber `A_Y = {S ⊆ [k] : S ⊔ Y ∈ F}` over an outside trace `Y`. -/
def fiber {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (Y : Finset W) : Finset (Finset (Fin k)) :=
  (F.filter (fun X => rightPart X = Y)).image leftPart

theorem mem_fiber_iff {k : ℕ} {W : Type*} [DecidableEq W]
    {F : Finset (Finset (Fin k ⊕ W))} {Y : Finset W} {S : Finset (Fin k)} :
    S ∈ fiber F Y ↔ S.disjSum Y ∈ F := by
  unfold fiber
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨X, ⟨hXF, rfl⟩, rfl⟩
    rwa [disjSum_leftPart_rightPart]
  · intro hSY
    exact ⟨S.disjSum Y, ⟨hSY, rightPart_disjSum S Y⟩, leftPart_disjSum S Y⟩

theorem fiber_card_eq_filter_card {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (Y : Finset W) :
    (fiber F Y).card = (F.filter (fun X => rightPart X = Y)).card := by
  unfold fiber
  refine Finset.card_image_of_injOn ?_
  intro X₁ hX₁ X₂ hX₂ heq
  have h1 := (Finset.mem_filter.mp hX₁).2
  have h2 := (Finset.mem_filter.mp hX₂).2
  rw [← disjSum_leftPart_rightPart X₁, ← disjSum_leftPart_rightPart X₂, heq, h1, h2]

theorem card_eq_sum_fiber_card {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) :
    F.card = ∑ Y ∈ traceFamily F, (fiber F Y).card := by
  simp_rw [fiber_card_eq_filter_card]
  simpa [traceFamily] using
    (Finset.card_eq_sum_card_fiberwise (f := rightPart) (s := F) (t := traceFamily F)
      (fun X hX => Finset.mem_image_of_mem rightPart hX))

theorem elementFreq_inl_eq_sum_fiber {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (i : Fin k) :
    elementFreq F (Sum.inl i) = ∑ Y ∈ traceFamily F, elementFreq (fiber F Y) i := by
  unfold elementFreq
  have hfib : ∀ Y : Finset W,
      ((fiber F Y).filter (fun S => i ∈ S)).card =
        ((F.filter (fun X => Sum.inl i ∈ X)).filter (fun X => rightPart X = Y)).card := by
    intro Y
    refine Finset.card_bij (fun S _ => S.disjSum Y) ?_ ?_ ?_
    · intro S hS
      have hS' := Finset.mem_filter.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_fiber_iff.mp hS'.1, ?_⟩,
        rightPart_disjSum S Y⟩
      simpa using hS'.2
    · intro S₁ _ S₂ _ heq
      have := congrArg leftPart heq
      simpa [leftPart_disjSum] using this
    · intro X hX
      have hX1 := Finset.mem_filter.mp hX
      have hX2 := Finset.mem_filter.mp hX1.1
      refine ⟨leftPart X, Finset.mem_filter.mpr ⟨?_, (mem_leftPart X i).mpr hX2.2⟩, ?_⟩
      · rw [mem_fiber_iff, ← hX1.2, disjSum_leftPart_rightPart]
        exact hX2.1
      · rw [← hX1.2, disjSum_leftPart_rightPart]
  simp_rw [hfib]
  exact Finset.card_eq_sum_card_fiberwise (f := rightPart)
    (s := F.filter (fun X => Sum.inl i ∈ X)) (t := traceFamily F)
    (fun X hX => Finset.mem_image_of_mem rightPart (Finset.mem_filter.mp hX).1)

theorem elementFreq_inr_eq_sum_fiber {k : ℕ} {W : Type*} [DecidableEq W]
    (F : Finset (Finset (Fin k ⊕ W))) (w : W) :
    elementFreq F (Sum.inr w) =
      ∑ Y ∈ (traceFamily F).filter (fun Y => w ∈ Y), (fiber F Y).card := by
  unfold elementFreq
  simp_rw [fiber_card_eq_filter_card]
  have hfilt : ∀ Y ∈ (traceFamily F).filter (fun Y => w ∈ Y),
      (F.filter (fun X => rightPart X = Y)).card =
        ((F.filter (fun X => Sum.inr w ∈ X)).filter (fun X => rightPart X = Y)).card := by
    intro Y hY
    have hwY : w ∈ Y := (Finset.mem_filter.mp hY).2
    congr 1
    ext X
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hXF, rfl⟩
      exact ⟨⟨hXF, (mem_rightPart X w).mp hwY⟩, rfl⟩
    · rintro ⟨⟨hXF, _⟩, hYeq⟩
      exact ⟨hXF, hYeq⟩
  rw [Finset.sum_congr rfl hfilt]
  exact Finset.card_eq_sum_card_fiberwise (f := rightPart)
    (s := F.filter (fun X => Sum.inr w ∈ X)) (t := (traceFamily F).filter (fun Y => w ∈ Y))
    (fun X hX => by
      have hX' := Finset.mem_filter.mp hX
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem rightPart hX'.1, (mem_rightPart X w).mpr hX'.2⟩)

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

theorem fiber_isUCM_of_isFCExtension {k : ℕ} {W : Type*} [DecidableEq W]
    {B : Finset (Finset (Fin k))} {F : Finset (Finset (Fin k ⊕ W))}
    (hExt : IsFCExtension B F) {Y : Finset W} (hY : Y ∈ traceFamily F) :
    IsUCM B (fiber F Y) := by
  obtain ⟨X0, hX0F, rfl⟩ := Finset.mem_image.mp hY
  refine ⟨⟨⟨leftPart X0, mem_fiber_iff.mpr (by rwa [disjSum_leftPart_rightPart])⟩, ?_⟩, ?_⟩
  · intro S hS T hT
    rw [mem_fiber_iff] at hS ⊢
    have hTemb : T.disjSum (∅ : Finset W) ∈ F := by
      rw [disjSum_empty_eq_embedLeft]; exact hExt.2 T hT
    have hu := hExt.1 _ hS _ hTemb
    rw [disjSum_union_disjSum, Finset.union_empty] at hu
    exact hu
  · intro S₁ hS₁ S₂ hS₂
    rw [mem_fiber_iff] at hS₁ hS₂ ⊢
    have hu := hExt.1 _ hS₁ _ hS₂
    rw [disjSum_union_disjSum, Finset.union_idempotent] at hu
    exact hu

/-- **Poonen's Sufficiency Criterion (`charter.md` Prop. 0.1(2)):**
If `c_Poonen(B) ≥ 1/2`, then `B` is unconditionally Frankl-Complete (`IsFC B`) over every
universe `W`. -/
theorem isFC_of_ucmLowerBound_half {k : ℕ} {B : Finset (Finset (Fin k))}
    (hlo : UCMLowerBound B (1 / 2)) : IsFC B := by
  obtain ⟨w, hw, hUCM⟩ := hlo
  intro W _ F hExt _
  have hsum : (1 / 2 : ℚ) * (F.card : ℚ) ≤
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) := by
    rw [card_eq_sum_fiber_card F, Nat.cast_sum, Finset.mul_sum]
    calc
      ∑ Y ∈ traceFamily F, (1 / 2 : ℚ) * ((fiber F Y).card : ℚ)
        ≤ ∑ Y ∈ traceFamily F, weightedFreqSum w (fiber F Y) :=
            Finset.sum_le_sum fun Y hY => hUCM (fiber F Y) (fiber_isUCM_of_isFCExtension hExt hY)
      _ = ∑ i : Fin k, w i * (∑ Y ∈ traceFamily F, (elementFreq (fiber F Y) i : ℚ)) := by
            unfold weightedFreqSum
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
      _ = ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [elementFreq_inl_eq_sum_fiber, Nat.cast_sum]
  by_contra hnone
  push Not at hnone
  have hk : ∃ i0 : Fin k, 0 < w i0 := by
    by_contra h0
    push Not at h0
    have hzero : ∑ i : Fin k, w i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (hw.1 i)
    linarith [hw.2]
  obtain ⟨i0, hi0⟩ := hk
  have hlt_i : ∀ i : Fin k, (elementFreq F (Sum.inl i) : ℚ) < (1 / 2 : ℚ) * (F.card : ℚ) := by
    intro i
    have hnat : 2 * elementFreq F (Sum.inl i) < F.card := hnone i
    have hq : (2 : ℚ) * (elementFreq F (Sum.inl i) : ℚ) < (F.card : ℚ) := by exact_mod_cast hnat
    linarith
  have hstrict :
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ) < (1 / 2 : ℚ) * (F.card : ℚ) := by
    calc
      ∑ i : Fin k, w i * (elementFreq F (Sum.inl i) : ℚ)
        < ∑ i : Fin k, w i * ((1 / 2 : ℚ) * (F.card : ℚ)) :=
            Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt_i i)) (hw.1 i))
              ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hlt_i i0) hi0⟩
      _ = (∑ i : Fin k, w i) * ((1 / 2 : ℚ) * (F.card : ℚ)) := by rw [← Finset.sum_mul]
      _ = (1 / 2 : ℚ) * (F.card : ℚ) := by rw [hw.2, one_mul]
  linarith

/-- **Picard `FC` Soundness:** `c_Mod(B) ≥ 1/2` implies `IsFC B`. -/
theorem isFC_of_modLowerBound_half {k : ℕ} {B : Finset (Finset (Fin k))}
    (hlo : ModLowerBound B (1 / 2)) : IsFC B :=
  isFC_of_ucmLowerBound_half hlo.toUCM

theorem isFC_mono {k : ℕ} {B₁ B₂ : Finset (Finset (Fin k))} (hsub : B₁ ⊆ B₂)
    (hFC : IsFC B₁) : IsFC B₂ :=
  fun W _ F hExt hne => hFC W F ⟨hExt.1, fun S hS => hExt.2 S (hsub hS)⟩ hne

theorem isFC_insert_empty_iff {k : ℕ} (B : Finset (Finset (Fin k))) :
    IsFC (insert ∅ B) ↔ IsFC B := by
  constructor
  · intro hFC W _ F hExt hne
    have hExt' : IsFCExtension (insert ∅ B) (insert ∅ F) := by
      refine ⟨isUnionClosed_insert_empty hExt.1, fun S hS => ?_⟩
      rcases Finset.mem_insert.mp hS with rfl | hSB
      · rw [embedLeft_empty]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hExt.2 S hSB)
    obtain ⟨X, hXF, hXne⟩ := hne
    obtain ⟨i, hi⟩ := hFC W (insert ∅ F) hExt' ⟨X, Finset.mem_insert_of_mem hXF, hXne⟩
    rw [elementFreq_insert_empty] at hi
    exact ⟨i, le_trans (Finset.card_le_card (Finset.subset_insert ∅ F)) hi⟩
  · exact isFC_mono (Finset.subset_insert ∅ B)

/-- **Constructive Poonen Coatom Refutation (`charter.md` Prop. 0.1(2)):**
Given any union-closed base `B` and any finite family of `UCM(B)` modules `M_t` (`t : Fin N`,
`N ≥ 1`) whose aggregate degree on every atom `i : Fin k` is strictly less than half their
aggregate cardinality, there exists an explicit finite union-closed extension `F` on
`Fin k ⊕ Fin (N * L)` refuting `IsFC B`. -/
theorem not_isFC_of_farkas_ucm_list {k : ℕ} {B : Finset (Finset (Fin k))}
    (hBUC : IsUnionClosed B) {N : ℕ} (hN : 0 < N)
    (M : Fin N → Finset (Finset (Fin k))) (hM : ∀ t : Fin N, IsUCM B (M t))
    (hdef : ∀ i : Fin k, 2 * ∑ t : Fin N, elementFreq (M t) i < ∑ t : Fin N, (M t).card) :
    ¬ IsFC B := by
  intro hFC
  let L : ℕ := 2 * B.card + 2
  have hL_pos : 2 ≤ L := by omega
  have hNL : 2 ≤ N * L := by
    have : 1 * 2 ≤ N * L := Nat.mul_le_mul hN hL_pos
    simpa using this
  let W := Fin (N * L)
  let coatom (u : W) : Finset W := Finset.univ.erase u
  let idxOf (u : W) : Fin N := ⟨u.1 / L, Nat.div_lt_of_lt_mul (by
    have hu : u.1 < N * L := u.isLt
    linarith [Nat.mul_comm N L])⟩
  let F_base : Finset (Finset (Fin k ⊕ W)) :=
    B.image (fun S => S.disjSum (∅ : Finset W))
  let F_coat (u : W) : Finset (Finset (Fin k ⊕ W)) :=
    (M (idxOf u)).image (fun S => S.disjSum (coatom u))
  let F_top : Finset (Finset (Fin k ⊕ W)) :=
    (Finset.univ : Finset (Finset (Fin k))).image (fun S => S.disjSum (Finset.univ : Finset W))
  let F : Finset (Finset (Fin k ⊕ W)) :=
    F_base ∪ (Finset.univ.biUnion F_coat) ∪ F_top
  -- Helper: rightPart identifies which piece of F an element comes from.
  have hcoat_ne_empty : ∀ u : W, coatom u ≠ ∅ := by
    intro u h
    have hc : (coatom u).card = N * L - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    rw [h, Finset.card_empty] at hc
    omega
  have hcoat_ne_univ : ∀ u : W, coatom u ≠ Finset.univ := by
    intro u h
    have : u ∈ coatom u := h ▸ Finset.mem_univ u
    exact (Finset.notMem_erase u Finset.univ) this
  have huniv_ne_empty : (Finset.univ : Finset W) ≠ ∅ := by
    intro h
    have hc : (Finset.univ : Finset W).card = N * L := by simp [W]
    rw [h, Finset.card_empty] at hc
    omega
  have hcoat_inj : ∀ u v : W, coatom u = coatom v → u = v := by
    intro u v huv
    by_contra hne
    have : u ∈ coatom v := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩
    rw [← huv] at this
    exact Finset.notMem_erase u Finset.univ this
  have hcoat_union_ne : ∀ u v : W, u ≠ v → coatom u ∪ coatom v = Finset.univ := by
    intro u v huv
    ext x
    simp only [Finset.mem_union, coatom, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    by_cases hxu : x = u
    · right; rwa [hxu]
    · left; exact hxu
  -- Check mem_F classification
  have hmemF : ∀ X : Finset (Fin k ⊕ W), X ∈ F ↔
      (rightPart X = ∅ ∧ leftPart X ∈ B) ∨
      (∃ u : W, rightPart X = coatom u ∧ leftPart X ∈ M (idxOf u)) ∨
      (rightPart X = Finset.univ) := by
    intro X
    simp only [F, F_base, F_coat, F_top, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨S, hSB, rfl⟩ | ⟨u, S, hSM, rfl⟩) | ⟨S, rfl⟩)
      · left; exact ⟨rightPart_disjSum S ∅, by rwa [leftPart_disjSum]⟩
      · right; left; exact ⟨u, rightPart_disjSum S (coatom u), by rwa [leftPart_disjSum]⟩
      · right; right; exact rightPart_disjSum S Finset.univ
    · rintro (⟨hR, hL⟩ | ⟨u, hR, hL⟩ | hR)
      · left; left; exact ⟨leftPart X, hL, by rw [← hR, disjSum_leftPart_rightPart]⟩
      · left; right; exact ⟨u, leftPart X, hL, by rw [← hR, disjSum_leftPart_rightPart]⟩
      · right; exact ⟨leftPart X, by rw [← hR, disjSum_leftPart_rightPart]⟩
  -- 1. Union-closure of F
  have hUC_F : IsUnionClosed F := by
    intro X hX Y hY
    rw [hmemF] at hX hY ⊢
    rcases hX with ⟨hRX, hLX⟩ | ⟨u, hRX, hLX⟩ | hRX
    · rcases hY with ⟨hRY, hLY⟩ | ⟨v, hRY, hLY⟩ | hRY
      · left; exact ⟨by rw [rightPart_union, hRX, hRY, Finset.empty_union],
          by rw [leftPart_union]; exact hBUC _ hLX _ hLY⟩
      · right; left
        refine ⟨v, by rw [rightPart_union, hRX, hRY, Finset.empty_union], ?_⟩
        rw [leftPart_union, Finset.union_comm]
        exact (hM (idxOf v)).1.2 _ hLY _ hLX
      · right; right; rw [rightPart_union, hRX, hRY, Finset.empty_union]
    · rcases hY with ⟨hRY, hLY⟩ | ⟨v, hRY, hLY⟩ | hRY
      · right; left
        refine ⟨u, by rw [rightPart_union, hRX, hRY, Finset.union_empty], ?_⟩
        rw [leftPart_union]
        exact (hM (idxOf u)).1.2 _ hLX _ hLY
      · by_cases huv : u = v
        · subst huv
          right; left
          refine ⟨u, by rw [rightPart_union, hRX, hRY, Finset.union_idempotent], ?_⟩
          rw [leftPart_union]
          exact (hM (idxOf u)).2 _ hLX _ hLY
        · right; right
          rw [rightPart_union, hRX, hRY, hcoat_union_ne u v huv]
      · right; right
        have hu : coatom u ∪ Finset.univ = Finset.univ := by ext x; simp
        rw [rightPart_union, hRX, hRY, hu]
    · right; right
      have hu : Finset.univ ∪ rightPart Y = Finset.univ := by ext x; simp
      rw [rightPart_union, hRX, hu]
  -- 2. F extends B and has a nonempty set
  have hExt_F : IsFCExtension B F := by
    refine ⟨hUC_F, fun S hS => ?_⟩
    rw [← disjSum_empty_eq_embedLeft, hmemF]
    left
    exact ⟨rightPart_disjSum S ∅, by rwa [leftPart_disjSum]⟩
  have hne_F : ∃ X ∈ F, X.Nonempty := by
    refine ⟨(∅ : Finset (Fin k)).disjSum (Finset.univ : Finset W), ?_, ?_⟩
    · rw [hmemF]; right; right; exact rightPart_disjSum _ _
    · refine ⟨Sum.inr ⟨0, by omega⟩, ?_⟩
      simp
  -- 3. Exact fiber identification
  have hfib_empty : fiber F ∅ = B := by
    ext S
    rw [mem_fiber_iff, hmemF, rightPart_disjSum, leftPart_disjSum]
    constructor
    · rintro (⟨_, hSB⟩ | ⟨u, hu, _⟩ | hun)
      · exact hSB
      · exact absurd hu.symm (hcoat_ne_empty u)
      · exact absurd hun.symm huniv_ne_empty
    · intro hSB
      exact Or.inl ⟨rfl, hSB⟩
  have hfib_coat : ∀ u : W, fiber F (coatom u) = M (idxOf u) := by
    intro u
    ext S
    rw [mem_fiber_iff, hmemF, rightPart_disjSum, leftPart_disjSum]
    constructor
    · rintro (⟨h0, _⟩ | ⟨v, huv, hSv⟩ | hun)
      · exact absurd h0 (hcoat_ne_empty u)
      · have heq := hcoat_inj u v huv
        rwa [heq]
      · exact absurd hun (hcoat_ne_univ u)
    · intro hSu
      right; left; exact ⟨u, rfl, hSu⟩
  have hfib_top : fiber F Finset.univ = Finset.univ := by
    ext S
    rw [mem_fiber_iff, hmemF, rightPart_disjSum]
    simp
  -- Exact traceFamily = {∅} ∪ {coatom u | u} ∪ {univ} (Wait: B could be empty! So treat ∅ carefully)
  have htrace_sub : traceFamily F ⊆ insert ∅ (insert Finset.univ (Finset.univ.image coatom)) := by
    intro Y hY
    obtain ⟨X, hXF, rfl⟩ := Finset.mem_image.mp hY
    rw [hmemF] at hXF
    rcases hXF with ⟨hR, _⟩ | ⟨u, hR, _⟩ | hR
    · rw [hR]; exact Finset.mem_insert_self _ _
    · rw [hR]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem coatom (Finset.mem_univ u)))
    · rw [hR]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hfib_zero_outside : ∀ Y ∈ insert ∅ (insert Finset.univ (Finset.univ.image coatom)),
      Y ∉ traceFamily F → (fiber F Y).card = 0 := by
    intro Y _ hYnot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    exact hYnot (Finset.mem_image.mpr ⟨S.disjSum Y, mem_fiber_iff.mp hS, rightPart_disjSum S Y⟩)
  have hfreq_zero_outside : ∀ i : Fin k,
      ∀ Y ∈ insert ∅ (insert Finset.univ (Finset.univ.image coatom)),
      Y ∉ traceFamily F → elementFreq (fiber F Y) i = 0 := by
    intro i Y hY hYnot
    have h0 := hfib_zero_outside Y hY hYnot
    exact Nat.eq_zero_of_le_zero (h0 ▸ elementFreq_le_card _ _)
  let T_all : Finset (Finset W) := insert ∅ (insert Finset.univ (Finset.univ.image coatom))
  have h0_not_mem : (∅ : Finset W) ∉ insert Finset.univ (Finset.univ.image coatom) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨huniv_ne_empty.symm, fun u hu => hcoat_ne_empty u hu⟩
  have huniv_not_mem : (Finset.univ : Finset W) ∉ Finset.univ.image coatom := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun u hu => hcoat_ne_univ u hu
  -- Compute sum over coatom u of f (idxOf u) = L * sum over t : Fin N of f t
  have hsum_idx : ∀ g : Fin N → ℕ, ∑ u : W, g (idxOf u) = L * ∑ t : Fin N, g t := by
    intro g
    let e : Fin N × Fin L ≃ W :=
      { toFun := fun p => ⟨p.1.1 * L + p.2.1, by
          have h1 : p.1.1 + 1 ≤ N := p.1.isLt
          have h2 : p.2.1 < L := p.2.isLt
          nlinarith⟩
        invFun := fun u => (idxOf u, ⟨u.1 % L, Nat.mod_lt u.1 (by omega)⟩)
        left_inv := fun ⟨t, r⟩ => by
          apply Prod.ext
          · apply Fin.ext
            simp only [idxOf]
            have hLpos : 0 < L := by omega
            have hr : r.1 < L := r.isLt
            calc
              (t.1 * L + r.1) / L = (r.1 + t.1 * L) / L := by rw [add_comm]
              _ = r.1 / L + t.1 := Nat.add_mul_div_right r.1 t.1 hLpos
              _ = 0 + t.1 := by rw [Nat.div_eq_of_lt hr]
              _ = t.1 := zero_add _
          · apply Fin.ext
            have hr : r.1 < L := r.isLt
            calc
              (t.1 * L + r.1) % L = (r.1 + t.1 * L) % L := by rw [add_comm]
              _ = r.1 % L := Nat.add_mul_mod_self_right r.1 t.1 L
              _ = r.1 := Nat.mod_eq_of_lt hr
        right_inv := fun u => by
          apply Fin.ext
          simp only [idxOf]
          have := Nat.div_add_mod u.1 L
          linarith }
    calc
      ∑ u : W, g (idxOf u)
        = ∑ p : Fin N × Fin L, g (idxOf (e p)) := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ p : Fin N × Fin L, g p.1 := by
          refine Fintype.sum_congr _ _ fun ⟨t, r⟩ => ?_
          congr 1
          have := congrArg Prod.fst (e.left_inv (t, r))
          exact this
      _ = ∑ t : Fin N, ∑ _r : Fin L, g t := Fintype.sum_prod_type _
      _ = L * ∑ t : Fin N, g t := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            ← Finset.mul_sum]
  -- Exact card of F
  have hcard_F : F.card = B.card + L * (∑ t : Fin N, (M t).card) +
      (Finset.univ : Finset (Finset (Fin k))).card := by
    rw [card_eq_sum_fiber_card F, Finset.sum_subset htrace_sub hfib_zero_outside]
    rw [Finset.sum_insert h0_not_mem, Finset.sum_insert huniv_not_mem]
    rw [hfib_empty, hfib_top, Finset.sum_image (fun u _ v _ huv => hcoat_inj u v huv)]
    simp_rw [hfib_coat]
    rw [hsum_idx (fun t => (M t).card)]
    omega
  -- Exact elementFreq F (Sum.inl i)
  have hfreq_F : ∀ i : Fin k, elementFreq F (Sum.inl i) =
      elementFreq B i + L * (∑ t : Fin N, elementFreq (M t) i) +
      elementFreq (Finset.univ : Finset (Finset (Fin k))) i := by
    intro i
    rw [elementFreq_inl_eq_sum_fiber F i, Finset.sum_subset htrace_sub (hfreq_zero_outside i)]
    rw [Finset.sum_insert h0_not_mem, Finset.sum_insert huniv_not_mem]
    rw [hfib_empty, hfib_top, Finset.sum_image (fun u _ v _ huv => hcoat_inj u v huv)]
    simp_rw [hfib_coat]
    rw [hsum_idx (fun t => elementFreq (M t) i)]
    omega
  -- Apply IsFC to get a contradiction!
  obtain ⟨i, hi⟩ := hFC W F hExt_F hne_F
  rw [hcard_F, hfreq_F i] at hi
  have htop_eq := two_mul_elementFreq_univ i
  have hdef_i := hdef i
  have hBi_le := elementFreq_le_card B i
  have hL_eq : L = 2 * B.card + 2 := rfl
  nlinarith

/-- Weighted version of `not_isFC_of_farkas_ucm_list`: accepts an arbitrary finite index set `s`
and natural-number multiplicities `lam : ι → ℕ`. -/
theorem not_isFC_of_farkas_ucm {k : ℕ} {ι : Type*} (s : Finset ι)
    {B : Finset (Finset (Fin k))} (hBUC : IsUnionClosed B)
    (M : ι → Finset (Finset (Fin k))) (lam : ι → ℕ)
    (hM : ∀ r ∈ s, lam r ≠ 0 → IsUCM B (M r))
    (hdef : ∀ i : Fin k,
      2 * ∑ r ∈ s, lam r * elementFreq (M r) i < ∑ r ∈ s, lam r * (M r).card) :
    ¬ IsFC B := by
  by_cases hk : k = 0
  · subst hk
    intro hFC
    let F : Finset (Finset (Fin 0 ⊕ Unit)) := Finset.univ
    have hExt : IsFCExtension B F :=
      ⟨fun _ _ _ _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩
    have hne : ∃ X ∈ F, X.Nonempty := ⟨{Sum.inr ()}, Finset.mem_univ _, ⟨Sum.inr (), by simp⟩⟩
    obtain ⟨i, _⟩ := hFC Unit F hExt hne
    exact Fin.elim0 i
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
    let Lmod : List (Finset (Finset (Fin k))) :=
      s.toList.flatMap (fun r => List.replicate (lam r) (M r))
    have hsum_map : ∀ f : Finset (Finset (Fin k)) → ℕ,
        (Lmod.map f).sum = ∑ r ∈ s, lam r * f (M r) := by
      intro f
      have h1 : ∀ l : List ι,
          ((l.flatMap (fun r => List.replicate (lam r) (M r))).map f).sum =
            (l.map (fun r => lam r * f (M r))).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
            List.sum_replicate, smul_eq_mul, ih]
      have h2 : ∀ g : ι → ℕ, (s.toList.map g).sum = ∑ r ∈ s, g r := by
        intro g
        rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]
      rw [h1 s.toList, h2]
    have hlen_pos : 0 < Lmod.length := by
      by_contra h0
      have hnil : Lmod = [] := List.eq_nil_of_length_eq_zero (by omega)
      have htot0 : ∑ r ∈ s, lam r * (M r).card = 0 := by
        rw [← hsum_map Finset.card, hnil]; simp
      have hlt := hdef ⟨0, hkpos⟩
      omega
    have hM_mem : ∀ t : Fin Lmod.length, IsUCM B (Lmod.get t) := by
      intro t
      have hmem : Lmod.get t ∈ Lmod := List.get_mem Lmod t
      rw [List.mem_flatMap] at hmem
      obtain ⟨r, hrlist, hrep⟩ := hmem
      have hr : r ∈ s := Finset.mem_toList.mp hrlist
      have hlam_ne : lam r ≠ 0 := by
        intro h0
        rw [h0, List.replicate_zero] at hrep
        exact List.not_mem_nil hrep
      rw [List.eq_of_mem_replicate hrep]
      exact hM r hr hlam_ne
    have hsum_list_fin : ∀ (l : List (Finset (Finset (Fin k)))) (f : Finset (Finset (Fin k)) → ℕ),
        ∑ t : Fin l.length, f (l.get t) = (l.map f).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.map_cons, List.sum_cons]
        change ∑ t : Fin (tl.length + 1), f ((a :: tl).get t) = f a + (tl.map f).sum
        rw [Fin.sum_univ_succ]
        simp
    have hsum_fin : ∀ f : Finset (Finset (Fin k)) → ℕ,
        ∑ t : Fin Lmod.length, f (Lmod.get t) = ∑ r ∈ s, lam r * f (M r) := by
      intro f
      rw [hsum_list_fin Lmod f, hsum_map f]
    refine not_isFC_of_farkas_ucm_list hBUC hlen_pos (fun t => Lmod.get t) hM_mem ?_
    intro i
    rw [hsum_fin (fun A => elementFreq A i), hsum_fin Finset.card]
    exact hdef i

/-! ## 5. Coordinate Permutations & Symmetry Invariance -/

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin k)` on a subset `S ⊆ Fin k`. -/
def permSet {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) : Finset (Fin k) :=
  S.map σ.toEmbedding

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin k)` on a family `F ⊆ 2^{[k]}`. -/
def permFamily {k : ℕ} (σ : Equiv.Perm (Fin k))
    (F : Finset (Finset (Fin k))) : Finset (Finset (Fin k)) :=
  F.image (permSet σ)

theorem permSet_inj {k : ℕ} (σ : Equiv.Perm (Fin k)) : Function.Injective (permSet σ) := by
  intro S T hST
  ext i
  have hmem := Finset.ext_iff.mp hST (σ i)
  simpa [permSet] using hmem

theorem permSet_union {k : ℕ} (σ : Equiv.Perm (Fin k)) (S T : Finset (Fin k)) :
    permSet σ (S ∪ T) = permSet σ S ∪ permSet σ T := by
  ext x
  simp [permSet]

theorem permSet_card {k : ℕ} (σ : Equiv.Perm (Fin k)) (S : Finset (Fin k)) :
    (permSet σ S).card = S.card :=
  Finset.card_map _

theorem permFamily_card {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : Finset (Finset (Fin k))) :
    (permFamily σ F).card = F.card :=
  Finset.card_image_of_injective F (permSet_inj σ)

theorem mem_permFamily_iff {k : ℕ} (σ : Equiv.Perm (Fin k))
    (F : Finset (Finset (Fin k))) (S : Finset (Fin k)) :
    S ∈ permFamily σ F ↔ permSet σ.symm S ∈ F := by
  unfold permFamily
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨T, hTF, rfl⟩
    have hcomp : permSet σ.symm (permSet σ T) = T := by
      ext i; simp [permSet]
    rwa [hcomp]
  · intro hS
    refine ⟨permSet σ.symm S, hS, ?_⟩
    ext i; simp [permSet]

theorem elementFreq_permFamily {k : ℕ} (σ : Equiv.Perm (Fin k))
    (F : Finset (Finset (Fin k))) (i : Fin k) :
    elementFreq (permFamily σ F) (σ i) = elementFreq F i := by
  unfold elementFreq permFamily
  refine Finset.card_bij (fun S _ => permSet σ.symm S) ?_ ?_ ?_
  · intro S hS
    have hS' := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨(mem_permFamily_iff σ F S).mp hS'.1, ?_⟩
    simpa [permSet] using hS'.2
  · intro S₁ _ S₂ _ heq
    exact permSet_inj σ.symm heq
  · intro T hT
    have hT' := Finset.mem_filter.mp hT
    refine ⟨permSet σ T, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT'.1, ?_⟩, ?_⟩
    · simpa [permSet] using hT'.2
    · ext x; simp [permSet]

theorem isFC_permFamily_iff {k : ℕ} (σ : Equiv.Perm (Fin k))
    (B : Finset (Finset (Fin k))) :
    IsFC (permFamily σ B) ↔ IsFC B := by
  have hdir : ∀ (τ : Equiv.Perm (Fin k)) (C : Finset (Finset (Fin k))),
      IsFC C → IsFC (permFamily τ C) := by
    intro τ C hFC W _ F hExt hne
    let e : Fin k ⊕ W ≃ Fin k ⊕ W := Equiv.sumCongr τ.symm (Equiv.refl W)
    let F' : Finset (Finset (Fin k ⊕ W)) := F.image (fun X => X.map e.toEmbedding)
    have hmap_inj : Function.Injective (fun X : Finset (Fin k ⊕ W) => X.map e.toEmbedding) := by
      intro X Y hXY
      ext u
      have := Finset.ext_iff.mp hXY (e u)
      simpa using this
    have hUC' : IsUnionClosed F' := by
      intro X hX Y hY
      obtain ⟨X0, hX0, rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨Y0, hY0, rfl⟩ := Finset.mem_image.mp hY
      refine Finset.mem_image.mpr ⟨X0 ∪ Y0, hExt.1 _ hX0 _ hY0, ?_⟩
      ext u; simp
    have hExt' : IsFCExtension C F' := by
      refine ⟨hUC', fun S hSC => ?_⟩
      have hmem : embedLeft (W := W) (permSet τ S) ∈ F :=
        hExt.2 (permSet τ S) (Finset.mem_image_of_mem _ hSC)
      refine Finset.mem_image.mpr ⟨embedLeft (permSet τ S), hmem, ?_⟩
      ext u
      cases u with
      | inl i =>
        simp only [Finset.mem_map, mem_embedLeft_inl, Equiv.toEmbedding_apply, e]
        constructor
        · rintro ⟨x, hx, hxe⟩
          cases x with
          | inl j =>
            simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.inl.injEq] at hxe
            rw [mem_embedLeft_inl] at hx
            unfold permSet at hx
            rw [Finset.mem_map] at hx
            obtain ⟨a, haS, haeq⟩ := hx
            simp only [Equiv.toEmbedding_apply] at haeq
            have hai : a = i := by
              rw [← hxe, ← haeq, Equiv.symm_apply_apply]
            rwa [← hai]
          | inr w => simp at hxe
        · intro hiS
          refine ⟨Sum.inl (τ i), ?_, by simp⟩
          rw [mem_embedLeft_inl]
          unfold permSet
          exact Finset.mem_map.mpr ⟨i, hiS, rfl⟩
      | inr w =>
        simp only [Finset.mem_map, not_mem_embedLeft_inr, iff_false, not_exists, not_and]
        intro x hx hxe
        cases x with
        | inl j => simp [e] at hxe
        | inr w' => exact not_mem_embedLeft_inr _ w' hx
    obtain ⟨X0, hX0F, ⟨u0, hu0⟩⟩ := hne
    have hne' : ∃ X ∈ F', X.Nonempty :=
      ⟨X0.map e.toEmbedding, Finset.mem_image_of_mem _ hX0F, ⟨e u0, by simp [hu0]⟩⟩
    obtain ⟨i, hi⟩ := hFC W F' hExt' hne'
    have hcard' : F'.card = F.card := Finset.card_image_of_injective F hmap_inj
    have hfreq' : elementFreq F' (Sum.inl i) = elementFreq F (Sum.inl (τ i)) := by
      unfold elementFreq F'
      refine Finset.card_bij (fun X _ => X.map e.symm.toEmbedding) ?_ ?_ ?_
      · intro X hX
        have hX' := Finset.mem_filter.mp hX
        obtain ⟨X0, hX0F, rfl⟩ := Finset.mem_image.mp hX'.1
        have hback : (X0.map e.toEmbedding).map e.symm.toEmbedding = X0 := by
          ext u; simp
        rw [hback]
        refine Finset.mem_filter.mpr ⟨hX0F, ?_⟩
        have hin : Sum.inl i ∈ X0.map e.toEmbedding := hX'.2
        rw [Finset.mem_map] at hin
        obtain ⟨u, huX0, hue⟩ := hin
        cases u with
        | inl j =>
          simp only [Equiv.toEmbedding_apply, e, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.inl.injEq] at hue
          have hj : j = τ i := by rw [← hue, Equiv.apply_symm_apply]
          rwa [← hj]
        | inr w => simp [e] at hue
      · intro X₁ _ X₂ _ heq
        ext u
        have := Finset.ext_iff.mp heq (e.symm u)
        simpa using this
      · intro X0 hX0
        have hX0' := Finset.mem_filter.mp hX0
        refine ⟨X0.map e.toEmbedding, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hX0'.1, ?_⟩,
          by ext u; simp⟩
        rw [Finset.mem_map]
        exact ⟨Sum.inl (τ i), hX0'.2, by simp [e]⟩
    rw [hcard', hfreq'] at hi
    exact ⟨τ i, hi⟩
  constructor
  · intro h
    have hback : permFamily σ.symm (permFamily σ B) = B := by
      ext S
      rw [mem_permFamily_iff, Equiv.symm_symm]
      rw [mem_permFamily_iff]
      have hcomp : permSet σ.symm (permSet σ S) = S := by ext i; simp [permSet]
      rw [hcomp]
    rw [← hback]
    exact hdir σ.symm (permFamily σ B) h
  · exact hdir σ B

/-! ## 6. Picard Directed-Closure Flow Duality & `BTree` Sparse Integer Flow Verifier -/

/-- **General Picard Directed-Closure Flow Soundness:**
For any vertex weight function `e : Finset (Fin k) → ℚ` and any non-negative flow
`f : Finset (Fin k) → Finset (Fin k) → ℚ` supported on closure arcs of `B`
(`f S T ≠ 0 → ∀ A ∈ Mod(B), S ∈ A → T ∈ A`), if `0 ≤ e S + ∑_T f S T - ∑_T f T S`
at every vertex `S`, then `0 ≤ ∑ S ∈ A, e S` for every `A ∈ Mod(B)`. -/
theorem sum_excess_nonneg_of_picardFlow {k : ℕ} {B : Finset (Finset (Fin k))}
    (e : Finset (Fin k) → ℚ) (f : Finset (Fin k) → Finset (Fin k) → ℚ)
    (hf_nonneg : ∀ S T, 0 ≤ f S T)
    (hf_arc : ∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A)
    (hbal : ∀ S, 0 ≤ e S + (∑ T, f S T) - (∑ T, f T S))
    {A : Finset (Finset (Fin k))} (hA : IsMod B A) :
    0 ≤ ∑ S ∈ A, e S := by
  have hsum_bal : 0 ≤ ∑ S ∈ A, (e S + (∑ T, f S T) - (∑ T, f T S)) :=
    Finset.sum_nonneg fun S _ => hbal S
  have hsplit : ∀ g : Finset (Fin k) → ℚ,
      ∑ T : Finset (Fin k), g T = (∑ T ∈ A, g T) + (∑ T ∈ Aᶜ, g T) := by
    intro g
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hout : ∑ S ∈ A, ∑ T, f S T =
      (∑ S ∈ A, ∑ T ∈ A, f S T) + (∑ S ∈ A, ∑ T ∈ Aᶜ, f S T) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hin : ∑ S ∈ A, ∑ T, f T S =
      (∑ S ∈ A, ∑ T ∈ A, f T S) + (∑ S ∈ A, ∑ T ∈ Aᶜ, f T S) := by
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hout_zero : ∑ S ∈ A, ∑ T ∈ Aᶜ, f S T = 0 := by
    refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun T hT => ?_
    by_contra hne
    exact (Finset.mem_compl.mp hT) (hf_arc S T hne A hA hS)
  have hdiag : ∑ S ∈ A, ∑ T ∈ A, f S T = ∑ S ∈ A, ∑ T ∈ A, f T S :=
    Finset.sum_comm
  have hin_nonneg : 0 ≤ ∑ S ∈ A, ∑ T ∈ Aᶜ, f T S :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hf_nonneg _ _
  have hexpand : ∑ S ∈ A, (e S + (∑ T, f S T) - (∑ T, f T S)) =
      (∑ S ∈ A, e S) - (∑ S ∈ A, ∑ T ∈ Aᶜ, f T S) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hout, hin, hout_zero, add_zero, hdiag]
    ring
  linarith

/-- Specialization of `sum_excess_nonneg_of_picardFlow` to certify `ModLowerBound B τ`. -/
theorem modLowerBound_of_picardFlow {k : ℕ} {B : Finset (Finset (Fin k))}
    (w : Fin k → ℚ) (hw : IsWeightSimplex w) (τ : ℚ)
    (f : Finset (Fin k) → Finset (Fin k) → ℚ)
    (hf_nonneg : ∀ S T, 0 ≤ f S T)
    (hf_arc : ∀ S T, f S T ≠ 0 → ∀ A, IsMod B A → S ∈ A → T ∈ A)
    (hbal : ∀ S, 0 ≤ (setWeight w S - τ) + (∑ T, f S T) - (∑ T, f T S)) :
    ModLowerBound B τ := by
  refine ⟨w, hw, fun A hA => ?_⟩
  have h0 := sum_excess_nonneg_of_picardFlow (fun S => setWeight w S - τ) f hf_nonneg hf_arc hbal hA
  rw [Finset.sum_sub_distrib, ← weightedFreqSum_eq_sum_setWeight, Finset.sum_const, nsmul_eq_mul] at h0
  linarith

/-! ### Bitmask Encoding & Depth-`k` Binary-Tree (`BTree`) Sparse Integer Flow Verifier -/

/-- Decode a natural-number bitmask `m` into a subset of `Fin k`. -/
def finsetOfMask (k m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k => Nat.testBit m i.1)

/-- Encode a subset `S ⊆ Fin k` as its natural-number bitmask `∑_{i ∈ S} 2^i`. -/
def maskOfFinset {k : ℕ} (S : Finset (Fin k)) : ℕ :=
  ∑ i ∈ S, 2 ^ i.1

theorem mem_finsetOfMask {k m : ℕ} {i : Fin k} :
    i ∈ finsetOfMask k m ↔ Nat.testBit m i.1 = true := by
  simp [finsetOfMask]

theorem maskOfFinset_lt {k : ℕ} (S : Finset (Fin k)) : maskOfFinset S < 2 ^ k := by
  have hle : maskOfFinset S ≤ ∑ i : Fin k, 2 ^ i.1 :=
    Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum : ∀ n : ℕ, ∑ i : Fin n, 2 ^ i.1 = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ']
      omega
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have := hsum k
  omega

theorem testBit_maskOfFinset : ∀ {k : ℕ} (S : Finset (Fin k)) (j : ℕ),
    Nat.testBit (maskOfFinset S) j =
      if h : j < k then decide (⟨j, h⟩ ∈ S) else false
  | 0, S, j => by
    have hS : S = ∅ := by ext i; exact Fin.elim0 i
    subst hS
    simp [maskOfFinset]
  | n + 1, S, j => by
    let S0 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.castSucc ∈ S)
    have hsplit : maskOfFinset S = maskOfFinset S0 + if Fin.last n ∈ S then 2 ^ n else 0 := by
      unfold maskOfFinset
      have hsumS : ∑ i ∈ S, 2 ^ i.1 = ∑ i : Fin (n + 1), if i ∈ S then 2 ^ i.1 else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext i; simp
      rw [hsumS, Fin.sum_univ_castSucc]
      congr 1
      · have hsumS0 : ∑ i ∈ S0, 2 ^ i.1 = ∑ i : Fin n, if i ∈ S0 then 2 ^ i.1 else 0 := by
          rw [← Finset.sum_filter]
          congr 1; ext i; simp
        rw [hsumS0]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [S0]
    rw [hsplit]
    have hlt0 : maskOfFinset S0 < 2 ^ n := maskOfFinset_lt S0
    by_cases hlast : Fin.last n ∈ S
    · simp only [hlast, ↓reduceIte]
      by_cases hjn : j < n
      · have hjlt : j < n + 1 := by omega
        have hdiv : (maskOfFinset S0 + 2 ^ n) / 2 ^ j = maskOfFinset S0 / 2 ^ j + 2 ^ (n - j) := by
          have hpow : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by
            rw [← pow_add, Nat.sub_add_cancel (le_of_lt hjn)]
          rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
        have heven : 2 ^ (n - j) % 2 = 0 := by
          obtain ⟨m, hm⟩ : ∃ m, n - j = m + 1 := ⟨n - j - 1, by omega⟩
          rw [hm, pow_succ']
          omega
        have hmod : ((maskOfFinset S0 / 2 ^ j + 2 ^ (n - j)) % 2) =
            (maskOfFinset S0 / 2 ^ j) % 2 := by omega
        have htb' : Nat.testBit (maskOfFinset S0 + 2 ^ n) j = Nat.testBit (maskOfFinset S0) j := by
          rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hdiv,
            Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
        rw [htb', testBit_maskOfFinset S0 j]
        simp only [hjn, hjlt, ↓reduceDIte, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      · by_cases hjeq : j = n
        · subst hjeq
          have hjlt : j < j + 1 := Nat.lt_succ_self j
          simp only [hjlt, ↓reduceDIte]
          have hfin : (⟨j, hjlt⟩ : Fin (j + 1)) = Fin.last j := rfl
          rw [hfin]
          simp only [hlast, decide_true]
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hdiv : (maskOfFinset S0 + 2 ^ j) / 2 ^ j = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt0]
          rw [hdiv]
          rfl
        · have hjgt : ¬ j < n + 1 := by omega
          simp only [hjgt, ↓reduceDIte]
          apply Nat.testBit_lt_two_pow
          have hbound : maskOfFinset S0 + 2 ^ n < 2 ^ (n + 1) := by rw [pow_succ']; omega
          exact lt_of_lt_of_le hbound (Nat.pow_le_pow_right (by omega) (by omega))
    · simp only [hlast, ↓reduceIte, add_zero]
      rw [testBit_maskOfFinset S0 j]
      by_cases hjn : j < n
      · have hjlt : j < n + 1 := by omega
        simp only [hjn, hjlt, ↓reduceDIte, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      · by_cases hjeq : j = n
        · subst hjeq
          have hjlt : j < j + 1 := Nat.lt_succ_self j
          have hfin : (⟨j, hjlt⟩ : Fin (j + 1)) = Fin.last j := rfl
          simp [hjlt, hfin, hlast]
        · have hjgt : ¬ j < n + 1 := by omega
          simp [hjn, hjgt]

theorem finsetOfMask_maskOfFinset {k : ℕ} (S : Finset (Fin k)) :
    finsetOfMask k (maskOfFinset S) = S := by
  ext i
  rw [mem_finsetOfMask, testBit_maskOfFinset]
  simp [i.isLt]

theorem maskOfFinset_finsetOfMask {k m : ℕ} (hm : m < 2 ^ k) :
    maskOfFinset (finsetOfMask k m) = m := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOfFinset]
  by_cases hj : j < k
  · simp [hj, mem_finsetOfMask]
  · simp only [hj, ↓reduceDIte]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))

theorem maskOfFinset_inj {k : ℕ} : Function.Injective (maskOfFinset (k := k)) := by
  intro S T h
  have := congrArg (finsetOfMask k) h
  rwa [finsetOfMask_maskOfFinset, finsetOfMask_maskOfFinset] at this

theorem maskOfFinset_union {k : ℕ} (S T : Finset (Fin k)) :
    maskOfFinset (S ∪ T) = maskOfFinset S ||| maskOfFinset T := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_maskOfFinset, testBit_maskOfFinset, testBit_maskOfFinset]
  by_cases hj : j < k
  · simp [hj, Finset.mem_union]
  · simp [hj]

theorem or_lt_two_pow {k a b : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a ||| b) < 2 ^ k := by
  rw [← maskOfFinset_finsetOfMask ha, ← maskOfFinset_finsetOfMask hb, ← maskOfFinset_union]
  exact maskOfFinset_lt _

/-- Sparse binary tree of depth `n` storing up to `2^n` integer balances for fast `O(n)`
pure-kernel reduction of sparse Picard flow verifications. -/
inductive BTree : ℕ → Type
  | zero : {n : ℕ} → BTree n
  | leaf : ℤ → BTree 0
  | node : {n : ℕ} → BTree n → BTree n → BTree (n + 1)

/-- Lookup the value stored at bit-index `m` in a depth-`n` `BTree`. -/
def BTree.get : {n : ℕ} → BTree n → ℕ → ℤ
  | _, .zero, _ => 0
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, m => if m % 2 = 0 then l.get (m / 2) else r.get (m / 2)

/-- Add `δ` to the leaf at bit-index `m` in a depth-`n` `BTree` in `O(n)` steps. -/
def BTree.addAt : {n : ℕ} → BTree n → ℕ → ℤ → BTree n
  | 0, .zero, _, δ => .leaf δ
  | n + 1, .zero, m, δ =>
      if m % 2 = 0 then .node ((BTree.zero (n := n)).addAt (m / 2) δ) .zero
      else .node .zero ((BTree.zero (n := n)).addAt (m / 2) δ)
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | _ + 1, .node l r, m, δ =>
      if m % 2 = 0 then .node (l.addAt (m / 2) δ) r
      else .node l (r.addAt (m / 2) δ)

/-- Pointwise addition of two depth-`n` `BTree`s, skipping `.zero` subtrees in `O(1)`. -/
def BTree.mergeAdd : {n : ℕ} → BTree n → BTree n → BTree n
  | _, .zero, t => t
  | _, t, .zero => t
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l₁ r₁, .node l₂ r₂ => .node (l₁.mergeAdd l₂) (r₁.mergeAdd r₂)

/-- Build a depth-`n` `BTree` initialized from `f : ℕ → ℤ`. -/
def BTree.ofFn : (n : ℕ) → (ℕ → ℤ) → BTree n
  | 0, f => .leaf (f 0)
  | n + 1, f =>
      .node (BTree.ofFn n (fun m => f (2 * m))) (BTree.ofFn n (fun m => f (2 * m + 1)))

/-- Check whether every leaf of a `BTree` is non-negative. -/
def BTree.allNonneg : {n : ℕ} → BTree n → Bool
  | _, .zero => true
  | 0, .leaf v => decide (0 ≤ v)
  | _ + 1, .node l r => l.allNonneg && r.allNonneg

theorem BTree.get_ofFn : ∀ {n : ℕ} (f : ℕ → ℤ) (m : ℕ), m < 2 ^ n →
    (BTree.ofFn n f).get m = f m
  | 0, f, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; rfl
  | n + 1, f, m, hm => by
    simp only [BTree.ofFn, BTree.get]
    split_ifs with hmod
    · rw [BTree.get_ofFn (fun x => f (2 * x)) (m / 2) (by rw [pow_succ'] at hm; omega)]
      congr 1; omega
    · rw [BTree.get_ofFn (fun x => f (2 * x + 1)) (m / 2) (by rw [pow_succ'] at hm; omega)]
      congr 1; omega

theorem BTree.get_addAt : ∀ {n : ℕ} (t : BTree n) (m x : ℕ), m < 2 ^ n → x < 2 ^ n →
    ∀ δ : ℤ, (t.addAt m δ).get x = t.get x + if x = m then δ else 0
  | 0, .zero, m, x, hm, hx, δ => by
    have hm0 : m = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hm0; subst hx0
    simp [BTree.addAt, BTree.get]
  | n + 1, .zero, m, x, hm, hx, δ => by
    simp only [BTree.addAt, BTree.get]
    have hm' : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hx' : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    by_cases hmodm : m % 2 = 0 <;> by_cases hmodx : x % 2 = 0
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      rw [BTree.get_addAt (BTree.zero (n := n)) (m / 2) (x / 2) hm' hx' δ]
      have heq : (x / 2 = m / 2) ↔ (x = m) := by omega
      simp [BTree.get, heq]
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      have hne : x ≠ m := by omega
      simp [hne]
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      have hne : x ≠ m := by omega
      simp [hne]
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      rw [BTree.get_addAt (BTree.zero (n := n)) (m / 2) (x / 2) hm' hx' δ]
      have heq : (x / 2 = m / 2) ↔ (x = m) := by omega
      simp [BTree.get, heq]
  | 0, .leaf v, m, x, hm, hx, δ => by
    have hm0 : m = 0 := by omega
    have hx0 : x = 0 := by omega
    subst hm0; subst hx0
    simp [BTree.addAt, BTree.get]
  | n + 1, .node l r, m, x, hm, hx, δ => by
    simp only [BTree.addAt, BTree.get]
    have hm' : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
    have hx' : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    by_cases hmodm : m % 2 = 0 <;> by_cases hmodx : x % 2 = 0
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      rw [BTree.get_addAt l (m / 2) (x / 2) hm' hx' δ]
      have heq : (x / 2 = m / 2) ↔ (x = m) := by omega
      simp [heq]
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      have hne : x ≠ m := by omega
      simp [hne]
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      have hne : x ≠ m := by omega
      simp [hne]
    · simp only [hmodm, hmodx, ↓reduceIte, BTree.get]
      rw [BTree.get_addAt r (m / 2) (x / 2) hm' hx' δ]
      have heq : (x / 2 = m / 2) ↔ (x = m) := by omega
      simp [heq]

theorem BTree.get_mergeAdd : ∀ {n : ℕ} (t₁ t₂ : BTree n) (m : ℕ),
    (t₁.mergeAdd t₂).get m = t₁.get m + t₂.get m
  | _, .zero, t₂, m => by simp [BTree.mergeAdd, BTree.get]
  | _, .leaf a, .zero, m => by simp [BTree.mergeAdd, BTree.get]
  | _, .node l₁ r₁, .zero, m => by simp [BTree.mergeAdd, BTree.get]
  | 0, .leaf a, .leaf b, m => by simp [BTree.mergeAdd, BTree.get]
  | _ + 1, .node l₁ r₁, .node l₂ r₂, m => by
    simp only [BTree.mergeAdd, BTree.get]
    split_ifs
    · exact BTree.get_mergeAdd l₁ l₂ (m / 2)
    · exact BTree.get_mergeAdd r₁ r₂ (m / 2)

theorem BTree.allNonneg_eq_true_iff : ∀ {n : ℕ} (t : BTree n),
    t.allNonneg = true ↔ ∀ m < 2 ^ n, 0 ≤ t.get m
  | _, .zero => by
    simp [BTree.allNonneg, BTree.get]
  | 0, .leaf v => by
    simp only [BTree.allNonneg, BTree.get, decide_eq_true_eq]
    constructor
    · intro hv _ _; exact hv
    · intro h; exact h 0 (by omega)
  | n + 1, .node l r => by
    simp only [BTree.allNonneg, Bool.and_eq_true, BTree.get]
    rw [BTree.allNonneg_eq_true_iff l, BTree.allNonneg_eq_true_iff r]
    constructor
    · rintro ⟨hl, hr⟩ m hm
      have hm' : m / 2 < 2 ^ n := by rw [pow_succ'] at hm; omega
      split_ifs
      · exact hl (m / 2) hm'
      · exact hr (m / 2) hm'
    · intro h
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · have h1 := h (2 * m) (by rw [pow_succ']; omega)
        simpa [Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)] using h1
      · have h1 := h (2 * m + 1) (by rw [pow_succ']; omega)
        have hmod : (2 * m + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * m + 1) / 2 = m := by omega
        simpa [hmod, hdiv] using h1

/-- Apply a list of sparse integer closure-flow arcs `(u, genIdx, flow)` to a balance `BTree`. -/
def applySparseArcs {k : ℕ} (gens : List ℕ) (arcs : List (ℕ × ℕ × ℕ)) (t : BTree k) : BTree k :=
  arcs.foldl (fun acc arc =>
    match gens[arc.2.1]? with
    | some g =>
      let u := arc.1
      let v := u ||| g
      let c : ℤ := (arc.2.2 : ℤ)
      (acc.addAt u c).addAt v (-c)
    | none => acc) t

/-- Pure-kernel Boolean checker for sparse integer Picard flow certificates. -/
def verifySparsePicardFlow (k : ℕ) (eInt : ℕ → ℤ) (gens : List ℕ)
    (arcs : List (ℕ × ℕ × ℕ)) : Bool :=
  gens.all (fun g => decide (g < 2 ^ k)) &&
  arcs.all (fun arc => decide (arc.1 < 2 ^ k)) &&
  (applySparseArcs gens arcs (BTree.ofFn k eInt)).allNonneg

/-- Helper lemma: applying any list of valid closure-flow arcs to any `BTree` cannot increase
its sum over a `gens`-closed family `A`. -/
theorem sum_applySparseArcs_le {k : ℕ} (gens : List ℕ)
    (hgens : ∀ g ∈ gens, g < 2 ^ k)
    {A : Finset (Finset (Fin k))}
    (hclosed : ∀ g ∈ gens, ∀ S ∈ A, S ∪ finsetOfMask k g ∈ A)
    (arcs : List (ℕ × ℕ × ℕ)) (harcs : ∀ arc ∈ arcs, arc.1 < 2 ^ k) (t : BTree k) :
    ∑ S ∈ A, (applySparseArcs gens arcs t).get (maskOfFinset S) ≤
      ∑ S ∈ A, t.get (maskOfFinset S) := by
  have hstep : ∀ (t : BTree k) (arc : ℕ × ℕ × ℕ), arc.1 < 2 ^ k →
      ∑ S ∈ A, (match gens[arc.2.1]? with
        | some g => ((t.addAt arc.1 (arc.2.2 : ℤ)).addAt (arc.1 ||| g) (-(arc.2.2 : ℤ)))
        | none => t).get (maskOfFinset S) ≤
      ∑ S ∈ A, t.get (maskOfFinset S) := by
    intro t ⟨u, gi, c⟩ hu
    cases hget : gens[gi]? with
    | none => exact le_rfl
    | some g =>
      have hg_mem : g ∈ gens := List.mem_of_getElem? hget
      have hg_lt : g < 2 ^ k := hgens g hg_mem
      have hv_lt : (u ||| g) < 2 ^ k := or_lt_two_pow hu hg_lt
      have hterm : ∀ S ∈ A,
          ((t.addAt u (c : ℤ)).addAt (u ||| g) (-(c : ℤ))).get (maskOfFinset S) =
          t.get (maskOfFinset S) +
            (if maskOfFinset S = u then (c : ℤ) else 0) +
            (if maskOfFinset S = (u ||| g) then -(c : ℤ) else 0) := by
        intro S _
        rw [BTree.get_addAt _ (u ||| g) (maskOfFinset S) hv_lt (maskOfFinset_lt S),
          BTree.get_addAt _ u (maskOfFinset S) hu (maskOfFinset_lt S)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hsum_eq : ∀ (m : ℕ) (hm : m < 2 ^ k) (δ : ℤ),
          ∑ S ∈ A, (if maskOfFinset S = m then δ else 0) =
            if finsetOfMask k m ∈ A then δ else 0 := by
        intro m hm δ
        have hiff : ∀ S : Finset (Fin k), maskOfFinset S = m ↔ S = finsetOfMask k m := fun S => by
          constructor
          · intro h; rw [← h, finsetOfMask_maskOfFinset]
          · rintro rfl; exact maskOfFinset_finsetOfMask hm
        simp_rw [hiff]
        rw [Finset.sum_ite_eq']
      rw [hsum_eq u hu (c : ℤ), hsum_eq (u ||| g) hv_lt (-(c : ℤ))]
      have hfm_or : finsetOfMask k (u ||| g) = finsetOfMask k u ∪ finsetOfMask k g := by
        apply maskOfFinset_inj
        rw [maskOfFinset_finsetOfMask hv_lt, maskOfFinset_union,
          maskOfFinset_finsetOfMask hu, maskOfFinset_finsetOfMask hg_lt]
      rw [hfm_or]
      by_cases hSu : finsetOfMask k u ∈ A
      · have hSv : finsetOfMask k u ∪ finsetOfMask k g ∈ A := hclosed g hg_mem _ hSu
        simp [hSu, hSv]
      · by_cases hSv : finsetOfMask k u ∪ finsetOfMask k g ∈ A
        · simp only [hSu, hSv, ↓reduceIte]
          have hc : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg c
          linarith
        · simp [hSu, hSv]
  induction arcs generalizing t with
  | nil => exact le_rfl
  | cons hd tl ih =>
    have hhd : hd.1 < 2 ^ k := harcs hd (List.mem_cons_self ..)
    have htl : ∀ arc ∈ tl, arc.1 < 2 ^ k := fun arc harc => harcs arc (List.mem_cons_of_mem _ harc)
    exact le_trans (ih htl _) (hstep t hd hhd)

/-- **Soundness of the `BTree` Sparse Integer Picard Flow Verifier:**
If `verifySparsePicardFlow k eInt gens arcs = true`, then for EVERY family
`A : Finset (Finset (Fin k))` closed under taking unions with the generators in `gens`,
we have `0 ≤ ∑ S ∈ A, eInt (maskOfFinset S)`. -/
theorem sum_eInt_nonneg_of_verifySparsePicardFlow {k : ℕ} (eInt : ℕ → ℤ)
    (gens : List ℕ) (arcs : List (ℕ × ℕ × ℕ))
    (hver : verifySparsePicardFlow k eInt gens arcs = true)
    {A : Finset (Finset (Fin k))}
    (hclosed : ∀ g ∈ gens, ∀ S ∈ A, S ∪ finsetOfMask k g ∈ A) :
    0 ≤ ∑ S ∈ A, eInt (maskOfFinset S) := by
  unfold verifySparsePicardFlow at hver
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨⟨hgens, harcs⟩, hall⟩
  have hfinal_nonneg : 0 ≤ ∑ S ∈ A, (applySparseArcs gens arcs (BTree.ofFn k eInt)).get
      (maskOfFinset S) := by
    refine Finset.sum_nonneg fun S _ => ?_
    exact (BTree.allNonneg_eq_true_iff _).mp hall (maskOfFinset S) (maskOfFinset_lt S)
  have hle := sum_applySparseArcs_le gens hgens hclosed arcs harcs (BTree.ofFn k eInt)
  have hinit : ∑ S ∈ A, (BTree.ofFn k eInt).get (maskOfFinset S) =
      ∑ S ∈ A, eInt (maskOfFinset S) :=
    Finset.sum_congr rfl fun S _ => BTree.get_ofFn eInt (maskOfFinset S) (maskOfFinset_lt S)
  linarith

/-- Balanced binary tree of sparse integer flow arc chunks to keep pure-kernel WHNF reduction
depth `O(log |arcs| + chunkSize)` even for `k = 9` (`452`-arc) Picard flow certificates. -/
inductive ArcTree where
  | leaf : List (ℕ × ℕ × ℕ) → ArcTree
  | branch : ArcTree → ArcTree → ArcTree

/-- Check that every arc source mask in an `ArcTree` is `< 2^k`. -/
def ArcTree.allLt (k : ℕ) : ArcTree → Bool
  | .leaf arcs => arcs.all (fun arc => decide (arc.1 < 2 ^ k))
  | .branch l r => l.allLt k && r.allLt k

/-- Evaluate an `ArcTree` into a sparse delta `BTree k` by merging chunk deltas. -/
def ArcTree.eval (k : ℕ) (gens : List ℕ) : ArcTree → BTree k
  | .leaf arcs => applySparseArcs gens arcs (BTree.zero (n := k))
  | .branch l r => (l.eval k gens).mergeAdd (r.eval k gens)

/-- Pure-kernel Boolean checker for chunked `ArcTree` sparse integer Picard flow certificates. -/
def verifyArcTreePicardFlow (k : ℕ) (eInt : ℕ → ℤ) (gens : List ℕ) (tree : ArcTree) : Bool :=
  gens.all (fun g => decide (g < 2 ^ k)) &&
  tree.allLt k &&
  ((BTree.ofFn k eInt).mergeAdd (tree.eval k gens)).allNonneg

/-- **Soundness of the Balanced `ArcTree` Sparse Integer Picard Flow Verifier:**
If `verifyArcTreePicardFlow k eInt gens tree = true`, then for EVERY `gens`-closed family `A`,
`0 ≤ ∑ S ∈ A, eInt (maskOfFinset S)`. -/
theorem sum_eInt_nonneg_of_verifyArcTreePicardFlow {k : ℕ} (eInt : ℕ → ℤ)
    (gens : List ℕ) (tree : ArcTree)
    (hver : verifyArcTreePicardFlow k eInt gens tree = true)
    {A : Finset (Finset (Fin k))}
    (hclosed : ∀ g ∈ gens, ∀ S ∈ A, S ∪ finsetOfMask k g ∈ A) :
    0 ≤ ∑ S ∈ A, eInt (maskOfFinset S) := by
  unfold verifyArcTreePicardFlow at hver
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hver
  rcases hver with ⟨⟨hgens, hallLt⟩, hall⟩
  have heval_nonpos : ∀ t : ArcTree, t.allLt k = true →
      ∑ S ∈ A, (t.eval k gens).get (maskOfFinset S) ≤ 0 := by
    intro t
    induction t with
    | leaf arcs =>
      intro hlt
      simp only [ArcTree.allLt, List.all_eq_true, decide_eq_true_eq] at hlt
      have hle := sum_applySparseArcs_le gens hgens hclosed arcs hlt (BTree.zero (n := k))
      have hz : ∑ S ∈ A, (BTree.zero (n := k)).get (maskOfFinset S) = 0 := by
        simp [BTree.get]
      simp only [ArcTree.eval]
      linarith
    | branch l r ihl ihr =>
      intro hlt
      simp only [ArcTree.allLt, Bool.and_eq_true] at hlt
      have hl := ihl hlt.1
      have hr := ihr hlt.2
      simp only [ArcTree.eval, BTree.get_mergeAdd, Finset.sum_add_distrib]
      linarith
  have hfinal_nonneg : 0 ≤ ∑ S ∈ A,
      ((BTree.ofFn k eInt).mergeAdd (tree.eval k gens)).get (maskOfFinset S) := by
    refine Finset.sum_nonneg fun S _ => ?_
    exact (BTree.allNonneg_eq_true_iff _).mp hall (maskOfFinset S) (maskOfFinset_lt S)
  simp only [BTree.get_mergeAdd, Finset.sum_add_distrib] at hfinal_nonneg
  have hinit : ∑ S ∈ A, (BTree.ofFn k eInt).get (maskOfFinset S) =
      ∑ S ∈ A, eInt (maskOfFinset S) :=
    Finset.sum_congr rfl fun S _ => BTree.get_ofFn eInt (maskOfFinset S) (maskOfFinset_lt S)
  have hdelta := heval_nonpos tree hallLt
  linarith

/-- Sum all leaf entries of a depth-`n` `BTree` in depth `n` pure-kernel recursion. -/
def BTree.sum : {n : ℕ} → BTree n → ℤ
  | _, .zero => 0
  | 0, .leaf v => v
  | _ + 1, .node l r => l.sum + r.sum

theorem BTree.sum_ofFn_range : ∀ (n : ℕ) (f : ℕ → ℤ),
    (BTree.ofFn n f).sum = ∑ m ∈ Finset.range (2 ^ n), f m
  | 0, f => by simp [BTree.ofFn, BTree.sum]
  | n + 1, f => by
    simp only [BTree.ofFn, BTree.sum]
    rw [BTree.sum_ofFn_range n (fun m => f (2 * m)),
      BTree.sum_ofFn_range n (fun m => f (2 * m + 1))]
    let ev := (Finset.range (2 ^ n)).image (fun m => 2 * m)
    let od := (Finset.range (2 ^ n)).image (fun m => 2 * m + 1)
    have hpart : Finset.range (2 ^ (n + 1)) = ev ∪ od := by
      ext m
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image, ev, od]
      rw [pow_succ']
      constructor
      · intro hm
        by_cases hmod : m % 2 = 0
        · left; exact ⟨m / 2, by omega, by omega⟩
        · right; exact ⟨m / 2, by omega, by omega⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
    have hdisj : Disjoint ev od := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
      omega
    rw [hpart, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega)]

theorem BTree.sum_ofFn_finset (n : ℕ) (f : ℕ → ℤ) :
    (BTree.ofFn n f).sum = ∑ S : Finset (Fin n), f (maskOfFinset S) := by
  rw [BTree.sum_ofFn_range]
  symm
  refine Finset.sum_bij (fun S _ => maskOfFinset S) ?_ ?_ ?_ ?_
  · intro S _; exact Finset.mem_range.mpr (maskOfFinset_lt S)
  · intro S₁ _ S₂ _ h; exact maskOfFinset_inj h
  · intro m hm
    exact ⟨finsetOfMask n m, Finset.mem_univ _, maskOfFinset_finsetOfMask (Finset.mem_range.mp hm)⟩
  · intro _ _; rfl

/-- Equivalence of `IsFC` under passing to any union-closure (with optional `∅`). -/
theorem isFC_iff_of_generated {k : ℕ} {B_raw B : Finset (Finset (Fin k))}
    (hsub : B_raw ⊆ B)
    (hgen : ∀ (F : Finset (Finset (Fin k))), IsUnionClosed F → ∅ ∈ F → B_raw ⊆ F → B ⊆ F) :
    IsFC B_raw ↔ IsFC B := by
  constructor
  · exact isFC_mono hsub
  · intro hFC
    rw [← isFC_insert_empty_iff B_raw]
    intro W _ F hExt hne
    have hmem : ∀ S ∈ B, embedLeft (W := W) S ∈ F := by
      have h0F : (∅ : Finset (Fin k ⊕ W)) ∈ F := by
        simpa [embedLeft_empty] using hExt.2 ∅ (Finset.mem_insert_self _ _)
      have hfib0_UC : IsUnionClosed (fiber F ∅) := by
        intro A hA C hC
        rw [mem_fiber_iff] at hA hC ⊢
        have hu := hExt.1 _ hA _ hC
        rwa [disjSum_union_disjSum, Finset.union_empty] at hu
      have hfib0_0 : ∅ ∈ fiber F ∅ := by
        rw [mem_fiber_iff]
        simpa [disjSum_empty_eq_embedLeft, embedLeft_empty] using h0F
      have hfib0_sub : B_raw ⊆ fiber F ∅ := fun S hS => by
        rw [mem_fiber_iff, disjSum_empty_eq_embedLeft]
        exact hExt.2 S (Finset.mem_insert_of_mem hS)
      intro S hSB
      rw [← disjSum_empty_eq_embedLeft, ← mem_fiber_iff]
      exact hgen (fiber F ∅) hfib0_UC hfib0_0 hfib0_sub hSB
    exact hFC W F ⟨hExt.1, hmem⟩ hne

/-- Pure-kernel bit-count of the lowest `k` bits of `m`. -/
def natPopcount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (m % 2) + natPopcount k (m / 2)

theorem natPopcount_eq_card_finsetOfMask : ∀ (k m : ℕ),
    natPopcount k m = (finsetOfMask k m).card
  | 0, m => by
    simp [natPopcount, finsetOfMask]
  | k + 1, m => by
    unfold natPopcount
    rw [natPopcount_eq_card_finsetOfMask k (m / 2)]
    have hsplit : (finsetOfMask (k + 1) m).card =
        (if Nat.testBit m 0 = true then 1 else 0) +
        ((finsetOfMask k (m / 2)).map ⟨Fin.succ, Fin.succ_injective k⟩).card := by
      have hset : finsetOfMask (k + 1) m =
          (if Nat.testBit m 0 = true then {(0 : Fin (k + 1))} else ∅) ∪
          (finsetOfMask k (m / 2)).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp only [mem_finsetOfMask, Fin.val_zero, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro h0
            left; simp [h0]
          · rintro (h0 | ⟨a, _, ha⟩)
            · split_ifs at h0 with hb
              · exact hb
              · exact absurd h0 (Finset.notMem_empty _)
            · exact absurd ha (Fin.succ_ne_zero a)
        · intro j
          simp only [mem_finsetOfMask, Fin.val_succ, Finset.mem_union, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          have hne0 : j.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero j
          have hnot0 : j.succ ∉ (if Nat.testBit m 0 = true then {(0 : Fin (k + 1))} else (∅ : Finset (Fin (k + 1)))) := by
            split_ifs <;> simp [hne0]
          simp only [hnot0, false_or]
          constructor
          · intro hbit
            refine ⟨j, ?_, rfl⟩
            simpa [Nat.testBit_succ] using hbit
          · rintro ⟨a, ha, haeq⟩
            have haj : a = j := Fin.succ_injective k haeq
            subst haj
            simpa [Nat.testBit_succ] using ha
      rw [hset, Finset.card_union_of_disjoint]
      · congr 1
        split_ifs <;> simp
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx2
        split_ifs at hx1 with h0
        · exact Fin.succ_ne_zero a (Finset.mem_singleton.mp hx1)
        · exact Finset.notMem_empty _ hx1
    rw [hsplit, Finset.card_map]
    congr 1
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;> simp [hm]

theorem natPopcount_maskOfFinset {k : ℕ} (S : Finset (Fin k)) :
    natPopcount k (maskOfFinset S) = S.card := by
  rw [natPopcount_eq_card_finsetOfMask, finsetOfMask_maskOfFinset]

end FranklUnionClosed

