/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.External.BrunnMinkowski
public import FreeFermionEntanglement.Proofs.LatticeCore
public import FreeFermionEntanglement.Proofs.LogScale

import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact

/-!
# Fixed Fermi Sea on the Lattice: Section 6 (`Theorem 1.5(b)` and `Theorem 1.5(c)`)
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.LatticeFixedSea

open MeasureTheory Set
open FreeFermionEntanglement.Proofs.LatticeCore
open FreeFermionEntanglement.Proofs.LogScale
open scoped Pointwise ENNReal

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-! ### 1. Exact boundary-edge cardinality (`boundaryEdges_card_eq`) -/

private lemma filter_notMem_add_eq_sdiff {d : ℕ} (A : Finset (Zd d)) (s : Zd d) :
    A.filter (fun x => x + s ∉ A) = A \ A.image (fun y => y + (-s)) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨hx, hxs⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, hys⟩
    apply hxs
    have hyx : y = x + s := by
      funext i
      have hi := congr_fun hys i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢
      omega
    rwa [← hyx]
  · rintro ⟨hx, hny⟩
    refine ⟨hx, fun hxs => hny ⟨x + s, hxs, ?_⟩⟩
    funext i
    simp only [Pi.add_apply, Pi.neg_apply]
    omega

private lemma card_filter_notMem_add {d : ℕ} (A : Finset (Zd d)) (s : Zd d) :
    (A.filter (fun x => x + s ∉ A)).card = phi_lat A s := by
  rw [filter_notMem_add_eq_sdiff, ← phi_lat_neg A s]
  rfl

theorem boundaryEdges_card_eq {d : ℕ} (A : Finset (Zd d)) :
    (boundaryEdges A).card = 2 * ∑ i : Fin d, phi_lat A (Pi.single i (1 : ℤ)) := by
  let f : Zd d × Zd d → Zd d × Zd d := fun p => (p.1, p.1 + p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨x₁, s₁⟩ ⟨x₂, s₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, h2⟩
    exact Prod.ext rfl (add_left_cancel h2)
  unfold boundaryEdges
  rw [Finset.filter_image, Finset.card_image_of_injective _ hf_inj,
    Finset.card_filter, Finset.sum_product_right]
  have h_inner : ∀ s : Zd d, (∑ x ∈ A, if x + s ∉ A then 1 else 0) = phi_lat A s := by
    intro s
    rw [← Finset.card_filter, card_filter_notMem_add]
  simp_rw [h_inner]
  unfold unitSteps
  have h_disj : Disjoint
      ((Finset.univ : Finset (Fin d)).image (fun i => (Pi.single i (1 : ℤ) : Zd d)))
      ((Finset.univ : Finset (Fin d)).image (fun i => (Pi.single i (-1 : ℤ) : Zd d))) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_image] at hs1 hs2
    rcases hs1 with ⟨i, -, rfl⟩
    rcases hs2 with ⟨j, -, hj⟩
    have hi := congr_fun hj i
    simp only [Pi.single_apply] at hi
    split_ifs at hi <;> omega
  have h_inj1 : Function.Injective (fun i : Fin d => (Pi.single i (1 : ℤ) : Zd d)) := by
    intro i j hij
    by_contra hne
    have hi := congr_fun hij i
    simp only [Pi.single_apply] at hi
    split_ifs at hi <;> omega
  have h_inj2 : Function.Injective (fun i : Fin d => (Pi.single i (-1 : ℤ) : Zd d)) := by
    intro i j hij
    by_contra hne
    have hi := congr_fun hij i
    simp only [Pi.single_apply] at hi
    split_ifs at hi <;> omega
  rw [Finset.sum_union h_disj,
    Finset.sum_image (fun i _ j _ h => h_inj1 h),
    Finset.sum_image (fun i _ j _ h => h_inj2 h)]
  have h_neg : ∀ i : Fin d,
      phi_lat A (Pi.single i (-1 : ℤ)) = phi_lat A (Pi.single i (1 : ℤ)) := by
    intro i
    have h_eq : (Pi.single i (-1 : ℤ) : Zd d) = -(Pi.single i (1 : ℤ) : Zd d) := by
      ext j
      simp only [Pi.single_apply, Pi.neg_apply]
      split_ifs <;> omega
    rw [h_eq, phi_lat_neg]
  simp_rw [h_neg, ← two_mul]

/-! ### 2. Stabilizer–Fourier duality on `𝕋^d` -/

private lemma mFourier_map_add {d : ℕ} (n : Zd d) (x y : Td d) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma measurableSet_vadd_torus {d : ℕ} {B : Set (Td d)}
    (hBm : MeasurableSet B) (p : Td d) : MeasurableSet (p +ᵥ B) := by
  have h_eq : p +ᵥ B = (fun q : Td d => -p + q) ⁻¹' B := by
    ext q
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
    exact ⟨fun ⟨b, hb, hpb⟩ => by rwa [← hpb, neg_add_cancel_left],
      fun hq => ⟨-p + q, hq, add_neg_cancel_left p q⟩⟩
  rw [h_eq]
  exact (continuous_const.add continuous_id).measurable hBm

private lemma integral_vadd_mFourier {d : ℕ} {B : Set (Td d)}
    (hBm : MeasurableSet B) (p : Td d) (m : Zd d) :
    ∫ q in (p +ᵥ B), UnitAddTorus.mFourier m q =
      UnitAddTorus.mFourier m p * ∫ b in B, UnitAddTorus.mFourier m b := by
  have hpB : MeasurableSet (p +ᵥ B) := measurableSet_vadd_torus hBm p
  rw [← MeasureTheory.integral_indicator hpB]
  have h_ind : (fun q : Td d => (p +ᵥ B).indicator (fun q => UnitAddTorus.mFourier m q) q) =
      (fun q : Td d => B.indicator (fun b => UnitAddTorus.mFourier m (p + b)) (-p + q)) := by
    ext q
    have hmem : q ∈ p +ᵥ B ↔ -p + q ∈ B := by
      simp only [Set.mem_vadd_set, vadd_eq_add]
      exact ⟨fun ⟨b, hb, hpb⟩ => by rwa [← hpb, neg_add_cancel_left],
        fun hq => ⟨-p + q, hq, add_neg_cancel_left p q⟩⟩
    by_cases hq : -p + q ∈ B
    · have hq' : q ∈ p +ᵥ B := hmem.mpr hq
      simp only [Set.indicator_of_mem hq', Set.indicator_of_mem hq, add_neg_cancel_left]
    · have hq' : q ∉ p +ᵥ B := fun h => hq (hmem.mp h)
      simp only [Set.indicator_of_notMem hq', Set.indicator_of_notMem hq]
  rw [h_ind,
    MeasureTheory.integral_add_left_eq_self
      (fun b : Td d => B.indicator (fun b => UnitAddTorus.mFourier m (p + b)) b) (-p),
    MeasureTheory.integral_indicator hBm]
  simp_rw [mFourier_map_add m p, MeasureTheory.integral_const_mul]

private lemma mem_stabilizer_torus_iff_fourier {d : ℕ} {B : Set (Td d)}
    (hBm : MeasurableSet B) (p : Td d) :
    p ∈ stabilizer_torus B ↔
      ∀ n : Zd d, hatInd_torus B n ≠ 0 → UnitAddTorus.mFourier n p = 1 := by
  constructor
  · intro hp n hn
    have h1 : volume (B \ (p +ᵥ B)) = 0 :=
      (MeasureTheory.measureReal_eq_zero_iff (measure_ne_top volume _)).mp hp
    have hp_neg : phi_torus B (-p) = 0 := by
      rw [phi_torus_neg hBm p]
      exact hp
    have h2_neg : volume (B \ ((-p) +ᵥ B)) = 0 :=
      (MeasureTheory.measureReal_eq_zero_iff (measure_ne_top volume _)).mp hp_neg
    have h_vadd_eq : p +ᵥ (B \ ((-p) +ᵥ B)) = (p +ᵥ B) \ B := by
      ext q
      simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_diff]
      constructor
      · rintro ⟨b, ⟨hbB, hbnp⟩, rfl⟩
        refine ⟨⟨b, hbB, rfl⟩, fun hpbB => hbnp ⟨p + b, hpbB, neg_add_cancel_left p b⟩⟩
      · rintro ⟨⟨b, hbB, rfl⟩, hpb_notB⟩
        refine ⟨b, ⟨hbB, ?_⟩, rfl⟩
        rintro ⟨c, hcB, hnpc⟩
        apply hpb_notB
        have hpc : p + b = c := by rw [← hnpc, add_neg_cancel_left]
        rwa [hpc]
    have h2 : volume ((p +ᵥ B) \ B) = 0 := by
      rw [← h_vadd_eq, measure_vadd (volume : Measure (Td d))]
      exact h2_neg
    have h_ae : (fun q : Td d => B.indicator (fun q => UnitAddTorus.mFourier (-n) q) q)
        =ᵐ[volume]
        (fun q : Td d => (p +ᵥ B).indicator (fun q => UnitAddTorus.mFourier (-n) q) q) := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
      refine measure_mono_null (fun q hq => ?_) (measure_union_null h1 h2)
      by_cases hqB : q ∈ B <;> by_cases hqpB : q ∈ p +ᵥ B
      · exfalso
        apply hq
        simp [Set.indicator_of_mem hqB, Set.indicator_of_mem hqpB]
      · exact Or.inl ⟨hqB, hqpB⟩
      · exact Or.inr ⟨hqpB, hqB⟩
      · exfalso
        apply hq
        simp [Set.indicator_of_notMem hqB, Set.indicator_of_notMem hqpB]
    have h_hat : hatInd_torus B n = UnitAddTorus.mFourier (-n) p * hatInd_torus B n := by
      calc hatInd_torus B n
          = ∫ q : Td d, B.indicator (fun q => UnitAddTorus.mFourier (-n) q) q :=
              (MeasureTheory.integral_indicator hBm).symm
        _ = ∫ q : Td d, (p +ᵥ B).indicator (fun q => UnitAddTorus.mFourier (-n) q) q :=
              MeasureTheory.integral_congr_ae h_ae
        _ = ∫ q in (p +ᵥ B), UnitAddTorus.mFourier (-n) q :=
              MeasureTheory.integral_indicator (measurableSet_vadd_torus hBm p)
        _ = UnitAddTorus.mFourier (-n) p * hatInd_torus B n :=
              integral_vadd_mFourier hBm p (-n)
    have h_neg_one : UnitAddTorus.mFourier (-n) p = 1 := by
      apply mul_right_cancel₀ hn
      rw [one_mul, ← h_hat]
    have h_conj : starRingEnd ℂ (UnitAddTorus.mFourier n p) = 1 := by
      rw [← UnitAddTorus.mFourier_neg]
      exact h_neg_one
    simpa using congr_arg (starRingEnd ℂ) h_conj
  · intro hfour
    have hpB : MeasurableSet (p +ᵥ B) := measurableSet_vadd_torus hBm p
    have hm_eq : ∀ m : Zd d,
        ∫ q in (p +ᵥ B), UnitAddTorus.mFourier m q =
          ∫ q in B, UnitAddTorus.mFourier m q := by
      intro m
      rw [integral_vadd_mFourier hBm p m]
      have h_hat_eq : ∫ q in B, UnitAddTorus.mFourier m q = hatInd_torus B (-m) := by
        simp [hatInd_torus]
      rw [h_hat_eq]
      by_cases hm0 : hatInd_torus B (-m) = 0
      · simp [hm0]
      · have h1 : UnitAddTorus.mFourier (-m) p = 1 := hfour (-m) hm0
        have h2 : starRingEnd ℂ (UnitAddTorus.mFourier m p) = 1 := by
          rw [← UnitAddTorus.mFourier_neg]
          exact h1
        have h3 : UnitAddTorus.mFourier m p = 1 := by
          simpa using congr_arg (starRingEnd ℂ) h2
        rw [h3, one_mul]
    let g : Td d → ℂ := fun q =>
      B.indicator (fun _ => (1 : ℂ)) q - (p +ᵥ B).indicator (fun _ => (1 : ℂ)) q
    have hg_mem : MemLp g 2 (volume : Measure (Td d)) :=
      (memLp_indicator_const 2 hBm.nullMeasurableSet (1 : ℂ)
        (.inr (measure_ne_top volume B))).sub
      (memLp_indicator_const 2 hpB.nullMeasurableSet (1 : ℂ)
        (.inr (measure_ne_top volume (p +ᵥ B))))
    let g_Lp : Lp ℂ 2 (volume : Measure (Td d)) := hg_mem.toLp g
    have h_inner : ∀ m : Zd d, inner ℂ g_Lp
        (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Td d)) ℂ
          (UnitAddTorus.mFourier m)) = 0 := by
      intro m
      rw [MeasureTheory.L2.inner_def]
      have h_int_m : Integrable (UnitAddTorus.mFourier m) (volume : Measure (Td d)) :=
        (UnitAddTorus.mFourier m).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have h_ae : (fun q : Td d => inner ℂ (g_Lp q)
          (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Td d)) ℂ
            (UnitAddTorus.mFourier m) q))
          =ᵐ[volume]
          (fun q : Td d =>
            B.indicator (fun q => UnitAddTorus.mFourier m q) q -
            (p +ᵥ B).indicator (fun q => UnitAddTorus.mFourier m q) q) := by
        filter_upwards [hg_mem.coeFn_toLp,
          ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure (Td d))
            (UnitAddTorus.mFourier m)]
          with q hq1 hq2
        dsimp only [g_Lp]
        rw [hq1, hq2, RCLike.inner_apply]
        dsimp only [g]
        by_cases hqB : q ∈ B <;> by_cases hqpB : q ∈ p +ᵥ B
        · simp [Set.indicator_of_mem hqB, Set.indicator_of_mem hqpB]
        · simp [Set.indicator_of_mem hqB, Set.indicator_of_notMem hqpB]
        · simp [Set.indicator_of_notMem hqB, Set.indicator_of_mem hqpB]
        · simp [Set.indicator_of_notMem hqB, Set.indicator_of_notMem hqpB]
      rw [MeasureTheory.integral_congr_ae h_ae,
        MeasureTheory.integral_sub (h_int_m.indicator hBm) (h_int_m.indicator hpB),
        MeasureTheory.integral_indicator hBm, MeasureTheory.integral_indicator hpB,
        hm_eq m, sub_self]
    have h_dense : (Submodule.span ℂ (Set.range fun m : Zd d =>
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Td d)) ℂ
          (UnitAddTorus.mFourier m))).topologicalClosure = ⊤ := by
      simpa only [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
        Function.comp_def] using
        (ContinuousMap.toLp_denseRange ℂ (volume : Measure (Td d)) ℂ
          (by simp : (2 : ℝ≥0∞) ≠ ∞)).topologicalClosure_map_submodule
          (UnitAddTorus.span_mFourier_closure_eq_top (d := Fin d))
    let L_fun : Lp ℂ 2 (volume : Measure (Td d)) →L[ℂ] ℂ := innerSL ℂ g_Lp
    have h_le : Submodule.span ℂ (Set.range fun m : Zd d =>
        ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (Td d)) ℂ
          (UnitAddTorus.mFourier m)) ≤ L_fun.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      exact h_inner m
    have h_top : L_fun.ker = ⊤ := top_unique <| by
      rw [← h_dense]
      exact Submodule.topologicalClosure_minimal _ h_le L_fun.isClosed_ker
    have hg_zero : g_Lp = 0 := by
      have hmem : g_Lp ∈ L_fun.ker := by rw [h_top]; trivial
      exact inner_self_eq_zero.mp hmem
    have hg_ae : g =ᵐ[volume] (0 : Td d → ℂ) := by
      have h1 : (g_Lp : Td d → ℂ) =ᵐ[volume] g := hg_mem.coeFn_toLp
      have h2 : (g_Lp : Td d → ℂ) =ᵐ[volume] (0 : Td d → ℂ) := by
        rw [hg_zero]
        exact Lp.coeFn_zero ℂ 2 (volume : Measure (Td d))
      exact h1.symm.trans h2
    have h_sub : B \ (p +ᵥ B) ⊆ {q : Td d | g q ≠ 0} := by
      intro q ⟨hqB, hqpB⟩
      rw [Set.mem_setOf_eq]
      dsimp only [g]
      rw [Set.indicator_of_mem hqB, Set.indicator_of_notMem hqpB, sub_zero]
      exact one_ne_zero
    have h_vol : volume (B \ (p +ᵥ B)) = 0 :=
      measure_mono_null h_sub (MeasureTheory.ae_iff.mp hg_ae)
    simp [stabilizer_torus, phi_torus, Measure.real, h_vol]

/-! ### 3. Proof of Theorem 1.5(c) (`theorem_1_5_c_proof`) -/

private lemma toCircle_finset_sum {ι : Type*} (s : Finset ι) (f : ι → UnitAddCircle) :
    (AddCircle.toCircle (∑ i ∈ s, f i) : ℂ) =
      ∏ i ∈ s, (AddCircle.toCircle (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add,
      Circle.coe_mul, ih]

private lemma sum_zsmul_single_one {d : ℕ} (n : Zd d) :
    ∑ i : Fin d, (n i) • (Pi.single i (1 : ℤ) : Zd d) = n := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma mFourier_hom_single {d : ℕ} (χ : Zd d →+ UnitAddCircle) (n : Zd d) :
    UnitAddTorus.mFourier n (fun i => χ (Pi.single i (1 : ℤ))) =
      (AddCircle.toCircle (χ n) : ℂ) := by
  calc UnitAddTorus.mFourier n (fun i => χ (Pi.single i (1 : ℤ)))
      = ∏ i : Fin d, (AddCircle.toCircle (n i • χ (Pi.single i (1 : ℤ))) : ℂ) := by
          simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply]
    _ = ∏ i : Fin d, (AddCircle.toCircle (χ ((n i) • Pi.single i (1 : ℤ))) : ℂ) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [map_zsmul]
    _ = (AddCircle.toCircle (∑ i : Fin d, χ ((n i) • Pi.single i (1 : ℤ))) : ℂ) :=
          (toCircle_finset_sum Finset.univ _).symm
    _ = (AddCircle.toCircle (χ n) : ℂ) := by
          rw [← map_sum, sum_zsmul_single_one]

private lemma exists_addHom_unitAddCircle_of_notMem {d : ℕ} (L : AddSubgroup (Zd d))
    {m : Zd d} (hm : m ∉ L) :
    ∃ χ : Zd d →+ UnitAddCircle, (∀ n ∈ L, χ n = 0) ∧ χ m ≠ 0 := by
  let q : Zd d ⧸ L := QuotientAddGroup.mk' L m
  have hq : q ≠ 0 := by
    intro h0
    exact hm ((QuotientAddGroup.eq_zero_iff m).mp h0)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq
  let ratToReal : ℚ →+ ℝ := AddMonoidHom.mk' ((↑) : ℚ → ℝ) Rat.cast_add
  let φ : ℚ →+ UnitAddCircle :=
    (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp ratToReal
  have hker : AddSubgroup.zmultiples (1 : ℚ) = φ.ker := by
    ext r
    simp only [φ, ratToReal, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply, QuotientAddGroup.mk'_apply,
      AddCircle.coe_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp⟩
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hk' : ((k : ℚ) : ℝ) = (r : ℝ) := by simpa using hk
      simpa using Rat.cast_injective hk'
  let ψ : AddCircle (1 : ℚ) →+ UnitAddCircle :=
    QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) φ hker.le
  have hψ_inj : Function.Injective ψ :=
    (QuotientAddGroup.injective_lift_iff (AddSubgroup.zmultiples (1 : ℚ)) φ hker.le).mpr hker
  let χ : Zd d →+ UnitAddCircle :=
    AddMonoidHom.mk' (fun x => ψ (c (QuotientAddGroup.mk' L x))) (fun x y => by simp [map_add])
  refine ⟨χ, ?_, ?_⟩
  · intro n hn
    have hn0 : QuotientAddGroup.mk' L n = 0 := (QuotientAddGroup.eq_zero_iff n).mpr hn
    change ψ (c (QuotientAddGroup.mk' L n)) = 0
    rw [hn0, map_zero, map_zero]
  · intro hzero
    apply hc
    apply hψ_inj
    have h1 : ψ (c q) = 0 := by simpa [χ, q] using hzero
    rw [h1, map_zero]

theorem theorem_1_5_c_proof (d : ℕ) (hd : 1 ≤ d) (B : Set (Td d))
    (hBm : MeasurableSet B) (hB0 : 0 < volume.real B) (hB1 : volume.real B < 1)
    (hG : stabilizer_torus B = {0}) :
    ∃ c_B : ℝ, 0 < c_B ∧
      ∀ (A : Finset (Zd d)), A.Nonempty →
        c_B * ((boundaryEdges A).card : ℝ) ≤ V_lat A B := by
  have _ : 0 < d := hd
  have _ : 0 < (1 - volume.real B) * volume.real B := mul_pos (sub_pos.mpr hB1) hB0
  let S : Set (Zd d) := {n : Zd d | hatInd_torus B n ≠ 0}
  let L : AddSubgroup (Zd d) := AddSubgroup.closure S
  have hL : L = ⊤ := by
    by_contra hne
    have hex : ∃ m : Zd d, m ∉ L := by
      by_contra hall
      push_neg at hall
      apply hne
      ext m
      simp [hall m]
    rcases hex with ⟨m, hm⟩
    obtain ⟨χ, hχL, hχm⟩ := exists_addHom_unitAddCircle_of_notMem L hm
    let p : Td d := fun i => χ (Pi.single i (1 : ℤ))
    have hpG : p ∈ stabilizer_torus B := by
      rw [mem_stabilizer_torus_iff_fourier hBm]
      intro n hn
      have hnL : n ∈ L := AddSubgroup.subset_closure hn
      rw [mFourier_hom_single, hχL n hnL]
      simp
    have hp0 : p = 0 := by
      rw [hG, Set.mem_singleton_iff] at hpG
      exact hpG
    have hχ0 : χ m = 0 := by
      rw [← sum_zsmul_single_one m, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul]
      have hi : χ (Pi.single i (1 : ℤ)) = 0 := congr_fun hp0 i
      rw [hi, zsmul_zero]
    exact hχm hχ0
  have h_bound : ∀ m ∈ L, ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : Finset (Zd d), (phi_lat A m : ℝ) ≤ C * V_lat A B := by
    intro m hm
    refine AddSubgroup.closure_induction
      (p := fun x _ => ∃ C : ℝ, 0 ≤ C ∧
        ∀ A : Finset (Zd d), (phi_lat A x : ℝ) ≤ C * V_lat A B)
      ?_ ?_ ?_ ?_ hm
    · intro x hx
      have hpos : 0 < ‖hatInd_torus B x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      refine ⟨(‖hatInd_torus B x‖ ^ 2)⁻¹, by positivity, fun A => ?_⟩
      obtain ⟨hsum, hVeq⟩ := V_lat_eq_tsum A hBm
      have hle : ‖hatInd_torus B x‖ ^ 2 * (phi_lat A x : ℝ) ≤ V_lat A B := by
        rw [hVeq]
        exact hsum.le_tsum x (fun j _ => by positivity)
      calc (phi_lat A x : ℝ)
          = (‖hatInd_torus B x‖ ^ 2)⁻¹ * (‖hatInd_torus B x‖ ^ 2 * (phi_lat A x : ℝ)) := by
              rw [inv_mul_cancel_left₀ hpos.ne']
        _ ≤ (‖hatInd_torus B x‖ ^ 2)⁻¹ * V_lat A B :=
              mul_le_mul_of_nonneg_left hle (by positivity)
    · refine ⟨0, le_rfl, fun A => ?_⟩
      simp [phi_lat_zero]
    · rintro x y _ _ ⟨Cx, hCx0, hCx⟩ ⟨Cy, hCy0, hCy⟩
      refine ⟨Cx + Cy, add_nonneg hCx0 hCy0, fun A => ?_⟩
      have hsub : (phi_lat A (x + y) : ℝ) ≤ (phi_lat A x : ℝ) + (phi_lat A y : ℝ) := by
        exact_mod_cast phi_lat_subadd A x y
      calc (phi_lat A (x + y) : ℝ)
          ≤ (phi_lat A x : ℝ) + (phi_lat A y : ℝ) := hsub
        _ ≤ Cx * V_lat A B + Cy * V_lat A B := add_le_add (hCx A) (hCy A)
        _ = (Cx + Cy) * V_lat A B := by ring
    · rintro x _ ⟨Cx, hCx0, hCx⟩
      refine ⟨Cx, hCx0, fun A => ?_⟩
      rw [phi_lat_neg]
      exact hCx A
  have h_unit : ∀ i : Fin d, ∃ C : ℝ, 0 ≤ C ∧
      ∀ A : Finset (Zd d), (phi_lat A (Pi.single i (1 : ℤ)) : ℝ) ≤ C * V_lat A B := by
    intro i
    apply h_bound (Pi.single i (1 : ℤ))
    rw [hL]
    trivial
  choose C hC0 hC using h_unit
  let M_B : ℝ := 1 + 2 * ∑ i : Fin d, C i
  have hM_pos : 0 < M_B := by
    have hsum_nonneg : 0 ≤ ∑ i : Fin d, C i := Finset.sum_nonneg fun i _ => hC0 i
    linarith
  refine ⟨M_B⁻¹, inv_pos.mpr hM_pos, fun A hAne => ?_⟩
  have _ : 0 < A.card := Finset.card_pos.mpr hAne
  have hV_nonneg : 0 ≤ V_lat A B := by
    rw [(V_lat_eq_tsum A hBm).2]
    exact tsum_nonneg fun h => by positivity
  have h_card : ((boundaryEdges A).card : ℝ) ≤ M_B * V_lat A B := by
    have h1 : ((boundaryEdges A).card : ℝ) =
        2 * ∑ i : Fin d, (phi_lat A (Pi.single i (1 : ℤ)) : ℝ) := by
      exact_mod_cast boundaryEdges_card_eq A
    rw [h1]
    calc 2 * ∑ i : Fin d, (phi_lat A (Pi.single i (1 : ℤ)) : ℝ)
        ≤ 2 * ∑ i : Fin d, C i * V_lat A B := by
            gcongr with i
            exact hC i A
      _ = (2 * ∑ i : Fin d, C i) * V_lat A B := by
            rw [← Finset.sum_mul, mul_assoc]
      _ ≤ M_B * V_lat A B := by
            dsimp only [M_B]
            nlinarith
  calc M_B⁻¹ * ((boundaryEdges A).card : ℝ)
      ≤ M_B⁻¹ * (M_B * V_lat A B) :=
          mul_le_mul_of_nonneg_left h_card (inv_nonneg.mpr hM_pos.le)
    _ = V_lat A B := inv_mul_cancel_left₀ hM_pos.ne' _

/-! ### 4. Proof of Theorem 1.5(b) (`theorem_1_5_b_proof`) -/

/-! #### 4A. Step A: Full-rank nonzero Fourier modes -/

private lemma mFourier_coe_real {d : ℕ} (m : Zd d) (r : Fin d → ℝ) :
    UnitAddTorus.mFourier m (fun j => (r j : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ j : Fin d, (m j : ℝ) * r j : ℝ) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, div_one,
    ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma exists_fullRank_fourier_modes {d : ℕ} (hd : 1 ≤ d) {B : Set (Td d)}
    (hBm : MeasurableSet B) (hG : (stabilizer_torus B).Finite) :
    ∃ n : Fin d → Zd d,
      (∀ i : Fin d, n i ≠ 0 ∧ hatInd_torus B (n i) ≠ 0) ∧
      (Matrix.of fun i j : Fin d => (n j i : ℝ)).det ≠ 0 := by
  have _ : 0 < d := hd
  let S₀ : Set (Zd d) := {m : Zd d | m ≠ 0 ∧ hatInd_torus B m ≠ 0}
  let emb : Zd d → (Fin d → ℝ) := fun m j => (m j : ℝ)
  let embE : Zd d → Rd d := fun m => WithLp.toLp 2 (emb m)
  let W : Submodule ℝ (Rd d) := Submodule.span ℝ (embE '' S₀)
  have hW_top : W = ⊤ := by
    by_contra hW_ne
    haveI : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le (le_top : W ≤ ⊤)
    haveI : CompleteSpace W := FiniteDimensional.complete ℝ W
    have h_orth_ne : Wᗮ ≠ ⊥ := fun hbot => hW_ne (Submodule.orthogonal_eq_bot_iff.mp hbot)
    obtain ⟨v, hv_orth, hv_ne⟩ := (Submodule.ne_bot_iff Wᗮ).mp h_orth_ne
    have hv_fun_ne : WithLp.ofLp v ≠ 0 := fun h0 => hv_ne (WithLp.ofLp_injective 2 h0)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_fun_ne
    dsimp only [Pi.zero_apply] at hi₀
    have hv_abs_pos : 0 < |WithLp.ofLp v i₀| := abs_pos.mpr hi₀
    let δ : ℝ := 1 / (4 * |WithLp.ofLp v i₀|)
    have hδ_pos : 0 < δ := by positivity
    let p : ℝ → Td d := fun t j => ((t * WithLp.ofLp v j : ℝ) : UnitAddCircle)
    have hp_mem : ∀ t : ℝ, p t ∈ stabilizer_torus B := by
      intro t
      rw [mem_stabilizer_torus_iff_fourier hBm]
      intro m hm
      by_cases hm0 : m = 0
      · subst hm0
        simp [UnitAddTorus.mFourier_zero]
      · have hmS : m ∈ S₀ := ⟨hm0, hm⟩
        have hmW : embE m ∈ W := Submodule.subset_span ⟨m, hmS, rfl⟩
        have h_in : inner ℝ (embE m) v = 0 := (W.mem_orthogonal v).mp hv_orth (embE m) hmW
        rw [PiLp.inner_apply] at h_in
        have h_dot : ∑ j : Fin d, (m j : ℝ) * (t * WithLp.ofLp v j) = 0 := by
          have h_sum0 : ∑ j : Fin d, (m j : ℝ) * WithLp.ofLp v j = 0 := by
            simpa [embE, emb, mul_comm] using h_in
          calc ∑ j : Fin d, (m j : ℝ) * (t * WithLp.ofLp v j)
              = t * ∑ j : Fin d, (m j : ℝ) * WithLp.ofLp v j := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => ?_
                  ring
            _ = 0 := by rw [h_sum0, mul_zero]
        dsimp only [p]
        rw [mFourier_coe_real, h_dot]
        simp
    have hp_inj : Set.InjOn p (Set.Ioo (0 : ℝ) δ) := by
      intro t₁ ht₁ t₂ ht₂ hpt
      have h_coord : ((t₁ * WithLp.ofLp v i₀ : ℝ) : UnitAddCircle) =
          ((t₂ * WithLp.ofLp v i₀ : ℝ) : UnitAddCircle) := congr_fun hpt i₀
      have h_sub_zero : ((((t₁ - t₂) * WithLp.ofLp v i₀ : ℝ)) : UnitAddCircle) = 0 := by
        rw [sub_mul, AddCircle.coe_sub (1 : ℝ), h_coord, sub_self]
      have h_abs_le : |(t₁ - t₂) * WithLp.ofLp v i₀| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_mul, abs_one]
        have h_diff : |t₁ - t₂| ≤ δ := by
          rw [abs_le]
          constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
        calc |t₁ - t₂| * |WithLp.ofLp v i₀|
            ≤ δ * |WithLp.ofLp v i₀| :=
                mul_le_mul_of_nonneg_right h_diff hv_abs_pos.le
          _ = 1 / 4 := by
                dsimp only [δ]
                field_simp [hv_abs_pos.ne']
          _ ≤ 1 / 2 := by norm_num
      have h_norm0 : |((t₁ - t₂) * WithLp.ofLp v i₀)| = 0 := by
        rw [← (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr h_abs_le,
          h_sub_zero, norm_zero]
      have h_mul0 : (t₁ - t₂) * WithLp.ofLp v i₀ = 0 := abs_eq_zero.mp h_norm0
      rcases mul_eq_zero.mp h_mul0 with hsub | hv0
      · linarith
      · exact False.elim (hi₀ hv0)
    have h_inf : (p '' Set.Ioo (0 : ℝ) δ).Infinite :=
      (Set.Ioo_infinite hδ_pos).image hp_inj
    have h_sub : p '' Set.Ioo (0 : ℝ) δ ⊆ stabilizer_torus B := by
      rintro _ ⟨t, -, rfl⟩
      exact hp_mem t
    exact h_inf (hG.subset h_sub)
  have h_span_top : Submodule.span ℝ (emb '' S₀) = ⊤ := by
    let eL : Rd d →ₗ[ℝ] (Fin d → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap
    have h_img : emb '' S₀ = eL '' (embE '' S₀) := by
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and]
      rfl
    rw [h_img, ← Submodule.map_span]
    change Submodule.map eL W = ⊤
    rw [hW_top, Submodule.eq_top_iff']
    intro x
    exact Submodule.mem_map.mpr ⟨WithLp.toLp 2 x, Submodule.mem_top, rfl⟩
  obtain ⟨b, hb_sub, hb_span_eq, hbli⟩ := exists_linearIndependent ℝ (emb '' S₀)
  rw [h_span_top] at hb_span_eq
  have hb_top : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : b → Fin d → ℝ)) := by
    rw [Subtype.range_val]
    exact hb_span_eq.ge
  let B_basis : Module.Basis b ℝ (Fin d → ℝ) := Module.Basis.mk hbli hb_top
  letI : Fintype b := FiniteDimensional.fintypeBasisIndex B_basis
  have hcard : Fintype.card b = Fintype.card (Fin d) := by
    rw [← Module.finrank_eq_card_basis B_basis, Module.finrank_fintype_fun_eq_card]
  let e : b ≃ Fin d := Fintype.equivOfCardEq hcard
  let B_fin : Module.Basis (Fin d) ℝ (Fin d → ℝ) := B_basis.reindex e
  have hmem : ∀ j : Fin d, B_fin j ∈ emb '' S₀ := by
    intro j
    rw [Module.Basis.reindex_apply]
    have hval : B_basis (e.symm j) = ((e.symm j : b) : Fin d → ℝ) := by
      simp [B_basis]
    rw [hval]
    exact hb_sub (e.symm j).2
  choose n hn_mem hn_eq using hmem
  refine ⟨n, fun i => hn_mem i, ?_⟩
  have h_unit : IsUnit ((Pi.basisFun ℝ (Fin d)).det B_fin) :=
    (Pi.basisFun ℝ (Fin d)).isUnit_det B_fin
  rw [Module.Basis.det_apply] at h_unit
  have h_mat_eq : (Matrix.of fun i j : Fin d => (n j i : ℝ)) =
      (Pi.basisFun ℝ (Fin d)).toMatrix B_fin := by
    ext i j
    rw [Matrix.of_apply, Module.Basis.toMatrix_apply, Pi.basisFun_repr, ← hn_eq j]
  rw [h_mat_eq]
  exact h_unit.ne_zero

/-! #### 4B. Step C: Torus almost-periods `|S_B(ε)| ≤ C_S ε^d` and eq. (6.2) -/

private lemma phi_torus_sub_stabilizer {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B)
    (q : Td d) {g : Td d} (hg : g ∈ stabilizer_torus B) :
    phi_torus B (q - g) = phi_torus B q := by
  have hg0 : phi_torus B g = 0 := hg
  have hng0 : phi_torus B (-g) = 0 := by rw [phi_torus_neg hBm g]; exact hg0
  apply le_antisymm
  · calc phi_torus B (q - g)
        = phi_torus B (q + (-g)) := by rw [sub_eq_add_neg]
      _ ≤ phi_torus B q + phi_torus B (-g) := phi_torus_subadd hBm q (-g)
      _ = phi_torus B q := by rw [hng0, add_zero]
  · calc phi_torus B q
        = phi_torus B ((q - g) + g) := by rw [sub_add_cancel]
      _ ≤ phi_torus B (q - g) + phi_torus B g := phi_torus_subadd hBm (q - g) g
      _ = phi_torus B (q - g) := by rw [hg0, add_zero]

private lemma phi_torus_nsmul_le {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B)
    (p : Td d) (k : ℕ) : phi_torus B (k • p) ≤ (k : ℝ) * phi_torus B p := by
  induction k with
  | zero => simp [phi_torus_zero]
  | succ k ih =>
    rw [succ_nsmul, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [phi_torus_subadd hBm (k • p) p]

private lemma norm_nsmul_unitAddCircle (u : UnitAddCircle) (k : ℕ)
    (hk : (k : ℝ) * ‖u‖ ≤ 1 / 2) : ‖k • u‖ = (k : ℝ) * ‖u‖ := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective u
  let x : ℝ := x₀ - (round x₀ : ℝ)
  have hx_coe : (x : UnitAddCircle) = (x₀ : UnitAddCircle) := by
    dsimp only [x]
    rw [AddCircle.coe_sub (1 : ℝ)]
    have hz : ((round x₀ : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨round x₀, by simp⟩
    rw [hz, sub_zero]
  have hx_abs : |x| = ‖(x₀ : UnitAddCircle)‖ := by
    rw [UnitAddCircle.norm_eq]
  have hku : k • (x₀ : UnitAddCircle) = (((k : ℝ) * x : ℝ) : UnitAddCircle) := by
    rw [← hx_coe, ← AddCircle.coe_nsmul (1 : ℝ), nsmul_eq_mul]
  rw [hku]
  have habs_le : |(k : ℝ) * x| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hx_abs, abs_one]
    exact hk
  rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs_le,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg k), hx_abs]

private lemma norm_nsmul_torus {d : ℕ} (hd : 1 ≤ d) (p : Td d) (k : ℕ)
    (hk : (k : ℝ) * ‖p‖ ≤ 1 / 2) : ‖k • p‖ = (k : ℝ) * ‖p‖ := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h_coord : ∀ i : Fin d, ‖(k • p) i‖ = (k : ℝ) * ‖p i‖ := by
    intro i
    change ‖k • (p i)‖ = (k : ℝ) * ‖p i‖
    refine norm_nsmul_unitAddCircle (p i) k ?_
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (Nat.cast_nonneg k)).trans hk
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [h_coord i]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm p i) (Nat.cast_nonneg k)
  · obtain ⟨⟨i₀, hi₀⟩, -⟩ := IsGreatest.pi_norm p
    dsimp only at hi₀
    calc (k : ℝ) * ‖p‖ = (k : ℝ) * ‖p i₀‖ := by rw [hi₀]
      _ = ‖(k • p) i₀‖ := (h_coord i₀).symm
      _ ≤ ‖k • p‖ := norm_le_pi_norm (k • p) i₀

private lemma volume_real_closedBall_torus_le {d : ℕ} (g : Td d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall g r) ≤ (2 * r) ^ d := by
  have h1 : volume (Metric.closedBall g r) ≤ ENNReal.ofReal ((2 * r) ^ d) := by
    rw [MeasureTheory.volume_pi_closedBall g hr]
    calc ∏ i : Fin d, volume (Metric.closedBall (g i) r)
        = ∏ _i : Fin d, ENNReal.ofReal (min (1 : ℝ) (2 * r)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            exact AddCircle.volume_closedBall (1 : ℝ) r
      _ ≤ ∏ _i : Fin d, ENNReal.ofReal (2 * r) :=
            Finset.prod_le_prod fun _ _ => ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = (ENNReal.ofReal (2 * r)) ^ d := by simp
      _ = ENNReal.ofReal ((2 * r) ^ d) := by
            rw [ENNReal.ofReal_pow (by positivity)]
  have h2 : (volume (Metric.closedBall g r)).toReal ≤ (ENNReal.ofReal ((2 * r) ^ d)).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  simpa [Measure.real, ENNReal.toReal_ofReal (by positivity : 0 ≤ (2 * r) ^ d)] using h2

private lemma exists_S_torus_volume_bound {d : ℕ} (hd : 1 ≤ d) {B : Set (Td d)}
    (hBm : MeasurableSet B) (hG : (stabilizer_torus B).Finite) :
    ∃ C_S : ℝ, 0 < C_S ∧ ∀ ε : ℝ, 0 ≤ ε → volume.real (S_torus B ε) ≤ C_S * ε ^ d := by
  classical
  let G_fin : Finset (Td d) := hG.toFinset
  let G' : Finset (Td d) := G_fin.erase 0
  have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 8 ∧
      ∀ p : Td d, 0 < ‖p‖ → ‖p‖ ≤ ρ → p ∉ stabilizer_torus B := by
    by_cases hGne : G'.Nonempty
    · let ρ₀ : ℝ := G'.inf' hGne (fun g => ‖g‖)
      have hρ₀_pos : 0 < ρ₀ := by
        rw [Finset.lt_inf'_iff]
        intro g hg
        exact norm_pos_iff.mpr (Finset.ne_of_mem_erase hg)
      refine ⟨min (1 / 8 : ℝ) (ρ₀ / 2), by positivity, min_le_left _ _, ?_⟩
      intro p hp_pos hp_le hpG
      have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
      have hpG' : p ∈ G' := Finset.mem_erase.mpr ⟨hp_ne, hG.mem_toFinset.mpr hpG⟩
      have hle1 : ρ₀ ≤ ‖p‖ := Finset.inf'_le (fun g => ‖g‖) hpG'
      have hle2 : ‖p‖ ≤ ρ₀ / 2 := hp_le.trans (min_le_right _ _)
      linarith
    · refine ⟨1 / 8, by norm_num, le_rfl, ?_⟩
      intro p hp_pos _ hpG
      have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
      have hpG' : p ∈ G' := Finset.mem_erase.mpr ⟨hp_ne, hG.mem_toFinset.mpr hpG⟩
      exact hGne ⟨p, hpG'⟩
  rcases hρ_ex with ⟨ρ, hρ_pos, hρ_le, hρ_avoid⟩
  let K_ann : Set (Td d) := {p : Td d | ρ / 2 ≤ ‖p‖ ∧ ‖p‖ ≤ ρ}
  have hK_ann_closed : IsClosed K_ann :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hK_ann_comp : IsCompact K_ann := hK_ann_closed.isCompact
  have hK_ann_ne : K_ann.Nonempty := by
    let i₀ : Fin d := ⟨0, hd⟩
    let p₀ : Td d := Pi.single i₀ ((ρ : ℝ) : UnitAddCircle)
    have hp₀_norm : ‖p₀‖ = ρ := by
      have h_i₀ : ‖(ρ : UnitAddCircle)‖ = ρ := by
        have habs : |ρ| ≤ |(1 : ℝ)| / 2 := by
          rw [abs_of_pos hρ_pos, abs_one]
          linarith
        rw [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs, abs_of_pos hρ_pos]
      apply le_antisymm
      · rw [pi_norm_le_iff_of_nonneg hρ_pos.le]
        intro j
        dsimp only [p₀]
        by_cases hj : j = i₀
        · subst hj
          rw [Pi.single_eq_same, h_i₀]
        · rw [Pi.single_apply, if_neg hj, norm_zero]
          exact hρ_pos.le
      · calc ρ = ‖p₀ i₀‖ := by simp [p₀, h_i₀]
          _ ≤ ‖p₀‖ := norm_le_pi_norm p₀ i₀
    exact ⟨p₀, by rw [hp₀_norm]; linarith, by rw [hp₀_norm]⟩
  obtain ⟨p_min, hp_min_mem, hp_min_le⟩ :=
    hK_ann_comp.exists_isMinOn hK_ann_ne (phi_torus_continuous hBm).continuousOn
  let c₁ : ℝ := phi_torus B p_min
  have hc₁_pos : 0 < c₁ := by
    have hp_notG : p_min ∉ stabilizer_torus B :=
      hρ_avoid p_min (by linarith [hp_min_mem.1]) hp_min_mem.2
    have hne0 : phi_torus B p_min ≠ 0 := hp_notG
    exact lt_of_le_of_ne (phi_torus_nonneg B p_min) (Ne.symm hne0)
  have h_local : ∀ p : Td d, ‖p‖ ≤ ρ → (c₁ / ρ) * ‖p‖ ≤ phi_torus B p := by
    intro p hp_le
    by_cases hp0 : ‖p‖ = 0
    · rw [hp0, mul_zero]
      exact phi_torus_nonneg B p
    · have hp_pos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hp0)
      by_cases hp_half : ρ / 2 ≤ ‖p‖
      · have hc₁_le : c₁ ≤ phi_torus B p := isMinOn_iff.mp hp_min_le p ⟨hp_half, hp_le⟩
        have h_frac : (c₁ / ρ) * ‖p‖ ≤ c₁ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hρ_pos]
          exact mul_le_mul_of_nonneg_left hp_le hc₁_pos.le
        exact h_frac.trans hc₁_le
      · push_neg at hp_half
        let k : ℕ := Nat.floor (ρ / ‖p‖)
        have h2_lt : (2 : ℝ) < ρ / ‖p‖ := by
          rw [lt_div_iff₀ hp_pos]
          linarith
        have hk_ge2 : 2 ≤ k := Nat.le_floor h2_lt.le
        have hk_le : (k : ℝ) ≤ ρ / ‖p‖ := Nat.floor_le (by positivity)
        have hk_lt : ρ / ‖p‖ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have hk_mul_le : (k : ℝ) * ‖p‖ ≤ ρ := (le_div_iff₀ hp_pos).mp hk_le
        have hk_mul_ge : ρ / 2 ≤ (k : ℝ) * ‖p‖ := by
          have h_lt_mul : ρ < ((k : ℝ) + 1) * ‖p‖ := (div_lt_iff₀ hp_pos).mp hk_lt
          have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
          have h_k1 : ((k : ℝ) + 1) * ‖p‖ ≤ 2 * ((k : ℝ) * ‖p‖) := by nlinarith
          linarith
        have hk_half : (k : ℝ) * ‖p‖ ≤ 1 / 2 := by linarith
        have h_norm_kp : ‖k • p‖ = (k : ℝ) * ‖p‖ := norm_nsmul_torus hd p k hk_half
        have hkp_mem : k • p ∈ K_ann := ⟨by rw [h_norm_kp]; exact hk_mul_ge,
          by rw [h_norm_kp]; exact hk_mul_le⟩
        have hc₁_le : c₁ ≤ phi_torus B (k • p) := isMinOn_iff.mp hp_min_le (k • p) hkp_mem
        have h_phi_kp : phi_torus B (k • p) ≤ (ρ / ‖p‖) * phi_torus B p :=
          (phi_torus_nsmul_le hBm p k).trans
            (mul_le_mul_of_nonneg_right hk_le (phi_torus_nonneg B p))
        have h_comb : c₁ ≤ (ρ / ‖p‖) * phi_torus B p := hc₁_le.trans h_phi_kp
        rw [div_mul_eq_mul_div, le_div_iff₀ hp_pos, mul_comm] at h_comb
        rw [div_mul_eq_mul_div, div_le_iff₀ hρ_pos]
        linarith
  let K_out : Set (Td d) := {q : Td d | ∀ g ∈ G_fin, ρ ≤ ‖q - g‖}
  have hK_out_closed : IsClosed K_out := by
    have h_eq : K_out = ⋂ g ∈ (G_fin : Set (Td d)), {q : Td d | ρ ≤ ‖q - g‖} := by
      ext q
      simp [K_out]
    rw [h_eq]
    exact isClosed_biInter fun g _ =>
      isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
  have hc₂_ex : ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ q ∈ K_out, c₂ ≤ phi_torus B q := by
    by_cases hKne : K_out.Nonempty
    · obtain ⟨q_min, hq_min_mem, hq_min_le⟩ :=
        hK_out_closed.isCompact.exists_isMinOn hKne (phi_torus_continuous hBm).continuousOn
      have hq_notG : q_min ∉ stabilizer_torus B := by
        intro hqG
        have hq_in : q_min ∈ G_fin := hG.mem_toFinset.mpr hqG
        have h_le0 : ρ ≤ ‖q_min - q_min‖ := hq_min_mem q_min hq_in
        rw [sub_self, norm_zero] at h_le0
        linarith
      have hpos : 0 < phi_torus B q_min :=
        lt_of_le_of_ne (phi_torus_nonneg B q_min) (Ne.symm hq_notG)
      exact ⟨phi_torus B q_min, hpos, fun q hq => isMinOn_iff.mp hq_min_le q hq⟩
    · refine ⟨1, zero_lt_one, fun q hq => False.elim (hKne ⟨q, hq⟩)⟩
  rcases hc₂_ex with ⟨c₂, hc₂_pos, hc₂_le⟩
  let ε₀ : ℝ := min (c₁ / 2) (c₂ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hc₁_pos) (half_pos hc₂_pos)
  let C_S : ℝ := max 1 (max ((G_fin.card : ℝ) * (2 * (ρ / c₁)) ^ d) ((ε₀⁻¹) ^ d))
  have hC_S_pos : 0 < C_S := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C_S, hC_S_pos, fun ε hε => ?_⟩
  by_cases hε_small : ε ≤ ε₀
  · have h_sub : S_torus B ε ⊆ ⋃ g ∈ G_fin, Metric.closedBall g ((ρ / c₁) * ε) := by
      intro q hq
      have hq_phi : phi_torus B q ≤ ε := hq
      have hq_not_out : q ∉ K_out := by
        intro hq_out
        have h1 : c₂ ≤ phi_torus B q := hc₂_le q hq_out
        have h2 : ε ≤ c₂ / 2 := hε_small.trans (min_le_right _ _)
        linarith
      simp only [K_out, Set.mem_setOf_eq, not_forall, not_le] at hq_not_out
      rcases hq_not_out with ⟨g, hg_mem, hg_lt⟩
      have hgG : g ∈ stabilizer_torus B := hG.mem_toFinset.mp hg_mem
      have h_loc : (c₁ / ρ) * ‖q - g‖ ≤ phi_torus B (q - g) := h_local (q - g) hg_lt.le
      rw [phi_torus_sub_stabilizer hBm q hgG] at h_loc
      have h_le_ε : (c₁ / ρ) * ‖q - g‖ ≤ ε := h_loc.trans hq_phi
      have h_dist : dist q g ≤ (ρ / c₁) * ε := by
        rw [dist_eq_norm]
        rw [div_mul_eq_mul_div, div_le_iff₀ hρ_pos] at h_le_ε
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₁_pos, mul_comm]
        linarith
      exact Set.mem_biUnion hg_mem (Metric.mem_closedBall.mpr h_dist)
    have hr_nonneg : 0 ≤ (ρ / c₁) * ε := by positivity
    calc volume.real (S_torus B ε)
        ≤ volume.real (⋃ g ∈ G_fin, Metric.closedBall g ((ρ / c₁) * ε)) :=
            MeasureTheory.measureReal_mono h_sub (measure_ne_top volume _)
      _ ≤ ∑ g ∈ G_fin, volume.real (Metric.closedBall g ((ρ / c₁) * ε)) :=
            MeasureTheory.measureReal_biUnion_finset_le G_fin _
      _ ≤ ∑ _g ∈ G_fin, (2 * ((ρ / c₁) * ε)) ^ d := by
            gcongr with g
            exact volume_real_closedBall_torus_le g hr_nonneg
      _ = ((G_fin.card : ℝ) * (2 * (ρ / c₁)) ^ d) * ε ^ d := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
      _ ≤ C_S * ε ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε d)
            exact (le_max_left _ _).trans (le_max_right _ _)
  · push_neg at hε_small
    have h_univ : volume.real (S_torus B ε) ≤ 1 := by
      calc volume.real (S_torus B ε)
          ≤ volume.real (Set.univ : Set (Td d)) :=
              MeasureTheory.measureReal_mono (Set.subset_univ _) (measure_ne_top volume _)
        _ = 1 := by simp [Measure.real]
    have h_one_le : 1 ≤ (ε₀⁻¹) ^ d * ε ^ d := by
      rw [← mul_pow]
      have h_ge1 : (1 : ℝ) ≤ ε₀⁻¹ * ε := by
        rw [inv_mul_eq_div, one_le_div hε₀_pos]
        exact hε_small.le
      exact one_le_pow₀ h_ge1
    calc volume.real (S_torus B ε)
        ≤ 1 := h_univ
      _ ≤ (ε₀⁻¹) ^ d * ε ^ d := h_one_le
      _ ≤ C_S * ε ^ d := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε d)
          exact (le_max_right _ _).trans (le_max_right _ _)

private lemma integral_mFourier_eq_ite {d : ℕ} (n : Zd d) :
    ∫ p : Td d, UnitAddTorus.mFourier n p = if n = 0 then (1 : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [UnitAddTorus.mFourier_zero]
  · rw [if_neg hn]
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    dsimp only [Pi.zero_apply] at hi
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    exact MeasureTheory.integral_eq_zero_of_add_right_eq_neg
      (fun x => fourier_add_half_inv_index hi zero_lt_one x)

private lemma integral_norm_sq_trigPoly {d : ℕ} (s : Zd d → ℝ) (hs : s.support.Finite) :
    ∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 =
      ∑' x : Zd d, (s x) ^ 2 := by
  classical
  let S : Finset (Zd d) := hs.toFinset
  have hF_eq : ∀ p : Td d,
      (∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p) =
        ∑ x ∈ S, (s x : ℂ) * UnitAddTorus.mFourier (-x) p := by
    intro p
    refine tsum_eq_sum fun x hx => ?_
    have hsx : s x = 0 := by
      by_contra hne
      exact hx (hs.mem_toFinset.mpr hne)
    simp [hsx]
  have hsum_sq : (∑' x : Zd d, (s x) ^ 2) = ∑ x ∈ S, (s x) ^ 2 := by
    refine tsum_eq_sum fun x hx => ?_
    have hsx : s x = 0 := by
      by_contra hne
      exact hx (hs.mem_toFinset.mpr hne)
    simp [hsx]
  simp_rw [hF_eq, hsum_sq]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h_expand : ∀ p : Td d,
      ((‖∑ x ∈ S, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 : ℝ) : ℂ) =
        ∑ x ∈ S, ∑ y ∈ S, ((s x * s y : ℝ) : ℂ) * UnitAddTorus.mFourier (y - x) p := by
    intro p
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    have h_conj : starRingEnd ℂ (∑ y ∈ S, (s y : ℂ) * UnitAddTorus.mFourier (-y) p) =
        ∑ y ∈ S, (s y : ℂ) * UnitAddTorus.mFourier y p := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      have hm : starRingEnd ℂ (UnitAddTorus.mFourier (-y) p) = UnitAddTorus.mFourier y p := by
        rw [← UnitAddTorus.mFourier_neg, neg_neg]
      rw [hm]
    rw [h_conj, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have h_prod : UnitAddTorus.mFourier (-x) p * UnitAddTorus.mFourier y p =
        UnitAddTorus.mFourier (y - x) p := by
      rw [← UnitAddTorus.mFourier_add, sub_eq_neg_add]
    push_cast
    calc ((s x : ℂ) * UnitAddTorus.mFourier (-x) p) * ((s y : ℂ) * UnitAddTorus.mFourier y p)
        = ((s x : ℂ) * (s y : ℂ)) * (UnitAddTorus.mFourier (-x) p * UnitAddTorus.mFourier y p) := by
            ring
      _ = ((s x : ℂ) * (s y : ℂ)) * UnitAddTorus.mFourier (y - x) p := by rw [h_prod]
  simp_rw [h_expand]
  rw [MeasureTheory.integral_finset_sum S fun x _ =>
    MeasureTheory.integrable_finset_sum S fun y _ =>
      ((UnitAddTorus.mFourier (y - x)).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
  have h_inner : ∀ x ∈ S,
      (∫ p : Td d, ∑ y ∈ S, ((s x * s y : ℝ) : ℂ) * UnitAddTorus.mFourier (y - x) p) =
        (((s x) ^ 2 : ℝ) : ℂ) := by
    intro x hx
    rw [MeasureTheory.integral_finset_sum S fun y _ =>
      ((UnitAddTorus.mFourier (y - x)).continuous.const_mul _).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    simp_rw [MeasureTheory.integral_const_mul, integral_mFourier_eq_ite, sub_eq_zero]
    have h_ite : ∀ y ∈ S,
        (((s x * s y : ℝ) : ℂ) * if y = x then (1 : ℂ) else 0) =
          if y = x then (((s x) ^ 2 : ℝ) : ℂ) else 0 := by
      intro y _
      split_ifs with hyx
      · subst hyx
        push_cast
        ring
      · simp
    rw [Finset.sum_congr rfl h_ite, Finset.sum_ite_eq' S x, if_pos hx]
  rw [Finset.sum_congr rfl h_inner]
  simp

private lemma norm_trigPoly_le {d : ℕ} (s : Zd d → ℝ) (hs : s.support.Finite) (p : Td d) :
    ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ≤ ∑' x : Zd d, |s x| := by
  classical
  let S : Finset (Zd d) := hs.toFinset
  have h1 : (∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p) =
      ∑ x ∈ S, (s x : ℂ) * UnitAddTorus.mFourier (-x) p := by
    refine tsum_eq_sum fun x hx => ?_
    have hsx : s x = 0 := by
      by_contra hne
      exact hx (hs.mem_toFinset.mpr hne)
    simp [hsx]
  have h2 : (∑' x : Zd d, |s x|) = ∑ x ∈ S, |s x| := by
    refine tsum_eq_sum fun x hx => ?_
    have hsx : s x = 0 := by
      by_contra hne
      exact hx (hs.mem_toFinset.mpr hne)
    simp [hsx]
  rw [h1, h2]
  calc ‖∑ x ∈ S, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖
      ≤ ∑ x ∈ S, ‖(s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ := norm_sum_le S _
    _ ≤ ∑ x ∈ S, |s x| := by
        gcongr with x
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h_four : ‖UnitAddTorus.mFourier (-x) p‖ ≤ 1 := by
          calc ‖UnitAddTorus.mFourier (-x) p‖
              ≤ ‖UnitAddTorus.mFourier (-x)‖ := ContinuousMap.norm_coe_le_norm _ p
            _ = 1 := UnitAddTorus.mFourier_norm
        exact mul_le_of_le_one_right (abs_nonneg _) h_four

private lemma eq_6_2_torus {d : ℕ} (hd : 1 ≤ d) {B : Set (Td d)} (hBm : MeasurableSet B)
    {C_S : ℝ} (hC_S : 0 < C_S)
    (hS_bound : ∀ ε : ℝ, 0 ≤ ε → volume.real (S_torus B ε) ≤ C_S * ε ^ d)
    (s : Zd d → ℝ) (hs : s.support.Finite) (hs_pos : 0 < ∑' x : Zd d, (s x) ^ 2) :
    let norm1 := ∑' x : Zd d, |s x|
    let norm2sq := ∑' x : Zd d, (s x) ^ 2
    let m := norm1 ^ 2 / norm2sq
    ((1 / 2 : ℝ) * (2 * C_S) ^ (-(1 : ℝ) / (d : ℝ))) * norm2sq * m ^ (-(1 : ℝ) / (d : ℝ)) ≤
      ∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
        phi_torus B p := by
  classical
  dsimp only
  let norm1 : ℝ := ∑' x : Zd d, |s x|
  let norm2sq : ℝ := ∑' x : Zd d, (s x) ^ 2
  let m : ℝ := norm1 ^ 2 / norm2sq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hnorm1_pos : 0 < norm1 := by
    by_contra hle
    push_neg at hle
    have h_all0 : ∀ x : Zd d, s x = 0 := by
      intro x
      have hsum_abs : Summable (fun y : Zd d => |s y|) :=
        summable_of_ne_finset_zero (s := hs.toFinset) fun y hy => by
          have : s y = 0 := by
            by_contra hne
            exact hy (hs.mem_toFinset.mpr hne)
          simp [this]
      have hx_le : |s x| ≤ norm1 := hsum_abs.le_tsum x fun j _ => abs_nonneg _
      exact abs_eq_zero.mp (le_antisymm (hx_le.trans hle) (abs_nonneg _))
    have hsq0 : norm2sq = 0 := by
      dsimp only [norm2sq]
      simp [h_all0]
    linarith
  have hm_pos : 0 < m := div_pos (sq_pos_of_pos hnorm1_pos) hs_pos
  let q : ℝ := (1 : ℝ) / (d : ℝ)
  let ε : ℝ := ((2 * C_S * m) ^ q)⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr (Real.rpow_pos_of_pos (by positivity) q)
  have hε_pow : C_S * ε ^ d = 1 / (2 * m) := by
    have h1 : ε ^ d = (2 * C_S * m)⁻¹ := by
      dsimp only [ε, q]
      rw [inv_pow, ← Real.rpow_natCast ((2 * C_S * m) ^ ((1 : ℝ) / (d : ℝ))) d,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    rw [h1]
    field_simp [hC_S.ne', hm_pos.ne']
  let F : Td d → ℂ := fun p => ∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p
  have hF_cont : Continuous F := by
    have hF_fin : F = fun p => ∑ x ∈ hs.toFinset, (s x : ℂ) * UnitAddTorus.mFourier (-x) p := by
      ext p
      refine tsum_eq_sum fun x hx => ?_
      have hsx : s x = 0 := by
        by_contra hne
        exact hx (hs.mem_toFinset.mpr hne)
      simp [hsx]
    rw [hF_fin]
    exact continuous_finset_sum _ fun x _ =>
      continuous_const.mul (UnitAddTorus.mFourier (-x)).continuous
  have hFsq_cont : Continuous (fun p : Td d => ‖F p‖ ^ 2) := (hF_cont.norm).pow 2
  have hFsq_int : Integrable (fun p : Td d => ‖F p‖ ^ 2) (volume : Measure (Td d)) :=
    hFsq_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFphi_int : Integrable (fun p : Td d => ‖F p‖ ^ 2 * phi_torus B p)
      (volume : Measure (Td d)) :=
    (hFsq_cont.mul (phi_torus_continuous hBm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS_meas : MeasurableSet (S_torus B ε) :=
    (isClosed_le (phi_torus_continuous hBm) continuous_const).measurableSet
  have h_on_S : ∫ p in S_torus B ε, ‖F p‖ ^ 2 ≤ norm2sq / 2 := by
    have h_pt : ∀ p ∈ S_torus B ε, ‖F p‖ ^ 2 ≤ norm1 ^ 2 := by
      intro p _
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_trigPoly_le s hs p) 2
    calc ∫ p in S_torus B ε, ‖F p‖ ^ 2
        ≤ ∫ _p in S_torus B ε, norm1 ^ 2 :=
            MeasureTheory.setIntegral_mono_on hFsq_int.integrableOn
              (integrableOn_const (hs := measure_ne_top volume _)) hS_meas h_pt
      _ = volume.real (S_torus B ε) * norm1 ^ 2 := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ (C_S * ε ^ d) * norm1 ^ 2 :=
            mul_le_mul_of_nonneg_right (hS_bound ε hε_pos.le) (sq_nonneg _)
      _ = norm2sq / 2 := by
            rw [hε_pow]
            dsimp only [m]
            field_simp [hnorm1_pos.ne', hs_pos.ne']
  have h_on_Sc : norm2sq / 2 ≤ ∫ p in (S_torus B ε)ᶜ, ‖F p‖ ^ 2 := by
    have h_add := MeasureTheory.integral_add_compl hS_meas hFsq_int
    have h_tot : ∫ p : Td d, ‖F p‖ ^ 2 = norm2sq := integral_norm_sq_trigPoly s hs
    linarith
  have h_lower_int : ε * (norm2sq / 2) ≤ ∫ p : Td d, ‖F p‖ ^ 2 * phi_torus B p := by
    calc ε * (norm2sq / 2)
        ≤ ε * ∫ p in (S_torus B ε)ᶜ, ‖F p‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h_on_Sc hε_pos.le
      _ = ∫ p in (S_torus B ε)ᶜ, ‖F p‖ ^ 2 * ε := by
            rw [mul_comm, ← MeasureTheory.integral_mul_const]
      _ ≤ ∫ p in (S_torus B ε)ᶜ, ‖F p‖ ^ 2 * phi_torus B p := by
            refine MeasureTheory.setIntegral_mono_on (hFsq_int.mul_const ε).integrableOn
              hFphi_int.integrableOn hS_meas.compl fun p hp => ?_
            have hlt : ε < phi_torus B p := not_le.mp hp
            exact mul_le_mul_of_nonneg_left hlt.le (sq_nonneg _)
      _ ≤ ∫ p : Td d, ‖F p‖ ^ 2 * phi_torus B p :=
            MeasureTheory.setIntegral_le_integral hFphi_int
              (Filter.Eventually.of_forall fun p =>
                mul_nonneg (sq_nonneg _) (phi_torus_nonneg B p))
  have hε_eq : ε * (norm2sq / 2) =
      ((1 / 2 : ℝ) * (2 * C_S) ^ (-(1 : ℝ) / (d : ℝ))) * norm2sq * m ^ (-(1 : ℝ) / (d : ℝ)) := by
    have h1 : ε = (2 * C_S) ^ (-q) * m ^ (-q) := by
      dsimp only [ε]
      rw [Real.mul_rpow (by positivity) hm_pos.le, mul_inv,
        ← Real.rpow_neg (by positivity), ← Real.rpow_neg hm_pos.le]
    have hq_neg : -q = -(1 : ℝ) / (d : ℝ) := by
      dsimp only [q]
      ring
    rw [h1, hq_neg]
    ring
  rwa [← hε_eq]

/-! #### 4C. Step D: Lattice almost-periods, parallelotope `Q`, Brunn–Minkowski, and eq. (6.4) -/

private lemma phi_lat_pos_of_ne_zero {d : ℕ} {A : Finset (Zd d)} (hAne : A.Nonempty)
    {h : Zd d} (hh : h ≠ 0) : 1 ≤ phi_lat A h := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hh
  dsimp only [Pi.zero_apply] at hj₀
  rcases lt_or_gt_of_ne hj₀ with hneg | hpos
  · obtain ⟨x_max, hx_mem, hx_ge⟩ := A.exists_max_image (fun x => x j₀) hAne
    have hx_sdiff : x_max ∈ A \ A.image (fun y => y + h) := by
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨hx_mem, ?_⟩
      rintro ⟨y, hyA, hyx⟩
      have h_le : y j₀ ≤ x_max j₀ := hx_ge y hyA
      have h_eq : y j₀ + h j₀ = x_max j₀ := congr_fun hyx j₀
      omega
    exact Finset.card_pos.mpr ⟨x_max, hx_sdiff⟩
  · obtain ⟨x_min, hx_mem, hx_le⟩ := A.exists_min_image (fun x => x j₀) hAne
    have hx_sdiff : x_min ∈ A \ A.image (fun y => y + h) := by
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨hx_mem, ?_⟩
      rintro ⟨y, hyA, hyx⟩
      have h_ge : x_min j₀ ≤ y j₀ := hx_le y hyA
      have h_eq : y j₀ + h j₀ = x_min j₀ := congr_fun hyx j₀
      omega
    exact Finset.card_pos.mpr ⟨x_min, hx_sdiff⟩

private lemma phi_lat_finset_sum_le {d : ℕ} {ι : Type*} (A : Finset (Zd d))
    (s : Finset ι) (f : ι → Zd d) :
    phi_lat A (∑ i ∈ s, f i) ≤ ∑ i ∈ s, phi_lat A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [phi_lat_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (phi_lat_subadd A (f a) (∑ i ∈ s, f i)).trans (Nat.add_le_add_left ih _)

private lemma S_lat_finite_of_lt_card {d : ℕ} (A : Finset (Zd d)) {ε : ℝ}
    (hε : ε < (A.card : ℝ)) : (S_lat A ε).Finite := by
  refine (phi_lat_eq_card_of_large A).subset fun h hh => ?_
  have hlt : (phi_lat A h : ℝ) < (A.card : ℝ) := lt_of_le_of_lt hh hε
  exact_mod_cast hlt

private lemma parallelotope_coset_bounds {d : ℕ} (n : Fin d → Zd d)
    (hdet : (Matrix.of fun i j : Fin d => (n j i : ℝ)).det ≠ 0)
    (A : Finset (Zd d)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε_lt : ε < (A.card : ℝ)) :
    let M_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => n j i
    let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (n j i : ℝ)
    let D_int : ℕ := M_int.det.natAbs
    let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
    let Q : Set (PDE.Vec d) :=
      (Matrix.toLin' M_real) '' Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
    let K : Set (PDE.Vec d) := (emb '' S_lat A ε) + Q
    IsCompact K ∧ K.Nonempty ∧
      ((D_int : ℝ) / ((D_int : ℝ) ^ d)) * ((S_lat A ε).ncard : ℝ) ≤ volume.real K ∧
      volume.real K ≤ (D_int : ℝ) * ((S_lat A ε).ncard : ℝ) := by
  classical
  dsimp only
  let M_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j => n j i
  let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (n j i : ℝ)
  let D_int : ℕ := M_int.det.natAbs
  let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
  let L_M : PDE.Vec d →ₗ[ℝ] PDE.Vec d := Matrix.toLin' M_real
  let unitCube : Set (PDE.Vec d) := Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  let openCube : Set (PDE.Vec d) := Set.univ.pi (fun _ : Fin d => Set.Ioo (0 : ℝ) 1)
  let Q : Set (PDE.Vec d) := L_M '' unitCube
  let Q_open : Set (PDE.Vec d) := L_M '' openCube
  let K : Set (PDE.Vec d) := (emb '' S_lat A ε) + Q
  have hM_cast : M_real = (Int.castRingHom ℝ).mapMatrix M_int := by
    ext i j
    simp [M_real, M_int, RingHom.mapMatrix_apply]
  have hdet_cast : M_real.det = (M_int.det : ℝ) := by
    rw [hM_cast, ← RingHom.map_det, Int.coe_castRingHom]
  have hdet_int_ne : M_int.det ≠ 0 := by
    intro h0
    apply hdet
    rw [hdet_cast, h0, Int.cast_zero]
  have hD_pos : 0 < D_int := Int.natAbs_pos.mpr hdet_int_ne
  haveI : NeZero D_int := ⟨hD_pos.ne'⟩
  have hdet_abs : |M_real.det| = (D_int : ℝ) := by
    rw [hdet_cast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hL_det : LinearMap.det L_M = M_real.det := LinearMap.det_toLin' M_real
  have hL_det_ne : LinearMap.det L_M ≠ 0 := by rwa [hL_det]
  let e_M : PDE.Vec d ≃L[ℝ] PDE.Vec d := (L_M.equivOfDetNeZero hL_det_ne).toContinuousLinearEquiv
  have he_M_coe : (e_M : PDE.Vec d → PDE.Vec d) = L_M := rfl
  have hQ_comp : IsCompact Q :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image
      (by rw [← he_M_coe]; exact e_M.continuous)
  have hQ_ne : Q.Nonempty := ⟨L_M 0, 0, fun i _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hS_fin : (S_lat A ε).Finite := S_lat_finite_of_lt_card A hε_lt
  have hS_ne : (S_lat A ε).Nonempty := ⟨0, by simp [S_lat, phi_lat_zero, hε0]⟩
  have hK_comp : IsCompact K := ((hS_fin.image emb).isCompact).add hQ_comp
  have hK_ne : K.Nonempty := (hS_ne.image emb).add hQ_ne
  have hvol_unit : volume unitCube = 1 := by
    dsimp only [unitCube]
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Icc]
  have hvol_open : volume openCube = 1 := by
    dsimp only [openCube]
    rw [MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ioo]
  have hvol_Q : volume Q = ENNReal.ofReal (D_int : ℝ) := by
    dsimp only [Q]
    rw [Measure.addHaar_image_linearMap (volume : Measure (PDE.Vec d)) L_M unitCube,
      hL_det, hdet_abs, hvol_unit, mul_one]
  have hvol_Q_open : volume Q_open = ENNReal.ofReal (D_int : ℝ) := by
    dsimp only [Q_open]
    rw [Measure.addHaar_image_linearMap (volume : Measure (PDE.Vec d)) L_M openCube,
      hL_det, hdet_abs, hvol_open, mul_one]
  have hQ_open_meas : MeasurableSet Q_open := by
    have h_open : IsOpen Q_open := by
      dsimp only [Q_open]
      rw [← he_M_coe]
      exact e_M.toHomeomorph.isOpenMap _ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    exact h_open.measurableSet
  let F : Finset (Zd d) := hS_fin.toFinset
  have hF_card : (F.card : ℝ) = ((S_lat A ε).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card _ hS_fin]
  have hK_union : K = ⋃ x ∈ F, (emb x +ᵥ Q) := by
    ext z
    simp only [K, F, Set.mem_add, Set.mem_image, Set.mem_iUnion, Set.Finite.mem_toFinset,
      Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, q, hq, rfl⟩
      exact ⟨x, hx, q, hq, rfl⟩
    · rintro ⟨x, hx, q, hq, rfl⟩
      exact ⟨emb x, ⟨x, hx, rfl⟩, q, hq, rfl⟩
  have h_upper : volume.real K ≤ (D_int : ℝ) * ((S_lat A ε).ncard : ℝ) := by
    rw [← hF_card, hK_union]
    calc volume.real (⋃ x ∈ F, (emb x +ᵥ Q))
        ≤ ∑ x ∈ F, volume.real (emb x +ᵥ Q) :=
            MeasureTheory.measureReal_biUnion_finset_le F _
      _ = ∑ _x ∈ F, (D_int : ℝ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Measure.real, measure_vadd (volume : Measure (PDE.Vec d)), hvol_Q,
              ENNReal.toReal_ofReal (Nat.cast_nonneg D_int)]
      _ = (D_int : ℝ) * (F.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  let col : Zd d → (Fin d → ZMod D_int) := fun x i => (x i : ZMod D_int)
  obtain ⟨c₀, -, hc₀_max⟩ := Finset.exists_max_image Finset.univ
    (fun c => (F.filter (fun x => col x = c)).card) ⟨0, Finset.mem_univ _⟩
  let F₀ : Finset (Zd d) := F.filter (fun x => col x = c₀)
  have h_pigeon : F.card ≤ D_int ^ d * F₀.card := by
    have h_fib := Finset.sum_card_fiberwise_eq_card_filter F Finset.univ col
    have h_fil_univ : F.filter (fun x => col x ∈ (Finset.univ : Finset (Fin d → ZMod D_int))) = F :=
      Finset.filter_true_of_mem fun _ _ => Finset.mem_univ _
    rw [h_fil_univ] at h_fib
    rw [← h_fib]
    calc ∑ c ∈ (Finset.univ : Finset (Fin d → ZMod D_int)),
            (F.filter (fun x => col x = c)).card
        ≤ ∑ _c ∈ (Finset.univ : Finset (Fin d → ZMod D_int)), F₀.card :=
            Finset.sum_le_sum fun c hc => hc₀_max c hc
      _ = D_int ^ d * F₀.card := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fun,
              ZMod.card, Fintype.card_fin]
  have h_disj : Set.PairwiseDisjoint (F₀ : Set (Zd d)) (fun x => emb x +ᵥ Q_open) := by
    intro x hx y hy hxy
    rw [Function.onFun, Set.disjoint_left]
    intro z hzx hzy
    simp only [Set.mem_vadd_set, vadd_eq_add] at hzx hzy
    rcases hzx with ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩
    rcases hzy with ⟨_, ⟨t₂, ht₂, rfl⟩, hzy_eq⟩
    have h_lin_eq : L_M (t₂ - t₁) = emb (x - y) := by
      rw [map_sub]
      ext i
      have hi := congr_fun hzy_eq i
      simp only [Pi.add_apply, Pi.sub_apply, emb, Int.cast_sub] at hi ⊢
      linarith
    rw [Finset.mem_coe] at hx hy
    have hx_col : col x = c₀ := (Finset.mem_filter.mp hx).2
    have hy_col : col y = c₀ := (Finset.mem_filter.mp hy).2
    have hcol_eq : col x = col y := hx_col.trans hy_col.symm
    have hdvd : ∀ i : Fin d, M_int.det ∣ (x i - y i) := by
      intro i
      have hi_zmod : ((x i - y i : ℤ) : ZMod D_int) = 0 := by
        rw [Int.cast_sub, sub_eq_zero]
        exact congr_fun hcol_eq i
      have hdvd_nat : (D_int : ℤ) ∣ (x i - y i) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (x i - y i) D_int).mp hi_zmod
      exact Int.natAbs_dvd.mp hdvd_nat
    choose u hu using hdvd
    let k : Zd d := M_int.adjugate.mulVec u
    have hMk : M_int.mulVec k = x - y := by
      dsimp only [k]
      rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      exact (hu i).symm
    have hLk : L_M (emb k) = emb (x - y) := by
      rw [← hMk]
      ext i
      simp [L_M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, M_real, M_int, emb]
    have ht_eq_k : t₂ - t₁ = emb k := by
      apply e_M.injective
      rw [he_M_coe, h_lin_eq, hLk]
    have hk0 : k = 0 := by
      ext j
      rw [Pi.zero_apply]
      have ht₁_mem : t₁ j ∈ Set.Ioo (0 : ℝ) 1 := ht₁ j (Set.mem_univ j)
      have ht₂_mem : t₂ j ∈ Set.Ioo (0 : ℝ) 1 := ht₂ j (Set.mem_univ j)
      have hkj : (k j : ℝ) = t₂ j - t₁ j := (congr_fun ht_eq_k j).symm
      have hlt1 : ((-1 : ℤ) : ℝ) < (k j : ℝ) := by
        push_cast
        linarith [ht₁_mem.1, ht₁_mem.2, ht₂_mem.1, ht₂_mem.2]
      have hlt2 : (k j : ℝ) < ((1 : ℤ) : ℝ) := by
        push_cast
        linarith [ht₁_mem.1, ht₁_mem.2, ht₂_mem.1, ht₂_mem.2]
      have h_int1 : (-1 : ℤ) < k j := Int.cast_lt.mp hlt1
      have h_int2 : k j < (1 : ℤ) := Int.cast_lt.mp hlt2
      omega
    have hxy0 : x - y = 0 := by
      rw [← hMk, hk0, Matrix.mulVec_zero]
    exact hxy (sub_eq_zero.mp hxy0)
  have h_sub_open : (⋃ x ∈ F₀, (emb x +ᵥ Q_open)) ⊆ K := by
    rw [hK_union]
    intro z hz
    simp only [Set.mem_iUnion] at hz ⊢
    rcases hz with ⟨x, hx0, hz_mem⟩
    refine ⟨x, (Finset.mem_filter.mp hx0).1, ?_⟩
    rcases hz_mem with ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨L_M t, ⟨t, fun i hi => Set.Ioo_subset_Icc_self (ht i hi), rfl⟩, rfl⟩
  have h_meas_tr : ∀ x ∈ F₀, MeasurableSet (emb x +ᵥ Q_open) := by
    intro x _
    have h_pre : emb x +ᵥ Q_open = (fun z : PDE.Vec d => -emb x + z) ⁻¹' Q_open := by
      ext z
      simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
      exact ⟨fun ⟨q, hq, hxq⟩ => by rwa [← hxq, neg_add_cancel_left],
        fun hz => ⟨-emb x + z, hz, add_neg_cancel_left _ _⟩⟩
    rw [h_pre]
    exact (continuous_const.add continuous_id).measurable hQ_open_meas
  have h_lower : ((D_int : ℝ) / ((D_int : ℝ) ^ d)) * ((S_lat A ε).ncard : ℝ) ≤ volume.real K := by
    have hD_pow_pos : (0 : ℝ) < (D_int : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hD_pos) d
    have h_pig_real : ((S_lat A ε).ncard : ℝ) / ((D_int : ℝ) ^ d) ≤ (F₀.card : ℝ) := by
      rw [← hF_card, div_le_iff₀ hD_pow_pos, mul_comm]
      exact_mod_cast h_pigeon
    have h_fin_tr : ∀ x ∈ F₀, volume (emb x +ᵥ Q_open) ≠ ∞ := by
      intro x _
      rw [measure_vadd (volume : Measure (PDE.Vec d)), hvol_Q_open]
      exact ENNReal.ofReal_ne_top
    calc ((D_int : ℝ) / ((D_int : ℝ) ^ d)) * ((S_lat A ε).ncard : ℝ)
        = (D_int : ℝ) * (((S_lat A ε).ncard : ℝ) / ((D_int : ℝ) ^ d)) := by ring
      _ ≤ (D_int : ℝ) * (F₀.card : ℝ) :=
          mul_le_mul_of_nonneg_left h_pig_real (Nat.cast_nonneg D_int)
      _ = ∑ x ∈ F₀, volume.real (emb x +ᵥ Q_open) := by
          have h_each : ∀ x ∈ F₀, volume.real (emb x +ᵥ Q_open) = (D_int : ℝ) := by
            intro x _
            simp [Measure.real, measure_vadd (volume : Measure (PDE.Vec d)), hvol_Q_open,
              ENNReal.toReal_ofReal (Nat.cast_nonneg D_int)]
          rw [Finset.sum_congr rfl h_each, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = volume.real (⋃ x ∈ F₀, (emb x +ᵥ Q_open)) :=
          (MeasureTheory.measureReal_biUnion_finset h_disj h_meas_tr h_fin_tr).symm
      _ ≤ volume.real K :=
          MeasureTheory.measureReal_mono h_sub_open hK_comp.measure_lt_top.ne
  exact ⟨hK_comp, hK_ne, h_lower, h_upper⟩

private lemma parallelotope_sumset_subset {d : ℕ} (n : Fin d → Zd d)
    (A : Finset (Zd d)) {e : ℕ} (he : ∀ j : Fin d, phi_lat A (n j) ≤ e) (ε : ℝ) :
    let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (n j i : ℝ)
    let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
    let Q : Set (PDE.Vec d) :=
      (Matrix.toLin' M_real) '' Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
    (((emb '' S_lat A ε) + Q) + ((emb '' S_lat A ε) + Q)) ⊆
      (emb '' S_lat A (2 * ε + (d : ℝ) * (e : ℝ))) + Q := by
  classical
  dsimp only
  let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (n j i : ℝ)
  let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
  let L_M : PDE.Vec d →ₗ[ℝ] PDE.Vec d := Matrix.toLin' M_real
  let unitCube : Set (PDE.Vec d) := Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  let Q : Set (PDE.Vec d) := L_M '' unitCube
  rintro z ⟨_, ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨t₁, ht₁, rfl⟩, rfl⟩,
    _, ⟨_, ⟨x₂, hx₂, rfl⟩, _, ⟨t₂, ht₂, rfl⟩, rfl⟩, rfl⟩
  let δ : Fin d → ℤ := fun j => if 1 < t₁ j + t₂ j then 1 else 0
  let t' : PDE.Vec d := fun j => (t₁ j + t₂ j) - (δ j : ℝ)
  have ht'_mem : t' ∈ unitCube := by
    intro j _
    have h₁ : t₁ j ∈ Set.Icc (0 : ℝ) 1 := ht₁ j (Set.mem_univ j)
    have h₂ : t₂ j ∈ Set.Icc (0 : ℝ) 1 := ht₂ j (Set.mem_univ j)
    dsimp only [t', δ]
    split_ifs with hgt
    · simp only [Int.cast_one]
      exact ⟨by linarith [h₁.1, h₁.2, h₂.1, h₂.2], by linarith [h₁.1, h₁.2, h₂.1, h₂.2]⟩
    · simp only [Int.cast_zero, sub_zero]
      exact ⟨by linarith [h₁.1, h₂.1], by linarith⟩
  let x' : Zd d := x₁ + x₂ + ∑ j : Fin d, δ j • n j
  have hx'_mem : x' ∈ S_lat A (2 * ε + (d : ℝ) * (e : ℝ)) := by
    have h_sub1 : phi_lat A x' ≤
        phi_lat A x₁ + phi_lat A x₂ + ∑ j : Fin d, phi_lat A (δ j • n j) := by
      calc phi_lat A (x₁ + x₂ + ∑ j : Fin d, δ j • n j)
          ≤ phi_lat A (x₁ + x₂) + phi_lat A (∑ j : Fin d, δ j • n j) :=
              phi_lat_subadd A (x₁ + x₂) _
        _ ≤ (phi_lat A x₁ + phi_lat A x₂) + ∑ j : Fin d, phi_lat A (δ j • n j) :=
              Nat.add_le_add (phi_lat_subadd A x₁ x₂) (phi_lat_finset_sum_le A Finset.univ _)
    have h_sum_e : ∑ j : Fin d, phi_lat A (δ j • n j) ≤ d * e := by
      calc ∑ j : Fin d, phi_lat A (δ j • n j)
          ≤ ∑ _j : Fin d, e := by
              refine Finset.sum_le_sum fun j _ => ?_
              dsimp only [δ]
              split_ifs
              · simpa only [one_smul] using he j
              · simp [phi_lat_zero]
        _ = d * e := by simp
    have h_nat : phi_lat A x' ≤ phi_lat A x₁ + phi_lat A x₂ + d * e :=
      h_sub1.trans (Nat.add_le_add_left h_sum_e _)
    have h_real : (phi_lat A x' : ℝ) ≤
        (phi_lat A x₁ : ℝ) + (phi_lat A x₂ : ℝ) + (d : ℝ) * (e : ℝ) := by
      exact_mod_cast h_nat
    have hx₁_le : (phi_lat A x₁ : ℝ) ≤ ε := hx₁
    have hx₂_le : (phi_lat A x₂ : ℝ) ≤ ε := hx₂
    change (phi_lat A x' : ℝ) ≤ 2 * ε + (d : ℝ) * (e : ℝ)
    linarith
  refine ⟨emb x', ⟨x', hx'_mem, rfl⟩, L_M t', ⟨t', ht'_mem, rfl⟩, ?_⟩
  ext i
  simp only [Pi.add_apply, emb, x', Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Int.cast_add, Int.cast_sum, Int.cast_mul, L_M, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, M_real, Matrix.of_apply, t']
  have h_sum_eq : ∑ j : Fin d, (n j i : ℝ) * ((t₁ j + t₂ j) - (δ j : ℝ)) =
      (∑ j : Fin d, (n j i : ℝ) * t₁ j) + (∑ j : Fin d, (n j i : ℝ) * t₂ j) -
        ∑ j : Fin d, (δ j : ℝ) * (n j i : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h_sum_eq]
  ring

private lemma parallelotope_brunn_minkowski_step {d : ℕ} (hd : 1 ≤ d) (n : Fin d → Zd d)
    (hdet : (Matrix.of fun i j : Fin d => (n j i : ℝ)).det ≠ 0)
    (A : Finset (Zd d)) {e : ℕ} (he : ∀ j : Fin d, phi_lat A (n j) ≤ e)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε2_lt : 2 * ε + (d : ℝ) * (e : ℝ) < (A.card : ℝ)) :
    let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (n j i : ℝ)
    let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
    let Q : Set (PDE.Vec d) :=
      (Matrix.toLin' M_real) '' Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
    ((2 : ℝ) ^ d) * volume.real ((emb '' S_lat A ε) + Q) ≤
      volume.real ((emb '' S_lat A (2 * ε + (d : ℝ) * (e : ℝ))) + Q) := by
  dsimp only
  let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (n j i : ℝ)
  let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
  let Q : Set (PDE.Vec d) :=
    (Matrix.toLin' M_real) '' Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  let K₁ : Set (PDE.Vec d) := (emb '' S_lat A ε) + Q
  let K₂ : Set (PDE.Vec d) := (emb '' S_lat A (2 * ε + (d : ℝ) * (e : ℝ))) + Q
  have hde_nonneg : 0 ≤ (d : ℝ) * (e : ℝ) := by positivity
  have hε_lt : ε < (A.card : ℝ) := by linarith
  have hε2_nonneg : 0 ≤ 2 * ε + (d : ℝ) * (e : ℝ) := by positivity
  obtain ⟨hK₁_comp, hK₁_ne, -, -⟩ := parallelotope_coset_bounds n hdet A hε0 hε_lt
  obtain ⟨hK₂_comp, -, -, -⟩ := parallelotope_coset_bounds n hdet A hε2_nonneg hε2_lt
  have hBM := PDE.BrunnMinkowskiProof.result d hd K₁ K₁ hK₁_comp hK₁_comp hK₁_ne hK₁_ne
  have h_sub : K₁ + K₁ ⊆ K₂ := parallelotope_sumset_subset n A he ε
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h_enn : (2 : ℝ≥0∞) * (volume K₁) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (volume K₂) ^ ((1 : ℝ) / (d : ℝ)) := by
    rw [two_mul]
    exact hBM.trans (ENNReal.rpow_le_rpow (measure_mono h_sub) (by positivity))
  have h_pow : ((2 : ℝ≥0∞) * (volume K₁) ^ ((1 : ℝ) / (d : ℝ))) ^ d ≤
      ((volume K₂) ^ ((1 : ℝ) / (d : ℝ))) ^ d := pow_le_pow_left' h_enn d
  have h_cancel : ∀ u : ℝ≥0∞, (u ^ ((1 : ℝ) / (d : ℝ))) ^ d = u := by
    intro u
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne',
      ENNReal.rpow_one]
  rw [mul_pow, h_cancel, h_cancel] at h_pow
  have h_toreal := ENNReal.toReal_mono hK₂_comp.measure_lt_top.ne h_pow
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h_toreal
  exact h_toreal

private lemma eq_6_4_lat {d : ℕ} (hd : 1 ≤ d) (n : Fin d → Zd d)
    (hdet : (Matrix.of fun i j : Fin d => (n j i : ℝ)).det ≠ 0)
    {A : Finset (Zd d)} (hAne : A.Nonempty)
    {e : ℕ} (he : ∀ i : Fin d, phi_lat A (n i) ≤ e) (j : ℕ)
    (hj_scale : (d : ℝ) * (e : ℝ) ≤ (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ)) :
    let D_int : ℕ := (Matrix.of fun i k : Fin d => n k i).det.natAbs
    ((S_lat A ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ))).ncard : ℝ) ≤
      (3 * (2 : ℝ) ^ d * (D_int : ℝ) ^ d) * (((2 : ℝ) ^ d) ^ j)⁻¹ * (A.card : ℝ) := by
  dsimp only
  let M_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i k => n k i
  let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (n k i : ℝ)
  let D_int : ℕ := M_int.det.natAbs
  let emb : Zd d → PDE.Vec d := fun x i => (x i : ℝ)
  let Q : Set (PDE.Vec d) :=
    (Matrix.toLin' M_real) '' Set.univ.pi (fun _ : Fin d => Set.Icc (0 : ℝ) 1)
  let w : ℝ → ℝ := fun t => volume.real ((emb '' S_lat A t) + Q)
  let ε : ℕ → ℝ := fun k => (2 : ℝ) ^ (-(↑k + 1 : ℤ)) * (A.card : ℝ)
  change ((S_lat A (ε j)).ncard : ℝ) ≤
    (3 * (2 : ℝ) ^ d * (D_int : ℝ) ^ d) * (((2 : ℝ) ^ d) ^ j)⁻¹ * (A.card : ℝ)
  have hM_cast : M_real = (Int.castRingHom ℝ).mapMatrix M_int := by
    ext i k
    simp [M_real, M_int, RingHom.mapMatrix_apply]
  have hdet_cast : M_real.det = (M_int.det : ℝ) := by
    rw [hM_cast, ← RingHom.map_det, Int.coe_castRingHom]
  have hdet_int_ne : M_int.det ≠ 0 := by
    intro h0
    apply hdet
    change M_real.det = 0
    rw [hdet_cast, h0, Int.cast_zero]
  have hD_pos : 0 < D_int := Int.natAbs_pos.mpr hdet_int_ne
  have hA_ge1 : (1 : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hAne
  have h_ncard_0 : ((S_lat A (ε 0)).ncard : ℝ) ≤ 3 * (A.card : ℝ) := by
    have h0 := (lemma_2_1_lat hAne 0).2
    change ((S_lat A (ε 0)).ncard : ℝ) ≤
      1 + (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * (A.card : ℝ) at h0
    have h_zpow1 : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) = 2 := by norm_num
    rw [h_zpow1] at h0
    linarith
  cases j with
  | zero =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d * (D_int : ℝ) ^ d := by
      have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have hD1 : (1 : ℝ) ≤ (D_int : ℝ) := by
        have hD1_nat : 1 ≤ D_int := hD_pos
        exact_mod_cast hD1_nat
      have hDd : (1 : ℝ) ≤ (D_int : ℝ) ^ d := one_le_pow₀ hD1
      nlinarith
    simp only [pow_zero, inv_one, mul_one]
    nlinarith
  | succ m =>
    have hε_step : ∀ k : ℕ, 2 * ε (k + 1) = ε k := by
      intro k
      dsimp only [ε]
      have hz : (-(↑(k + 1) + 1 : ℤ)) = (-(↑k + 1 : ℤ)) - 1 := by push_cast; ring
      rw [hz, zpow_sub₀ (by norm_num)]
      ring
    let y : ℕ → ℝ := fun k => (2 : ℝ) ^ k * ε m
    have hy_step : ∀ k : ℕ, 2 * y k = y (k + 1) := by
      intro k
      dsimp only [y]
      rw [pow_succ']
      ring
    have hy_m : y m = ε 0 := by
      dsimp only [y, ε]
      have hz : (2 : ℝ) ^ m * (2 : ℝ) ^ (-(↑m + 1 : ℤ)) = (2 : ℝ) ^ (-(↑(0 : ℕ) + 1 : ℤ)) := by
        rw [← zpow_natCast (2 : ℝ) m, ← zpow_add₀ (by norm_num)]
        congr 1
        push_cast
        ring
      calc (2 : ℝ) ^ m * ((2 : ℝ) ^ (-(↑m + 1 : ℤ)) * (A.card : ℝ))
          = ((2 : ℝ) ^ m * (2 : ℝ) ^ (-(↑m + 1 : ℤ))) * (A.card : ℝ) := by ring
        _ = (2 : ℝ) ^ (-(↑(0 : ℕ) + 1 : ℤ)) * (A.card : ℝ) := by rw [hz]
    have hε0_eq : ε 0 = (A.card : ℝ) / 2 := by
      dsimp only [ε]
      have hz : (2 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1 : ℤ)) = 1 / 2 := by norm_num
      rw [hz]
      ring
    have hde_nonneg : 0 ≤ (d : ℝ) * (e : ℝ) := by positivity
    have hy0_ge : ε (m + 1) ≤ y 0 - (d : ℝ) * (e : ℝ) := by
      have hy0 : y 0 = 2 * ε (m + 1) := by
        dsimp only [y]
        rw [pow_zero, one_mul, ← hε_step m]
      rw [hy0]
      change (d : ℝ) * (e : ℝ) ≤ ε (m + 1) at hj_scale
      linarith
    have h_iter : ∀ k ≤ m,
        (((2 : ℝ) ^ d) ^ k) * w (y 0 - (d : ℝ) * (e : ℝ)) ≤ w (y k - (d : ℝ) * (e : ℝ)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_lt : k < m := Nat.lt_of_succ_le hk
        have ih' := ih (Nat.le_of_lt hk_lt)
        have hyk_ge : (d : ℝ) * (e : ℝ) ≤ y k := by
          have h1 : y 0 ≤ y k := by
            dsimp only [y]
            rw [pow_zero, one_mul]
            exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
          have h0_pos : 0 ≤ ε (m + 1) := by positivity
          linarith
        have hyk1_le : y (k + 1) ≤ ε 0 := by
          rw [← hy_m]
          dsimp only [y]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
        have h_lt_card : 2 * (y k - (d : ℝ) * (e : ℝ)) + (d : ℝ) * (e : ℝ) < (A.card : ℝ) := by
          have h_simp : 2 * (y k - (d : ℝ) * (e : ℝ)) + (d : ℝ) * (e : ℝ) =
              y (k + 1) - (d : ℝ) * (e : ℝ) := by
            rw [← hy_step k]
            ring
          rw [h_simp]
          linarith
        have hBM := parallelotope_brunn_minkowski_step hd n hdet A he
          (sub_nonneg.mpr hyk_ge) h_lt_card
        have h_arg : 2 * (y k - (d : ℝ) * (e : ℝ)) + (d : ℝ) * (e : ℝ) =
            y (k + 1) - (d : ℝ) * (e : ℝ) := by
          rw [← hy_step k]
          ring
        rw [h_arg] at hBM
        rw [pow_succ']
        calc ((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ k) * w (y 0 - (d : ℝ) * (e : ℝ))
            = (2 : ℝ) ^ d * (((2 : ℝ) ^ d) ^ k * w (y 0 - (d : ℝ) * (e : ℝ))) := by ring
          _ ≤ (2 : ℝ) ^ d * w (y k - (d : ℝ) * (e : ℝ)) :=
              mul_le_mul_of_nonneg_left ih' (by positivity)
          _ ≤ w (y (k + 1) - (d : ℝ) * (e : ℝ)) := hBM
    have h_m := h_iter m le_rfl
    rw [hy_m] at h_m
    have hε0_lt : ε 0 < (A.card : ℝ) := by linarith
    have hy0_lt : y 0 - (d : ℝ) * (e : ℝ) < (A.card : ℝ) := by
      have hy0_le : y 0 ≤ ε 0 := by
        rw [← hy_m]
        dsimp only [y]
        rw [pow_zero, one_mul]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      linarith
    have hεm1_lt : ε (m + 1) < (A.card : ℝ) := lt_of_le_of_lt hy0_ge hy0_lt
    have hw_mono : ∀ {a b : ℝ}, a ≤ b → b < (A.card : ℝ) → 0 ≤ b → w a ≤ w b := by
      intro a b hab hb_lt hb0
      obtain ⟨hKb_comp, -, -, -⟩ := parallelotope_coset_bounds n hdet A hb0 hb_lt
      refine MeasureTheory.measureReal_mono ?_ hKb_comp.measure_lt_top.ne
      exact Set.add_subset_add_right (Set.image_mono fun x hx => le_trans hx hab)
    have h_low_m1 :=
      (parallelotope_coset_bounds n hdet A (by positivity : 0 ≤ ε (m + 1)) hεm1_lt).2.2.1
    have h_up_0 :=
      (parallelotope_coset_bounds n hdet A (by positivity : 0 ≤ ε 0) hε0_lt).2.2.2
    have hw_lhs : w (ε (m + 1)) ≤ w (y 0 - (d : ℝ) * (e : ℝ)) :=
      hw_mono hy0_ge hy0_lt (le_trans (by positivity : 0 ≤ ε (m + 1)) hy0_ge)
    have hw_rhs : w (ε 0 - (d : ℝ) * (e : ℝ)) ≤ w (ε 0) :=
      hw_mono (sub_le_self _ hde_nonneg) hε0_lt (by positivity)
    have h_chain :
        (((2 : ℝ) ^ d) ^ m) *
          (((D_int : ℝ) / ((D_int : ℝ) ^ d)) * ((S_lat A (ε (m + 1))).ncard : ℝ)) ≤
        (D_int : ℝ) * (3 * (A.card : ℝ)) := by
      calc (((2 : ℝ) ^ d) ^ m) *
              (((D_int : ℝ) / ((D_int : ℝ) ^ d)) * ((S_lat A (ε (m + 1))).ncard : ℝ))
          ≤ (((2 : ℝ) ^ d) ^ m) * w (ε (m + 1)) :=
              mul_le_mul_of_nonneg_left h_low_m1 (by positivity)
        _ ≤ (((2 : ℝ) ^ d) ^ m) * w (y 0 - (d : ℝ) * (e : ℝ)) :=
              mul_le_mul_of_nonneg_left hw_lhs (by positivity)
        _ ≤ w (ε 0 - (d : ℝ) * (e : ℝ)) := h_m
        _ ≤ w (ε 0) := hw_rhs
        _ ≤ (D_int : ℝ) * ((S_lat A (ε 0)).ncard : ℝ) := h_up_0
        _ ≤ (D_int : ℝ) * (3 * (A.card : ℝ)) :=
              mul_le_mul_of_nonneg_left h_ncard_0 (Nat.cast_nonneg D_int)
    have hD_real_pos : (0 : ℝ) < (D_int : ℝ) := Nat.cast_pos.mpr hD_pos
    have hD_pow_pos : (0 : ℝ) < (D_int : ℝ) ^ d := pow_pos hD_real_pos d
    have h2_pow_pos : (0 : ℝ) < ((2 : ℝ) ^ d) ^ m := by positivity
    rw [pow_succ']
    have h_eq_rhs :
        (3 * (2 : ℝ) ^ d * (D_int : ℝ) ^ d) * (((2 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ m))⁻¹ *
          (A.card : ℝ) =
        ((D_int : ℝ) * (3 * (A.card : ℝ))) /
          ((((2 : ℝ) ^ d) ^ m) * ((D_int : ℝ) / ((D_int : ℝ) ^ d))) := by
      field_simp [hD_real_pos.ne', hD_pow_pos.ne', h2_pow_pos.ne']
    rw [h_eq_rhs, le_div_iff₀ (by positivity)]
    calc ((S_lat A (ε (m + 1))).ncard : ℝ) *
            ((((2 : ℝ) ^ d) ^ m) * ((D_int : ℝ) / ((D_int : ℝ) ^ d)))
        = (((2 : ℝ) ^ d) ^ m) *
            (((D_int : ℝ) / ((D_int : ℝ) ^ d)) * ((S_lat A (ε (m + 1))).ncard : ℝ)) := by ring
      _ ≤ (D_int : ℝ) * (3 * (A.card : ℝ)) := h_chain

/-! #### 4D. Step E: Multiscale tent test functions and synthesis of `theorem_1_5_b_proof` -/

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max (0 : ℝ) b| ≤ |a - b| := by
  rcases le_total (0 : ℝ) a with ha | ha <;> rcases le_total (0 : ℝ) b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_phi_lat_sub_le {d : ℕ} (A : Finset (Zd d)) (x h : Zd d) :
    |(phi_lat A (x - h) : ℝ) - (phi_lat A x : ℝ)| ≤ (phi_lat A h : ℝ) := by
  have h1 : phi_lat A x ≤ phi_lat A (x - h) + phi_lat A h := by
    have h_eq : x = (x - h) + h := (sub_add_cancel x h).symm
    conv_lhs => rw [h_eq]
    exact phi_lat_subadd A (x - h) h
  have h2 : phi_lat A (x - h) ≤ phi_lat A x + phi_lat A h := by
    rw [sub_eq_add_neg, ← phi_lat_neg A h]
    exact phi_lat_subadd A x (-h)
  have h1_r : (phi_lat A x : ℝ) ≤ (phi_lat A (x - h) : ℝ) + (phi_lat A h : ℝ) := by
    exact_mod_cast h1
  have h2_r : (phi_lat A (x - h) : ℝ) ≤ (phi_lat A x : ℝ) + (phi_lat A h : ℝ) := by
    exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private lemma tent_scale_bounds {d : ℕ} {A : Finset (Zd d)} (hAne : A.Nonempty) (j : ℕ) :
    let ε_j : ℝ := (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ)
    let ε_j1 : ℝ := (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * (A.card : ℝ)
    let σ_j : ℝ := ((S_lat A ε_j).ncard : ℝ)
    let σ_j1 : ℝ := ((S_lat A ε_j1).ncard : ℝ)
    let s : Zd d → ℝ := fun x => max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε_j)
    s.support.Finite ∧
      (∑' x : Zd d, |s x|) ≤ σ_j ∧
      (1 / 4 : ℝ) * σ_j1 ≤ (∑' x : Zd d, (s x) ^ 2) ∧
      ∀ h : Zd d,
        (ε_j / (2 * σ_j)) * (∑' x : Zd d, (s x - s (x - h)) ^ 2) ≤
          min ε_j ((phi_lat A h : ℝ) ^ 2 / ε_j) := by
  classical
  dsimp only
  let ε_j : ℝ := (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ)
  let ε_j1 : ℝ := (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * (A.card : ℝ)
  let σ_j : ℝ := ((S_lat A ε_j).ncard : ℝ)
  let σ_j1 : ℝ := ((S_lat A ε_j1).ncard : ℝ)
  let s : Zd d → ℝ := fun x => max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε_j)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hε_pos : 0 < ε_j := by positivity
  have hSj_fin : (S_lat A ε_j).Finite := (lemma_2_1_lat hAne j).1
  have hSj1_fin : (S_lat A ε_j1).Finite := (lemma_2_1_lat hAne (j + 1)).1
  have hSj_ne : (S_lat A ε_j).Nonempty := ⟨0, by simp [S_lat, phi_lat_zero, hε_pos.le]⟩
  have hσj_pos : 0 < σ_j := Nat.cast_pos.mpr ((Set.ncard_pos hSj_fin).mpr hSj_ne)
  have h_supp_sub : s.support ⊆ S_lat A ε_j := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    change ¬((phi_lat A x : ℝ) ≤ ε_j) at hnot
    push_neg at hnot
    have hneg : 1 - (phi_lat A x : ℝ) / ε_j < 0 := by
      rw [sub_neg, lt_div_iff₀ hε_pos, one_mul]
      exact hnot
    have hs0 : s x = 0 := max_eq_left hneg.le
    exact hx hs0
  have hs_fin : s.support.Finite := hSj_fin.subset h_supp_sub
  let Fj : Finset (Zd d) := hSj_fin.toFinset
  let Fj1 : Finset (Zd d) := hSj1_fin.toFinset
  have hFj_card : (Fj.card : ℝ) = σ_j := by
    dsimp only [Fj, σ_j]
    rw [Set.ncard_eq_toFinset_card _ hSj_fin]
  have hFj1_card : (Fj1.card : ℝ) = σ_j1 := by
    dsimp only [Fj1, σ_j1]
    rw [Set.ncard_eq_toFinset_card _ hSj1_fin]
  have hs_range : ∀ x : Zd d, 0 ≤ s x ∧ s x ≤ 1 := by
    intro x
    refine ⟨le_max_left 0 _, max_le zero_le_one ?_⟩
    have hdiv : 0 ≤ (phi_lat A x : ℝ) / ε_j := by positivity
    linarith
  have h_norm1 : (∑' x : Zd d, |s x|) ≤ σ_j := by
    have h_eq : (∑' x : Zd d, |s x|) = ∑ x ∈ Fj, |s x| := by
      refine tsum_eq_sum fun x hx => ?_
      have hx_not : x ∉ s.support := fun h => hx (hSj_fin.mem_toFinset.mpr (h_supp_sub h))
      rw [Function.notMem_support.mp hx_not, abs_zero]
    rw [h_eq, ← hFj_card]
    calc ∑ x ∈ Fj, |s x|
        ≤ ∑ _x ∈ Fj, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_of_nonneg (hs_range x).1]
            exact (hs_range x).2
      _ = (Fj.card : ℝ) := by simp
  have hε_half : ε_j1 = ε_j / 2 := by
    dsimp only [ε_j1, ε_j]
    have hz : (-(↑(j + 1) + 1 : ℤ)) = (-(↑j + 1 : ℤ)) - 1 := by push_cast; ring
    rw [hz, zpow_sub₀ (by norm_num)]
    ring
  have hFj1_sub : Fj1 ⊆ Fj := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    change (phi_lat A x : ℝ) ≤ ε_j1 at hx
    change (phi_lat A x : ℝ) ≤ ε_j
    linarith
  have h_norm2sq : (1 / 4 : ℝ) * σ_j1 ≤ ∑' x : Zd d, (s x) ^ 2 := by
    have h_eq : (∑' x : Zd d, (s x) ^ 2) = ∑ x ∈ Fj, (s x) ^ 2 := by
      refine tsum_eq_sum fun x hx => ?_
      have hx_not : x ∉ s.support := fun h => hx (hSj_fin.mem_toFinset.mpr (h_supp_sub h))
      rw [Function.notMem_support.mp hx_not]
      norm_num
    rw [h_eq, ← hFj1_card]
    calc (1 / 4 : ℝ) * (Fj1.card : ℝ)
        = ∑ _x ∈ Fj1, (1 / 4 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ x ∈ Fj1, (s x) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx_mem : (phi_lat A x : ℝ) ≤ ε_j1 := hSj1_fin.mem_toFinset.mp hx
            have h_half : 1 / 2 ≤ s x := by
              refine le_trans ?_ (le_max_right 0 _)
              rw [hε_half] at hx_mem
              have hdiv : (phi_lat A x : ℝ) / ε_j ≤ 1 / 2 := by
                rw [div_le_iff₀ hε_pos]
                linarith
              linarith
            nlinarith
      _ ≤ ∑ x ∈ Fj, (s x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hFj1_sub fun _ _ _ => sq_nonneg _
  refine ⟨hs_fin, h_norm1, h_norm2sq, fun h => ?_⟩
  let U : Finset (Zd d) := Fj ∪ Fj.image (fun y => y + h)
  have hU_card : (U.card : ℝ) ≤ 2 * σ_j := by
    have h_nat : U.card ≤ 2 * Fj.card := by
      calc U.card
          ≤ Fj.card + (Fj.image (fun y => y + h)).card := Finset.card_union_le _ _
        _ ≤ Fj.card + Fj.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * Fj.card := (two_mul _).symm
    rw [← hFj_card]
    exact_mod_cast h_nat
  have h_diff_eq : (∑' x : Zd d, (s x - s (x - h)) ^ 2) = ∑ x ∈ U, (s x - s (x - h)) ^ 2 := by
    refine tsum_eq_sum fun x hx => ?_
    rw [Finset.mem_union, not_or] at hx
    have hsx : s x = 0 := by
      by_contra hne
      exact hx.1 (hSj_fin.mem_toFinset.mpr (h_supp_sub hne))
    have hsxh : s (x - h) = 0 := by
      by_contra hne
      apply hx.2
      rw [Finset.mem_image]
      exact ⟨x - h, hSj_fin.mem_toFinset.mpr (h_supp_sub hne), sub_add_cancel x h⟩
    simp [hsx, hsxh]
  have h_pt : ∀ x : Zd d,
      (s x - s (x - h)) ^ 2 ≤ min (1 : ℝ) ((phi_lat A h : ℝ) ^ 2 / ε_j ^ 2) := by
    intro x
    refine le_min ?_ ?_
    · have habs1 : |s x - s (x - h)| ≤ 1 := by
        rw [abs_le]
        constructor <;>
          linarith [(hs_range x).1, (hs_range x).2, (hs_range (x - h)).1, (hs_range (x - h)).2]
      calc (s x - s (x - h)) ^ 2 = |s x - s (x - h)| ^ 2 := (sq_abs _).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs1 2
        _ = 1 := one_pow 2
    · have habs2 : |s x - s (x - h)| ≤ (phi_lat A h : ℝ) / ε_j := by
        calc |s x - s (x - h)|
            ≤ |(1 - (phi_lat A x : ℝ) / ε_j) - (1 - (phi_lat A (x - h) : ℝ) / ε_j)| :=
                abs_max_zero_sub_le _ _
          _ = |(phi_lat A (x - h) : ℝ) - (phi_lat A x : ℝ)| / ε_j := by
                have hsub : (1 - (phi_lat A x : ℝ) / ε_j) -
                    (1 - (phi_lat A (x - h) : ℝ) / ε_j) =
                    ((phi_lat A (x - h) : ℝ) - (phi_lat A x : ℝ)) / ε_j := by ring
                rw [hsub, abs_div, abs_of_pos hε_pos]
          _ ≤ (phi_lat A h : ℝ) / ε_j :=
                div_le_div_of_nonneg_right (abs_phi_lat_sub_le A x h) hε_pos.le
      calc (s x - s (x - h)) ^ 2 = |s x - s (x - h)| ^ 2 := (sq_abs _).symm
        _ ≤ ((phi_lat A h : ℝ) / ε_j) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs2 2
        _ = (phi_lat A h : ℝ) ^ 2 / ε_j ^ 2 := div_pow _ _ 2
  rw [h_diff_eq]
  calc (ε_j / (2 * σ_j)) * ∑ x ∈ U, (s x - s (x - h)) ^ 2
      ≤ (ε_j / (2 * σ_j)) * ∑ _x ∈ U, min (1 : ℝ) ((phi_lat A h : ℝ) ^ 2 / ε_j ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun x _ => h_pt x
    _ = (ε_j / (2 * σ_j)) * ((U.card : ℝ) * min (1 : ℝ) ((phi_lat A h : ℝ) ^ 2 / ε_j ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ε_j / (2 * σ_j)) * ((2 * σ_j) * min (1 : ℝ) ((phi_lat A h : ℝ) ^ 2 / ε_j ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hU_card (le_min zero_le_one (by positivity))
    _ = ε_j * min (1 : ℝ) ((phi_lat A h : ℝ) ^ 2 / ε_j ^ 2) := by
          field_simp [hσj_pos.ne']
    _ = min ε_j ((phi_lat A h : ℝ) ^ 2 / ε_j) := by
          rw [mul_min_of_nonneg _ _ hε_pos.le, mul_one]
          congr 1
          field_simp [hε_pos.ne']

private lemma multiscale_large_bound {d : ℕ} (hd : 1 ≤ d) {B : Set (Td d)}
    (hBm : MeasurableSet B) {C_S : ℝ} (hC_S : 0 < C_S)
    (hS_bound : ∀ ε : ℝ, 0 ≤ ε → volume.real (S_torus B ε) ≤ C_S * ε ^ d)
    (n : Fin d → Zd d) (hdet : (Matrix.of fun i j : Fin d => (n j i : ℝ)).det ≠ 0) :
    ∃ c_large : ℝ, 0 < c_large ∧
      ∀ (A : Finset (Zd d)), A.Nonempty →
        max (16 : ℝ) ((max (4 : ℝ) (d : ℝ)) ^ (4 * d)) ≤ (A.card : ℝ) →
        (∀ i : Fin d, (phi_lat A (n i) : ℝ) ≤
          (A.card : ℝ) ^ (1 - (1 : ℝ) / (2 * (d : ℝ)))) →
        c_large * (A.card : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + (A.card : ℝ)) ≤
          V_lat A B := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let q : ℝ := (1 : ℝ) / (d : ℝ)
  have hq_pos : 0 < q := by positivity
  let p_exp : ℝ := 1 + q
  have hp_pos : 0 < p_exp := by positivity
  have hp_le2 : p_exp ≤ 2 := by
    dsimp only [p_exp, q]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq1 : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 hd_pos.le
    linarith
  let M_int : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i k => n k i
  let M_real : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k => (n k i : ℝ)
  let D_int : ℕ := M_int.det.natAbs
  have hM_cast : M_real = (Int.castRingHom ℝ).mapMatrix M_int := by
    ext i k
    simp [M_real, M_int, RingHom.mapMatrix_apply]
  have hdet_cast : M_real.det = (M_int.det : ℝ) := by
    rw [hM_cast, ← RingHom.map_det, Int.coe_castRingHom]
  have hdet_int_ne : M_int.det ≠ 0 := by
    intro h0
    apply hdet
    change M_real.det = 0
    rw [hdet_cast, h0, Int.cast_zero]
  have hD_pos : 0 < D_int := Int.natAbs_pos.mpr hdet_int_ne
  let C_A : ℝ := 3 * (2 : ℝ) ^ d * (D_int : ℝ) ^ d
  have hC_A_pos : 0 < C_A := by
    have hD_real_pos : (0 : ℝ) < (D_int : ℝ) := Nat.cast_pos.mpr hD_pos
    positivity
  let c_6_2 : ℝ := (1 / 2 : ℝ) * (2 * C_S) ^ (-(1 : ℝ) / (d : ℝ))
  have hc_6_2_pos : 0 < c_6_2 := by
    dsimp only [c_6_2]
    exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  let c_step : ℝ := c_6_2 * ((1 / 8 : ℝ) * (4 : ℝ) ^ (-q) * (C_A ^ q)⁻¹)
  have hc_step_pos : 0 < c_step := by
    dsimp only [c_step]
    have h4 : 0 < (4 : ℝ) ^ (-q) := Real.rpow_pos_of_pos (by norm_num) _
    have hCAq : 0 < (C_A ^ q)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hC_A_pos q)
    positivity
  let c_large : ℝ := (c_step / 4) * ((1 : ℝ) / (8 * (d : ℝ))) * (2 : ℝ) ^ (-(32 * (d : ℝ)))
  have hc_large_pos : 0 < c_large := by
    dsimp only [c_large]
    have h2 : 0 < (2 : ℝ) ^ (-(32 * (d : ℝ))) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  refine ⟨c_large, hc_large_pos, fun A hAne hA_large hn_small => ?_⟩
  let X : ℝ := (A.card : ℝ)
  change c_large * X ^ (1 - q) * Real.log (2 + X) ≤ V_lat A B
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hA_large
  have hX_pos : 0 < X := by linarith
  have hX_max : (max (4 : ℝ) (d : ℝ)) ^ (4 * d) ≤ X := (le_max_right _ _).trans hA_large
  let e : ℕ := (Finset.univ : Finset (Fin d)).sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    (fun i => phi_lat A (n i))
  have he_bound : ∀ i : Fin d, phi_lat A (n i) ≤ e := fun i =>
    Finset.le_sup' (fun k => phi_lat A (n k)) (Finset.mem_univ i)
  have he_small : (e : ℝ) ≤ X ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) := by
    obtain ⟨i_max, -, hi_eq⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hd⟩, Finset.mem_univ _⟩ (fun i : Fin d => phi_lat A (n i))
    have he_eq : e = phi_lat A (n i_max) := hi_eq
    rw [he_eq]
    exact hn_small i_max
  let r : ℝ := X ^ ((1 : ℝ) / (4 * (d : ℝ)))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hX_pos _
  have hr_ge_max : max (4 : ℝ) (d : ℝ) ≤ r := by
    have h1 := Real.rpow_le_rpow (by positivity) hX_max (by positivity : 0 ≤ (1 : ℝ) / (4 * (d : ℝ)))
    have h2 : (((max (4 : ℝ) (d : ℝ)) ^ (4 * d)) ^ ((1 : ℝ) / (4 * (d : ℝ)))) =
        max (4 : ℝ) (d : ℝ) := by
      rw [← Real.rpow_natCast (max (4 : ℝ) (d : ℝ)) (4 * d), ← Real.rpow_mul (by positivity)]
      have hexp : ((4 * d : ℕ) : ℝ) * ((1 : ℝ) / (4 * (d : ℝ))) = 1 := by
        push_cast
        field_simp [hd_pos.ne']
      rw [hexp, Real.rpow_one]
    rwa [h2] at h1
  have hr4 : 4 ≤ r := (le_max_left _ _).trans hr_ge_max
  have hrd : (d : ℝ) ≤ r := (le_max_right _ _).trans hr_ge_max
  have hde_r_le : ((d : ℝ) * (e : ℝ)) * r ≤ X := by
    have hrr : r * r = X ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
      dsimp only [r]
      rw [← Real.rpow_add hX_pos]
      congr 1
      ring
    have hX_split : X ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) * (r * r) = X := by
      rw [hrr, ← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
    calc ((d : ℝ) * (e : ℝ)) * r
        ≤ (r * X ^ (1 - (1 : ℝ) / (2 * (d : ℝ)))) * r := by
            refine mul_le_mul_of_nonneg_right ?_ hr_pos.le
            exact mul_le_mul hrd he_small (Nat.cast_nonneg e) hr_pos.le
      _ = X ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) * (r * r) := by ring
      _ = X := hX_split
  let N : ℕ := Nat.floor (Real.logb 2 r)
  have hlogr_ge2 : 2 ≤ Real.logb 2 r := by
    have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
    have hle : Real.logb 2 4 ≤ Real.logb 2 r :=
      Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 4) hr4
    rw [hlog4] at hle
    exact hle
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hlogr_ge2)
  have hN_ge1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le_logr : (N : ℝ) ≤ Real.logb 2 r := Nat.floor_le (by linarith)
  have hlogr_lt : Real.logb 2 r < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogr_eq : Real.logb 2 r = Real.logb 2 X / (4 * (d : ℝ)) := by
    dsimp only [r]
    rw [Real.logb_rpow_eq_mul_logb_of_pos hX_pos]
    ring
  have hN_ge_log : Real.logb 2 X / (8 * (d : ℝ)) ≤ (N : ℝ) := by
    have hN_real2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    have h1 : Real.logb 2 r ≤ 2 * (N : ℝ) := by linarith
    rw [hlogr_eq, div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]
    calc Real.logb 2 X ≤ 2 * (N : ℝ) * (4 * (d : ℝ)) := h1
      _ = (N : ℝ) * (8 * (d : ℝ)) := by ring
  have h2N_le_r : (2 : ℝ) ^ N ≤ r := by
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ ≤ (2 : ℝ) ^ (Real.logb 2 r) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hN_le_logr
      _ = r := Real.rpow_logb (by norm_num) (by norm_num) hr_pos
  let ε : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * X
  let σ : ℕ → ℝ := fun j => ((S_lat A (ε j)).ncard : ℝ)
  have hσ_pos : ∀ j : ℕ, 0 < σ j := by
    intro j
    have hfin : (S_lat A (ε j)).Finite := (lemma_2_1_lat hAne j).1
    have hne : (S_lat A (ε j)).Nonempty :=
      ⟨0, by simp [S_lat, phi_lat_zero, (by positivity : 0 ≤ ε j)]⟩
    exact Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr hne)
  have h_scale_j : ∀ j ∈ Finset.range N, (d : ℝ) * (e : ℝ) ≤ ε j := by
    intro j hj
    have hj_lt : j < N := Finset.mem_range.mp hj
    have hj1_le : j + 1 ≤ N := hj_lt
    have h2j1_le : (2 : ℝ) ^ (j + 1) ≤ r :=
      (pow_le_pow_right₀ (by norm_num) hj1_le).trans h2N_le_r
    have hmul : ((d : ℝ) * (e : ℝ)) * (2 : ℝ) ^ (j + 1) ≤ X :=
      (mul_le_mul_of_nonneg_left h2j1_le (by positivity)).trans hde_r_le
    dsimp only [ε]
    have hz : (2 : ℝ) ^ (-(↑j + 1 : ℤ)) = ((2 : ℝ) ^ (j + 1))⁻¹ := by
      have heq : (-(↑j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq, zpow_neg, zpow_natCast]
    rw [hz, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hmul
  have h_upper_4V :
      ∑ j ∈ Finset.range N,
        (ε j / σ j) *
          (∫ p : Td d,
            ‖∑' x : Zd d,
              ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) ≤
      4 * V_lat A B := by
    have h_each : ∀ j ∈ Finset.range N,
        (ε j / σ j) *
          (∫ p : Td d,
            ‖∑' x : Zd d,
              ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) ≤
        ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) := by
      intro j _
      obtain ⟨hs_fin, -, -, h_diff⟩ := tent_scale_bounds hAne j
      obtain ⟨hsum_s, h_eq_s⟩ := lemma_3_1_s_lat hBm
        (fun x => max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j)) hs_fin
      have h_int_eq :
          (ε j / σ j) *
            (∫ p : Td d,
              ‖∑' x : Zd d,
                ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                  UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) =
          ∑' h : Zd d,
            ‖hatInd_torus B h‖ ^ 2 *
              ((ε j / (2 * σ j)) *
                ∑' x : Zd d,
                  (max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) -
                    max (0 : ℝ) (1 - (phi_lat A (x - h) : ℝ) / ε j)) ^ 2) := by
        have h1 :
            (ε j / σ j) *
              (∫ p : Td d,
                ‖∑' x : Zd d,
                  ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                    UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) =
            (ε j / (2 * σ j)) *
              (2 * ∫ p : Td d,
                ‖∑' x : Zd d,
                  ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                    UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) := by ring
        rw [h1, ← h_eq_s, ← tsum_mul_left]
        refine tsum_congr fun h => ?_
        ring
      rw [h_int_eq]
      have hsum_min : Summable (fun h : Zd d =>
          ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)) := by
        refine Summable.of_nonneg_of_le
          (fun h => mul_nonneg (sq_nonneg _) (le_min (by positivity) (by positivity)))
          (fun h => ?_)
          (((V_lat_eq_tsum A hBm).1).mul_left (ε j))
        have hmin_le : min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) ≤ ε j * (phi_lat A h : ℝ) := by
          by_cases hphi0 : phi_lat A h = 0
          · simp [hphi0, min_eq_right (by positivity : (0 : ℝ) ≤ ε j)]
          · have hphi1 : (1 : ℝ) ≤ (phi_lat A h : ℝ) := by
              exact_mod_cast Nat.one_le_iff_ne_zero.mpr hphi0
            calc min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)
                ≤ ε j := min_le_left _ _
              _ = ε j * 1 := (mul_one _).symm
              _ ≤ ε j * (phi_lat A h : ℝ) :=
                  mul_le_mul_of_nonneg_left hphi1 (by positivity)
        calc ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)
            ≤ ‖hatInd_torus B h‖ ^ 2 * (ε j * (phi_lat A h : ℝ)) :=
                mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _)
          _ = ε j * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by ring
      have hsum_lhs : Summable (fun h : Zd d =>
          ‖hatInd_torus B h‖ ^ 2 *
            ((ε j / (2 * σ j)) *
              ∑' x : Zd d,
                (max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) -
                  max (0 : ℝ) (1 - (phi_lat A (x - h) : ℝ) / ε j)) ^ 2)) := by
        have h_congr : (fun h : Zd d =>
            ‖hatInd_torus B h‖ ^ 2 *
              ((ε j / (2 * σ j)) *
                ∑' x : Zd d,
                  (max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) -
                    max (0 : ℝ) (1 - (phi_lat A (x - h) : ℝ) / ε j)) ^ 2)) =
            (fun h : Zd d =>
              (ε j / (2 * σ j)) *
                (‖hatInd_torus B h‖ ^ 2 *
                  ∑' x : Zd d,
                    (max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) -
                      max (0 : ℝ) (1 - (phi_lat A (x - h) : ℝ) / ε j)) ^ 2)) := by
          ext h; ring
        rw [h_congr]
        exact hsum_s.mul_left _
      exact hsum_lhs.tsum_le_tsum
        (fun h => mul_le_mul_of_nonneg_left (h_diff h) (sq_nonneg _)) hsum_min
    have hsum_min_all : ∀ j ∈ Finset.range N,
        Summable (fun h : Zd d =>
          ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)) := by
      intro j _
      refine Summable.of_nonneg_of_le
        (fun h => mul_nonneg (sq_nonneg _) (le_min (by positivity) (by positivity)))
        (fun h => ?_)
        (((V_lat_eq_tsum A hBm).1).mul_left (ε j))
      have hmin_le : min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) ≤ ε j * (phi_lat A h : ℝ) := by
        by_cases hphi0 : phi_lat A h = 0
        · simp [hphi0, min_eq_right (by positivity : (0 : ℝ) ≤ ε j)]
        · have hphi1 : (1 : ℝ) ≤ (phi_lat A h : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hphi0
          calc min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)
              ≤ ε j := min_le_left _ _
            _ ≤ ε j * (phi_lat A h : ℝ) := le_mul_of_one_le_right (by positivity) hphi1
      calc ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)
          ≤ ‖hatInd_torus B h‖ ^ 2 * (ε j * (phi_lat A h : ℝ)) :=
              mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _)
        _ = ε j * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by ring
    calc ∑ j ∈ Finset.range N,
            (ε j / σ j) *
              (∫ p : Td d,
                ‖∑' x : Zd d,
                  ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                    UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p)
        ≤ ∑ j ∈ Finset.range N,
            ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) :=
            Finset.sum_le_sum h_each
      _ = ∑' h : Zd d,
            ∑ j ∈ Finset.range N,
              ‖hatInd_torus B h‖ ^ 2 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) :=
            (Summable.tsum_finsetSum hsum_min_all).symm
      _ ≤ ∑' h : Zd d, (4 * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ))) := by
            refine (summable_sum hsum_min_all).tsum_le_tsum (fun h => ?_)
              (((V_lat_eq_tsum A hBm).1).mul_left 4)
            rw [← Finset.mul_sum]
            have h_dyad := dyadic_min_sum_le hX_pos (Nat.cast_nonneg (phi_lat A h)) N
            calc ‖hatInd_torus B h‖ ^ 2 *
                    ∑ j ∈ Finset.range N, min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)
                ≤ ‖hatInd_torus B h‖ ^ 2 * (4 * (phi_lat A h : ℝ)) :=
                    mul_le_mul_of_nonneg_left h_dyad (sq_nonneg _)
              _ = 4 * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by ring
      _ = 4 * V_lat A B := by
            rw [tsum_mul_left, (V_lat_eq_tsum A hBm).2]
  have h_lower_each : ∀ j ∈ Finset.range N,
      c_step * X ^ (1 - q) * (σ j / σ (j + 1)) ^ (-p_exp) ≤
        (ε j / σ j) *
          (∫ p : Td d,
            ‖∑' x : Zd d,
              ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) := by
    intro j hj
    let s_j : Zd d → ℝ := fun x => max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j)
    obtain ⟨hs_fin, h_n1, h_n2, -⟩ := tent_scale_bounds hAne j
    have hσj : 0 < σ j := hσ_pos j
    have hσj1 : 0 < σ (j + 1) := hσ_pos (j + 1)
    have hn2_pos : 0 < ∑' x : Zd d, (s_j x) ^ 2 :=
      lt_of_lt_of_le (by positivity : 0 < (1 / 4 : ℝ) * σ (j + 1)) h_n2
    have h62 := eq_6_2_torus hd hBm hC_S hS_bound s_j hs_fin hn2_pos
    dsimp only at h62
    let norm1_j : ℝ := ∑' x : Zd d, |s_j x|
    let norm2sq_j : ℝ := ∑' x : Zd d, (s_j x) ^ 2
    let m_j : ℝ := norm1_j ^ 2 / norm2sq_j
    have hn1_pos : 0 < norm1_j := by
      by_contra hle
      push_neg at hle
      have h_all0 : ∀ x : Zd d, s_j x = 0 := by
        intro x
        have hsum_abs : Summable (fun y : Zd d => |s_j y|) :=
          summable_of_ne_finset_zero (s := hs_fin.toFinset) fun y hy => by
            have : s_j y = 0 := by
              by_contra hne
              exact hy (hs_fin.mem_toFinset.mpr hne)
            simp [this]
        have hx_le : |s_j x| ≤ norm1_j := hsum_abs.le_tsum x fun k _ => abs_nonneg _
        exact abs_eq_zero.mp (le_antisymm (hx_le.trans hle) (abs_nonneg _))
      have hsq0 : norm2sq_j = 0 := by
        dsimp only [norm2sq_j]
        simp [h_all0]
      linarith
    have hm_pos : 0 < m_j := div_pos (sq_pos_of_pos hn1_pos) hn2_pos
    have hm_le : m_j ≤ 4 * (σ j) ^ 2 / σ (j + 1) := by
      have hnum : norm1_j ^ 2 ≤ (σ j) ^ 2 :=
        pow_le_pow_left₀ hn1_pos.le h_n1 2
      calc norm1_j ^ 2 / norm2sq_j
          ≤ (σ j) ^ 2 / ((1 / 4 : ℝ) * σ (j + 1)) :=
              div_le_div₀ (sq_nonneg _) hnum (by positivity) h_n2
        _ = 4 * (σ j) ^ 2 / σ (j + 1) := by ring
    have hm_rpow : (4 * (σ j) ^ 2 / σ (j + 1)) ^ (-q) ≤ m_j ^ (-q) := by
      have hq_neg : -(1 : ℝ) / (d : ℝ) = -q := by dsimp only [q]; ring
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hm_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hm_pos q)
        (Real.rpow_le_rpow hm_pos.le hm_le hq_pos.le)
    have h64 : σ j ≤ C_A * (((2 : ℝ) ^ d) ^ j)⁻¹ * X :=
      eq_6_4_lat hd n hdet hAne he_bound j (h_scale_j j hj)
    have hσj_q_le : (σ j) ^ q ≤ C_A ^ q * ((2 : ℝ) ^ j)⁻¹ * X ^ q := by
      have h1 := Real.rpow_le_rpow hσj.le h64 hq_pos.le
      have h2 : ((C_A * (((2 : ℝ) ^ d) ^ j)⁻¹ * X) ^ q) =
          C_A ^ q * ((2 : ℝ) ^ j)⁻¹ * X ^ q := by
        rw [Real.mul_rpow (by positivity) hX_pos.le,
          Real.mul_rpow hC_A_pos.le (by positivity)]
        congr 2
        have h_pow : (((2 : ℝ) ^ d) ^ j)⁻¹ = (((2 : ℝ) ^ j)⁻¹) ^ d := by
          rw [inv_pow, ← pow_mul, mul_comm d j, pow_mul]
        rw [h_pow, ← Real.rpow_natCast (((2 : ℝ) ^ j)⁻¹) d,
          ← Real.rpow_mul (by positivity)]
        dsimp only [q]
        rw [mul_one_div_cancel hd_pos.ne', Real.rpow_one]
      rwa [h2] at h1
    have h_fac1 : ((1 / 2 : ℝ) * (C_A ^ q)⁻¹) * X ^ (1 - q) ≤ ε j / (σ j) ^ q := by
      have hε_eq : ε j = (1 / 2 : ℝ) * ((2 : ℝ) ^ j)⁻¹ * X := by
        dsimp only [ε]
        have hz : (2 : ℝ) ^ (-(↑j + 1 : ℤ)) = (1 / 2 : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
          have heq : (-(↑j + 1 : ℤ)) = -((j : ℕ) : ℤ) - 1 := by push_cast; ring
          rw [heq, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
          ring
        rw [hz]
      have hX_sub : X ^ (1 - q) = X / X ^ q := by
        rw [Real.rpow_sub hX_pos, Real.rpow_one]
      calc ((1 / 2 : ℝ) * (C_A ^ q)⁻¹) * X ^ (1 - q)
          = ((1 / 2 : ℝ) * ((2 : ℝ) ^ j)⁻¹ * X) /
              (C_A ^ q * ((2 : ℝ) ^ j)⁻¹ * X ^ q) := by
              rw [hX_sub]
              have hCAq_ne : C_A ^ q ≠ 0 := (Real.rpow_pos_of_pos hC_A_pos q).ne'
              have hXq_ne : X ^ q ≠ 0 := (Real.rpow_pos_of_pos hX_pos q).ne'
              have h2j_ne : ((2 : ℝ) ^ j)⁻¹ ≠ 0 := by positivity
              field_simp [hCAq_ne, hXq_ne, h2j_ne]
        _ ≤ ε j / (σ j) ^ q := by
              rw [← hε_eq]
              exact div_le_div_of_nonneg_left (by positivity)
                (Real.rpow_pos_of_pos hσj q) hσj_q_le
    have h_alg :
        (ε j / σ j) * (((1 / 4 : ℝ) * σ (j + 1)) * (4 * (σ j) ^ 2 / σ (j + 1)) ^ (-q)) =
        ((1 / 4 : ℝ) * (4 : ℝ) ^ (-q)) * (ε j / (σ j) ^ q) *
          (σ j / σ (j + 1)) ^ (-p_exp) := by
      have h_4pow : (4 * (σ j) ^ 2 / σ (j + 1)) ^ (-q) =
          (4 : ℝ) ^ (-q) * (σ (j + 1)) ^ q / ((σ j) ^ q) ^ 2 := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) hσj1.le,
          Real.mul_rpow (by norm_num) (sq_nonneg _), Real.rpow_neg (by norm_num)]
        have hsq : ((σ j) ^ 2) ^ q = ((σ j) ^ q) ^ 2 := by
          rw [← Real.rpow_natCast (σ j) 2, ← Real.rpow_mul hσj.le, mul_comm,
            Real.rpow_mul hσj.le, Real.rpow_natCast]
        rw [hsq, inv_div]
        have h4_ne : (4 : ℝ) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) q).ne'
        have hσj_ne : ((σ j) ^ q) ^ 2 ≠ 0 := (sq_pos_of_pos (Real.rpow_pos_of_pos hσj q)).ne'
        have hσj1_ne : (σ (j + 1)) ^ q ≠ 0 := (Real.rpow_pos_of_pos hσj1 q).ne'
        field_simp [h4_ne, hσj_ne, hσj1_ne]
      have h_rat : (σ j / σ (j + 1)) ^ (-p_exp) =
          (σ (j + 1) / σ j) * ((σ (j + 1)) ^ q / (σ j) ^ q) := by
        rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
        dsimp only [p_exp]
        rw [Real.rpow_add (div_pos hσj1 hσj), Real.rpow_one,
          Real.div_rpow hσj1.le hσj.le]
      rw [h_4pow, h_rat]
      have hσj_ne : σ j ≠ 0 := hσj.ne'
      have hσjq_ne : (σ j) ^ q ≠ 0 := (Real.rpow_pos_of_pos hσj q).ne'
      field_simp [hσj_ne, hσjq_ne]
    change c_6_2 * norm2sq_j * m_j ^ (-(1 : ℝ) / (d : ℝ)) ≤ _ at h62
    have hq_neg : -(1 : ℝ) / (d : ℝ) = -q := by dsimp only [q]; ring
    rw [hq_neg] at h62
    calc c_step * X ^ (1 - q) * (σ j / σ (j + 1)) ^ (-p_exp)
        = c_6_2 * (((1 / 4 : ℝ) * (4 : ℝ) ^ (-q)) *
            (((1 / 2 : ℝ) * (C_A ^ q)⁻¹) * X ^ (1 - q)) *
            (σ j / σ (j + 1)) ^ (-p_exp)) := by
            dsimp only [c_step]
            ring
      _ ≤ c_6_2 * (((1 / 4 : ℝ) * (4 : ℝ) ^ (-q)) *
            (ε j / (σ j) ^ q) * (σ j / σ (j + 1)) ^ (-p_exp)) := by
            refine mul_le_mul_of_nonneg_left ?_ hc_6_2_pos.le
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _)
            exact mul_le_mul_of_nonneg_left h_fac1
              (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
      _ = (ε j / σ j) * (c_6_2 * (((1 / 4 : ℝ) * σ (j + 1)) *
            (4 * (σ j) ^ 2 / σ (j + 1)) ^ (-q))) := by
            rw [← h_alg]
            ring
      _ ≤ (ε j / σ j) * (c_6_2 * norm2sq_j * m_j ^ (-q)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have h_prod : ((1 / 4 : ℝ) * σ (j + 1)) * (4 * (σ j) ^ 2 / σ (j + 1)) ^ (-q) ≤
                norm2sq_j * m_j ^ (-q) :=
              mul_le_mul h_n2 hm_rpow (Real.rpow_nonneg (by positivity) _) hn2_pos.le
            calc c_6_2 * (((1 / 4 : ℝ) * σ (j + 1)) * (4 * (σ j) ^ 2 / σ (j + 1)) ^ (-q))
                ≤ c_6_2 * (norm2sq_j * m_j ^ (-q)) :=
                    mul_le_mul_of_nonneg_left h_prod hc_6_2_pos.le
              _ = c_6_2 * norm2sq_j * m_j ^ (-q) := by ring
      _ ≤ (ε j / σ j) *
            (∫ p : Td d,
              ‖∑' x : Zd d, (s_j x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
                phi_torus B p) :=
            mul_le_mul_of_nonneg_left h62 (by positivity)
  have h_ratio_low : (2 : ℝ) ^ (-(32 * (d : ℝ))) ≤ (σ N / σ 0) ^ (p_exp / (N : ℝ)) := by
    have hσN_ge1 : (1 : ℝ) ≤ σ N := by
      dsimp only [σ]
      have hfin : (S_lat A (ε N)).Finite := (lemma_2_1_lat hAne N).1
      have hne : (S_lat A (ε N)).Nonempty :=
        ⟨0, by simp [S_lat, phi_lat_zero, (by positivity : 0 ≤ ε N)]⟩
      have hpos_nat : 1 ≤ (S_lat A (ε N)).ncard := (Set.ncard_pos hfin).mpr hne
      exact_mod_cast hpos_nat
    have hσN_le_0 : σ N ≤ σ 0 := by
      dsimp only [σ]
      have hε_le : ε N ≤ ε 0 := by
        dsimp only [ε]
        refine mul_le_mul_of_nonneg_right ?_ hX_pos.le
        exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h_sub : S_lat A (ε N) ⊆ S_lat A (ε 0) := fun x hx => le_trans hx hε_le
      exact_mod_cast Set.ncard_le_ncard h_sub (lemma_2_1_lat hAne 0).1
    have hσ0_le : σ 0 ≤ X ^ 2 := by
      have h0 := (lemma_2_1_lat hAne 0).2
      change σ 0 ≤ 1 + (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * X at h0
      have hz : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) = 2 := by norm_num
      rw [hz] at h0
      nlinarith [hX16]
    have h_rat_le1 : σ N / σ 0 ≤ 1 := (div_le_one (hσ_pos 0)).mpr hσN_le_0
    have h_rat_pos : 0 < σ N / σ 0 := div_pos (hσ_pos N) (hσ_pos 0)
    have h_rat_ge : X ^ (-2 : ℝ) ≤ σ N / σ 0 := by
      have hX_inv : X ^ (-2 : ℝ) = 1 / (X ^ 2) := by
        have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_neg hX_pos.le, Real.rpow_natCast, one_div]
      rw [hX_inv]
      exact div_le_div₀ (hσ_pos N).le hσN_ge1 (hσ_pos 0) hσ0_le
    have hlogX_pos : 0 < Real.logb 2 X := by
      have h1 : Real.logb 2 1 < Real.logb 2 X :=
        Real.strictMonoOn_logb (by norm_num) (Set.mem_Ioi.mpr zero_lt_one)
          (Set.mem_Ioi.mpr hX_pos) (by linarith)
      simpa using h1
    have h_exp_bound : -(32 * (d : ℝ)) ≤ -(4 * Real.logb 2 X / (N : ℝ)) := by
      rw [neg_le_neg_iff, div_le_iff₀ hN_pos]
      have h1 : Real.logb 2 X ≤ (N : ℝ) * (8 * (d : ℝ)) :=
        (div_le_iff₀ (by positivity)).mp hN_ge_log
      calc 4 * Real.logb 2 X ≤ 4 * ((N : ℝ) * (8 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = 32 * (d : ℝ) * (N : ℝ) := by ring
    calc (2 : ℝ) ^ (-(32 * (d : ℝ)))
        ≤ (2 : ℝ) ^ (-(4 * Real.logb 2 X / (N : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h_exp_bound
      _ = (X ^ (-2 : ℝ)) ^ (2 / (N : ℝ)) := by
            have hX_pow : X = (2 : ℝ) ^ (Real.logb 2 X) :=
              (Real.rpow_logb (by norm_num) (by norm_num) hX_pos).symm
            conv_rhs => rw [hX_pow]
            rw [← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num)]
            congr 1
            ring
      _ ≤ (σ N / σ 0) ^ (2 / (N : ℝ)) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hX_pos.le _) h_rat_ge (by positivity)
      _ ≤ (σ N / σ 0) ^ (p_exp / (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge h_rat_pos h_rat_le1
              (div_le_div_of_nonneg_right hp_le2 hN_pos.le)
  have h_amgm := am_gm_ratio_sum hσ_pos hN_ge1 hp_pos
  have h_log_le : Real.log (2 + X) ≤ Real.logb 2 X := log_two_add_le_logb_two hX16
  have h_N_log : Real.log (2 + X) / (8 * (d : ℝ)) ≤ (N : ℝ) :=
    (div_le_div_of_nonneg_right h_log_le (by positivity)).trans hN_ge_log
  have h_total :
      c_step * X ^ (1 - q) * ((N : ℝ) * (2 : ℝ) ^ (-(32 * (d : ℝ)))) ≤ 4 * V_lat A B := by
    calc c_step * X ^ (1 - q) * ((N : ℝ) * (2 : ℝ) ^ (-(32 * (d : ℝ))))
        ≤ c_step * X ^ (1 - q) * ((N : ℝ) * (σ N / σ 0) ^ (p_exp / (N : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left h_ratio_low hN_pos.le
      _ ≤ c_step * X ^ (1 - q) * ∑ j ∈ Finset.range N, (σ j / σ (j + 1)) ^ (-p_exp) :=
            mul_le_mul_of_nonneg_left h_amgm (by positivity)
      _ = ∑ j ∈ Finset.range N, c_step * X ^ (1 - q) * (σ j / σ (j + 1)) ^ (-p_exp) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range N,
            (ε j / σ j) *
              (∫ p : Td d,
                ‖∑' x : Zd d,
                  ((max (0 : ℝ) (1 - (phi_lat A x : ℝ) / ε j) : ℝ) : ℂ) *
                    UnitAddTorus.mFourier (-x) p‖ ^ 2 * phi_torus B p) :=
            Finset.sum_le_sum h_lower_each
      _ ≤ 4 * V_lat A B := h_upper_4V
  have h_final :
      4 * (c_large * X ^ (1 - q) * Real.log (2 + X)) ≤
        c_step * X ^ (1 - q) * ((N : ℝ) * (2 : ℝ) ^ (-(32 * (d : ℝ)))) := by
    calc 4 * (c_large * X ^ (1 - q) * Real.log (2 + X))
        = c_step * X ^ (1 - q) *
            ((Real.log (2 + X) / (8 * (d : ℝ))) * (2 : ℝ) ^ (-(32 * (d : ℝ)))) := by
            dsimp only [c_large]
            ring
      _ ≤ c_step * X ^ (1 - q) * ((N : ℝ) * (2 : ℝ) ^ (-(32 * (d : ℝ)))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right h_N_log (Real.rpow_nonneg (by norm_num) _)
  have h4V := h_final.trans h_total
  linarith

theorem theorem_1_5_b_proof (d : ℕ) (hd : 1 ≤ d) (B : Set (Td d))
    (hBm : MeasurableSet B) (hB0 : 0 < volume.real B) (hB1 : volume.real B < 1)
    (hG : (stabilizer_torus B).Finite) :
    ∃ c_B : ℝ, 0 < c_B ∧
      ∀ (A : Finset (Zd d)), A.Nonempty →
        c_B * (A.card : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + (A.card : ℝ)) ≤
          V_lat A B := by
  have _ : 0 < (1 - volume.real B) * volume.real B := mul_pos (sub_pos.mpr hB1) hB0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨n, hn_modes, hdet⟩ := exists_fullRank_fourier_modes hd hBm hG
  obtain ⟨C_S, hC_S, hS_bound⟩ := exists_S_torus_volume_bound hd hBm hG
  obtain ⟨c_large, hc_large_pos, h_large⟩ :=
    multiscale_large_bound hd hBm hC_S hS_bound n hdet
  let c₀ : ℝ := (Finset.univ : Finset (Fin d)).inf' ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    (fun i => ‖hatInd_torus B (n i)‖ ^ 2)
  have hc₀_pos : 0 < c₀ :=
    Iff.mpr (Finset.lt_inf'_iff _) fun i _ => sq_pos_of_pos (norm_pos_iff.mpr (hn_modes i).2)
  have hc₀_le : ∀ i : Fin d, c₀ ≤ ‖hatInd_torus B (n i)‖ ^ 2 := fun i =>
    Finset.inf'_le (fun k => ‖hatInd_torus B (n k)‖ ^ 2) (Finset.mem_univ i)
  let A₀ : ℝ := max (16 : ℝ) ((max (4 : ℝ) (d : ℝ)) ^ (4 * d))
  have hA₀_ge16 : 16 ≤ A₀ := le_max_left _ _
  have hlogA₀_pos : 0 < Real.log (2 + A₀) := Real.log_pos (by linarith)
  have hA₀_rpow_pos : 0 < A₀ ^ (1 - (1 : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  let c_small : ℝ := c₀ / (A₀ ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + A₀))
  have hc_small_pos : 0 < c_small := div_pos hc₀_pos (mul_pos hA₀_rpow_pos hlogA₀_pos)
  let c_med : ℝ := c₀ / (4 * (d : ℝ))
  have hc_med_pos : 0 < c_med := div_pos hc₀_pos (by positivity)
  let c_B : ℝ := min c_small (min c_med c_large)
  have hc_B_pos : 0 < c_B := lt_min hc_small_pos (lt_min hc_med_pos hc_large_pos)
  refine ⟨c_B, hc_B_pos, fun A hAne => ?_⟩
  let X : ℝ := (A.card : ℝ)
  have hX_ge1 : 1 ≤ X := by
    dsimp only [X]
    have h1 : 1 ≤ A.card := Finset.card_pos.mpr hAne
    exact_mod_cast h1
  have hX_pos : 0 < X := by linarith
  have h_exp_nonneg : 0 ≤ 1 - (1 : ℝ) / (d : ℝ) := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hq1 : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 hd_pos.le
    linarith
  have h_single : ∀ i : Fin d, c₀ * (phi_lat A (n i) : ℝ) ≤ V_lat A B := by
    intro i
    obtain ⟨hsum, hVeq⟩ := V_lat_eq_tsum A hBm
    calc c₀ * (phi_lat A (n i) : ℝ)
        ≤ ‖hatInd_torus B (n i)‖ ^ 2 * (phi_lat A (n i) : ℝ) :=
            mul_le_mul_of_nonneg_right (hc₀_le i) (Nat.cast_nonneg _)
      _ ≤ V_lat A B := by
            rw [hVeq]
            exact hsum.le_tsum (n i) fun k _ => by positivity
  have hlogX_nonneg : 0 ≤ Real.log (2 + X) := Real.log_nonneg (by linarith)
  by_cases hX_lt : X < A₀
  · have hi₀ : Fin d := ⟨0, hd⟩
    have hphi_ge1 : (1 : ℝ) ≤ (phi_lat A (n hi₀) : ℝ) := by
      exact_mod_cast phi_lat_pos_of_ne_zero hAne (hn_modes hi₀).1
    have hV_ge_c₀ : c₀ ≤ V_lat A B :=
      (le_mul_of_one_le_right hc₀_pos.le hphi_ge1).trans (h_single hi₀)
    have h_rpow_le : X ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ A₀ ^ (1 - (1 : ℝ) / (d : ℝ)) :=
      Real.rpow_le_rpow hX_pos.le hX_lt.le h_exp_nonneg
    have h_log_le : Real.log (2 + X) ≤ Real.log (2 + A₀) :=
      Real.log_le_log (by linarith) (by linarith)
    calc c_B * X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X)
        ≤ c_small * X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X) := by
            have hcb : c_B ≤ c_small := min_le_left _ _
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcb (Real.rpow_nonneg hX_pos.le _)) hlogX_nonneg
      _ ≤ c_small * (A₀ ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + A₀)) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hc_small_pos.le
            exact mul_le_mul h_rpow_le h_log_le hlogX_nonneg hA₀_rpow_pos.le
      _ = c₀ := div_mul_cancel₀ c₀ (mul_pos hA₀_rpow_pos hlogA₀_pos).ne'
      _ ≤ V_lat A B := hV_ge_c₀
  · push_neg at hX_lt
    by_cases hn_all : ∀ i : Fin d,
        (phi_lat A (n i) : ℝ) ≤ X ^ (1 - (1 : ℝ) / (2 * (d : ℝ)))
    · have hcb : c_B ≤ c_large := (min_le_right _ _).trans (min_le_right _ _)
      calc c_B * X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X)
          ≤ c_large * X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcb (Real.rpow_nonneg hX_pos.le _)) hlogX_nonneg
        _ ≤ V_lat A B := h_large A hAne hX_lt hn_all
    · push_neg at hn_all
      rcases hn_all with ⟨i₀, hi₀_gt⟩
      have hX16 : 16 ≤ X := hA₀_ge16.trans hX_lt
      have h_log_rpow : Real.log (2 + X) ≤ 4 * (d : ℝ) * X ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
        have h1 : Real.log (2 + X) ≤ Real.logb 2 X := log_two_add_le_logb_two hX16
        have h2 : Real.logb 2 X ≤ 4 * (d : ℝ) * X ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
          have hr := rpow_ge_logb_div hd hX16
          rwa [div_le_iff₀ (by positivity), mul_comm] at hr
        exact h1.trans h2
      have h_exp_add :
          X ^ (1 - (1 : ℝ) / (d : ℝ)) * X ^ ((1 : ℝ) / (2 * (d : ℝ))) =
            X ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) := by
        rw [← Real.rpow_add hX_pos]
        congr 1
        field_simp [hd_pos.ne']
        ring
      have hcb : c_B ≤ c_med := (min_le_right _ _).trans (min_le_left _ _)
      calc c_B * X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X)
          ≤ c_med * X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcb (Real.rpow_nonneg hX_pos.le _)) hlogX_nonneg
        _ ≤ c_med * X ^ (1 - (1 : ℝ) / (d : ℝ)) *
              (4 * (d : ℝ) * X ^ ((1 : ℝ) / (2 * (d : ℝ)))) :=
              mul_le_mul_of_nonneg_left h_log_rpow (by positivity)
        _ = c₀ * (X ^ (1 - (1 : ℝ) / (d : ℝ)) * X ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by
              dsimp only [c_med]
              field_simp [hd_pos.ne']
        _ = c₀ * X ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) := by rw [h_exp_add]
        _ ≤ c₀ * (phi_lat A (n i₀) : ℝ) :=
              mul_le_mul_of_nonneg_left hi₀_gt.le hc₀_pos.le
        _ ≤ V_lat A B := h_single i₀

end FreeFermionEntanglement.Proofs.LatticeFixedSea
