/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.External.TorusSumset
public import FreeFermionEntanglement.Proofs.LogScale

import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Action
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Lattice Core: Sections 2, 3, and 4 on `ℤ^d` and `𝕋^d` (`Theorem 1.5(a)`)

Proves unconditionally from Lean's three standard axioms:
- Compact Macbeath sumset inequality on `Td d = UnitAddTorus (Fin d)`
- Lemma 2.1 on `𝕋^d` (`|S_B(2^{-(j+1)} |B|)| ≤ 2^{1-j} |B|`) and `ℤ^d` (`≤ 1 + 2^{1-j} |A|`)
- Lemma 3.1 on `ℤ^d`: exact finite-matrix trace identity (3.1), particle-hole symmetry, and (3.2)
- Proposition 3.2 on `ℤ^d` (`D = 1`)
- Theorem 1.5(a) (`ad:thm:lattice` part (a)) with dimension-independent constant `c > 0`
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.LatticeCore

open MeasureTheory Set Filter
open FreeFermionEntanglement.Proofs.LogScale
open scoped ENNReal Pointwise Topology ComplexConjugate

/-! ### Private Measure and Fourier Helpers on `Td d` -/

private lemma unitAddCircle_volume_eq :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private lemma td_volume_eq_haarPi (d : ℕ) :
    (volume : Measure (Td d)) = Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle) := by
  change (Measure.pi fun _ : Fin d => (volume : Measure UnitAddCircle)) = _
  simp [unitAddCircle_volume_eq]

private theorem instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := by
  rw [unitAddCircle_volume_eq]
  infer_instance

attribute [local instance] instIsProbabilityMeasureUnitAddCircle

private lemma measurableSet_vadd_td {d : ℕ} (p : Td d) {s : Set (Td d)} (hs : MeasurableSet s) :
    MeasurableSet (p +ᵥ s) := by
  have heq : p +ᵥ s = (fun x : Td d => -p + x) ⁻¹' s := by
    ext x
    simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨-p + x, hx, by abel⟩
  rw [heq]
  exact hs.preimage (continuous_const_add (-p)).measurable

private lemma continuous_integrable_td {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Td d → E} (hf : Continuous f) : Integrable f (volume : Measure (Td d)) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma continuous_memLp_two_td {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Td d → E} (hf : Continuous f) : MemLp f 2 (volume : Measure (Td d)) :=
  hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private lemma norm_mFourier_apply {d : ℕ} (n : Zd d) (x : Td d) :
    ‖UnitAddTorus.mFourier n x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

private lemma mFourier_eval_add {d : ℕ} (n : Zd d) (x y : Td d) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma hasSum_sq_mFourier_volume {d : ℕ} {f : Td d → ℂ}
    (hf : MemLp f 2 (volume : Measure (Td d))) :
    HasSum (fun h : Zd d => ‖∫ p : Td d, UnitAddTorus.mFourier (-h) p * f p‖ ^ 2)
      (∫ p : Td d, ‖f p‖ ^ 2) := by
  let μH : Measure (Td d) := Measure.pi (fun _ : Fin d => AddCircle.haarAddCircle)
  have hμ : (volume : Measure (Td d)) = μH := td_volume_eq_haarPi d
  have hfH : MemLp f 2 μH := hμ ▸ hf
  have hparseval :
      HasSum (fun n : Zd d => ‖UnitAddTorus.mFourierCoeff (hfH.toLp f) n‖ ^ 2)
        (∫ t : Td d, ‖(hfH.toLp f) t‖ ^ 2 ∂μH) :=
    UnitAddTorus.hasSum_sq_mFourierCoeff (hfH.toLp f)
  have hcoeff : ∀ n : Zd d,
      UnitAddTorus.mFourierCoeff (hfH.toLp f) n =
        ∫ p : Td d, UnitAddTorus.mFourier (-n) p * f p := by
    intro n
    rw [UnitAddTorus.mFourierCoeff]
    have hae : (fun t : Td d => UnitAddTorus.mFourier (-n) t • (hfH.toLp f) t) =ᵐ[μH]
        (fun t : Td d => UnitAddTorus.mFourier (-n) t * f t) := by
      filter_upwards [hfH.coeFn_toLp] with t ht
      simp [ht, smul_eq_mul]
    exact (integral_congr_ae hae).trans (by rw [← hμ])
  have hint : (∫ t : Td d, ‖(hfH.toLp f) t‖ ^ 2 ∂μH) = ∫ p : Td d, ‖f p‖ ^ 2 := by
    have hae : (fun t : Td d => ‖(hfH.toLp f) t‖ ^ 2) =ᵐ[μH] (fun t : Td d => ‖f t‖ ^ 2) := by
      filter_upwards [hfH.coeFn_toLp] with t ht
      simp [ht]
    exact (integral_congr_ae hae).trans (by rw [← hμ])
  rw [hint] at hparseval
  simpa only [hcoeff] using hparseval

private lemma integral_mFourier_mul_indicator {d : ℕ} (n : Zd d) {S : Set (Td d)}
    (hSm : MeasurableSet S) :
    (∫ p : Td d, UnitAddTorus.mFourier n p * S.indicator (fun _ => (1 : ℂ)) p) =
      ∫ p in S, UnitAddTorus.mFourier n p := by
  have hfun : (fun p : Td d => UnitAddTorus.mFourier n p * S.indicator (fun _ => (1 : ℂ)) p) =
      S.indicator (fun p : Td d => UnitAddTorus.mFourier n p) := by
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [hfun, MeasureTheory.integral_indicator hSm]

private lemma integrable_mFourier_mul_indicator {d : ℕ} (n : Zd d) {S : Set (Td d)}
    (hSm : MeasurableSet S) :
    Integrable (fun p : Td d => UnitAddTorus.mFourier n p * S.indicator (fun _ => (1 : ℂ)) p)
      (volume : Measure (Td d)) := by
  have hfun : (fun p : Td d => UnitAddTorus.mFourier n p * S.indicator (fun _ => (1 : ℂ)) p) =
      S.indicator (fun p : Td d => UnitAddTorus.mFourier n p) := by
    ext p
    by_cases hp : p ∈ S <;> simp [hp]
  rw [hfun]
  exact (continuous_integrable_td (UnitAddTorus.mFourier n).continuous).indicator hSm

private lemma hasSum_sq_hatInd_torus {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B) :
    HasSum (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2) (volume.real B) := by
  have hf : MemLp (B.indicator (fun _ : Td d => (1 : ℂ))) 2 (volume : Measure (Td d)) :=
    MemLp.indicator hBm.nullMeasurableSet (memLp_const (1 : ℂ))
  have hp := hasSum_sq_mFourier_volume hf
  have hcoeff : ∀ h : Zd d,
      (∫ p : Td d, UnitAddTorus.mFourier (-h) p * B.indicator (fun _ => (1 : ℂ)) p) =
        hatInd_torus B h := fun h => integral_mFourier_mul_indicator (-h) hBm
  have hint : (∫ p : Td d, ‖B.indicator (fun _ : Td d => (1 : ℂ)) p‖ ^ 2) = volume.real B := by
    have hfun : (fun p : Td d => ‖B.indicator (fun _ : Td d => (1 : ℂ)) p‖ ^ 2) =
        B.indicator (fun _ : Td d => (1 : ℝ)) := by
      ext p
      by_cases hpB : p ∈ B <;> simp [hpB]
    rw [hfun, integral_indicator_const (1 : ℝ) hBm, smul_eq_mul, mul_one]
  simpa only [hcoeff, hint] using hp

private lemma hatInd_torus_zero {d : ℕ} (B : Set (Td d)) :
    hatInd_torus B 0 = (volume.real B : ℂ) := by
  simp [hatInd_torus, UnitAddTorus.mFourier_zero, setIntegral_const]

private lemma hatInd_torus_neg {d : ℕ} (B : Set (Td d)) (h : Zd d) :
    hatInd_torus B (-h) = conj (hatInd_torus B h) := by
  unfold hatInd_torus
  rw [← integral_conj]
  refine congr_arg (fun g : Td d → ℂ => ∫ p in B, g p) ?_
  ext p
  rw [← UnitAddTorus.mFourier_neg, neg_neg]

private lemma norm_hatInd_torus_le {d : ℕ} (B : Set (Td d)) (h : Zd d) :
    ‖hatInd_torus B h‖ ≤ volume.real B := by
  unfold hatInd_torus
  simpa [Measure.real] using
    norm_setIntegral_le_of_norm_le_const (measure_lt_top volume B)
      (fun p _ => (norm_mFourier_apply (-h) p).le)

private lemma integral_mFourier_eq {d : ℕ} (n : Zd d) :
    (∫ p : Td d, UnitAddTorus.mFourier n p) = if n = 0 then (1 : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp [UnitAddTorus.mFourier_zero]
  · rw [if_neg hn]
    have hsum := hasSum_sq_hatInd_torus (d := d) MeasurableSet.univ
    have huniv : ∀ h : Zd d, hatInd_torus (Set.univ : Set (Td d)) h =
        ∫ p : Td d, UnitAddTorus.mFourier (-h) p := by
      intro h
      simp [hatInd_torus]
    have h0 : hatInd_torus (Set.univ : Set (Td d)) 0 = 1 := by
      simp [hatInd_torus_zero]
    have hne : (0 : Zd d) ≠ -n := by
      intro heq
      exact hn (neg_eq_zero.mp heq.symm)
    have hpair := hsum.summable.sum_le_tsum ({0, -n} : Finset (Zd d)) (fun _ _ => sq_nonneg _)
    rw [Finset.sum_pair hne, hsum.tsum_eq, h0, norm_one] at hpair
    have hvol : volume.real (Set.univ : Set (Td d)) = 1 := by simp
    rw [hvol] at hpair
    have hsq_nonneg : 0 ≤ ‖hatInd_torus (Set.univ : Set (Td d)) (-n)‖ ^ 2 := sq_nonneg _
    have hsq_zero : ‖hatInd_torus (Set.univ : Set (Td d)) (-n)‖ ^ 2 = 0 := by linarith
    have hnorm_zero : ‖hatInd_torus (Set.univ : Set (Td d)) (-n)‖ = 0 :=
      sq_eq_zero_iff.mp hsq_zero
    have hval_zero : hatInd_torus (Set.univ : Set (Td d)) (-n) = 0 :=
      norm_eq_zero.mp hnorm_zero
    rw [huniv (-n), neg_neg] at hval_zero
    exact hval_zero

/-! ### 1. Properties of `phi_lat` and `phi_torus` -/

theorem phi_lat_zero {d : ℕ} (A : Finset (Zd d)) : phi_lat A 0 = 0 := by
  simp [phi_lat]

theorem phi_lat_neg {d : ℕ} (A : Finset (Zd d)) (h : Zd d) :
    phi_lat A (-h) = phi_lat A h := by
  unfold phi_lat
  let B : Finset (Zd d) := A.image (fun x => x + h)
  have hB_card : B.card = A.card := Finset.card_image_of_injective A (add_left_injective h)
  have himg : (A \ A.image (fun x => x + -h)).image (fun x => x + h) = B \ A := by
    ext z
    simp only [B, Finset.mem_image, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, ⟨hxA, hxnot⟩, rfl⟩
      refine ⟨⟨x, hxA, rfl⟩, fun hzA => hxnot ⟨x + h, hzA, by abel⟩⟩
    · rintro ⟨⟨x, hxA, rfl⟩, hznot⟩
      refine ⟨x, ⟨hxA, ?_⟩, rfl⟩
      rintro ⟨y, hyA, hy⟩
      have hyx : y = x + h := by
        calc y = (y + -h) + h := by abel
          _ = x + h := by rw [hy]
      exact hznot (hyx ▸ hyA)
  have h1 : (A \ A.image (fun x => x + -h)).card = (B \ A).card := by
    rw [← himg]
    exact (Finset.card_image_of_injective _ (add_left_injective h)).symm
  have h2 := Finset.card_sdiff_add_card_inter A B
  have h3 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B A, hB_card] at h3
  rw [h1]
  exact Nat.add_right_cancel (h3.trans h2.symm)

theorem phi_lat_subadd {d : ℕ} (A : Finset (Zd d)) (h h' : Zd d) :
    phi_lat A (h + h') ≤ phi_lat A h + phi_lat A h' := by
  unfold phi_lat
  have hsub :
      A \ A.image (fun x => x + (h + h')) ⊆
        (A \ A.image (fun x => x + h')) ∪
          (A \ A.image (fun x => x + h)).image (fun x => x + h') := by
    intro z hz
    simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_union] at hz ⊢
    by_cases hzh' : ∃ x ∈ A, x + h' = z
    · right
      rcases hzh' with ⟨y, hyA, rfl⟩
      refine ⟨y, ⟨hyA, ?_⟩, rfl⟩
      rintro ⟨x, hxA, rfl⟩
      exact hz.2 ⟨x, hxA, by abel⟩
    · left
      exact ⟨hz.1, hzh'⟩
  calc (A \ A.image (fun x => x + (h + h'))).card
      ≤ ((A \ A.image (fun x => x + h')) ∪
          (A \ A.image (fun x => x + h)).image (fun x => x + h')).card :=
        Finset.card_le_card hsub
    _ ≤ (A \ A.image (fun x => x + h')).card +
          ((A \ A.image (fun x => x + h)).image (fun x => x + h')).card :=
        Finset.card_union_le _ _
    _ ≤ (A \ A.image (fun x => x + h')).card + (A \ A.image (fun x => x + h)).card :=
        Nat.add_le_add_left Finset.card_image_le _
    _ = (A \ A.image (fun x => x + h)).card + (A \ A.image (fun x => x + h')).card :=
        Nat.add_comm _ _

theorem phi_lat_le_card {d : ℕ} (A : Finset (Zd d)) (h : Zd d) :
    phi_lat A h ≤ A.card :=
  Finset.card_le_card Finset.sdiff_subset

theorem phi_lat_eq_card_of_large {d : ℕ} (A : Finset (Zd d)) :
    {h : Zd d | phi_lat A h < A.card}.Finite := by
  refine ((A ×ˢ A).image (fun p : Zd d × Zd d => p.1 - p.2)).finite_toSet.subset ?_
  intro h hh
  simp only [Set.mem_setOf_eq, phi_lat] at hh
  have hsum := Finset.card_sdiff_add_card_inter A (A.image (fun x => x + h))
  have hpos : 0 < (A ∩ A.image (fun x => x + h)).card := by omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_inter, Finset.mem_image] at hy
  rcases hy with ⟨hyA, x, hxA, rfl⟩
  simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod]
  exact ⟨(x + h, x), ⟨hyA, hxA⟩, by dsimp only; abel⟩

theorem phi_torus_nonneg {d : ℕ} (B : Set (Td d)) (p : Td d) :
    0 ≤ phi_torus B p :=
  measureReal_nonneg

theorem phi_torus_zero {d : ℕ} (B : Set (Td d)) :
    phi_torus B 0 = 0 := by
  simp [phi_torus]

theorem phi_torus_neg {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B) (p : Td d) :
    phi_torus B (-p) = phi_torus B p := by
  unfold phi_torus
  have h1 : volume.real (B \ (-p +ᵥ B)) = volume.real ((p +ᵥ B) \ B) := by
    simp [Measure.real, measure_sdiff_neg_vadd]
  have h2 := measureReal_sdiff_add_inter (μ := volume) (s := p +ᵥ B) hBm
  have h3 := measureReal_sdiff_add_inter (μ := volume) (s := B) (measurableSet_vadd_td p hBm)
  have h4 : volume.real (p +ᵥ B) = volume.real B := by
    simp [Measure.real, measure_vadd]
  rw [Set.inter_comm (p +ᵥ B) B, h4] at h2
  linarith

theorem phi_torus_subadd {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B) (p q : Td d) :
    phi_torus B (p + q) ≤ phi_torus B p + phi_torus B q := by
  let _ := hBm
  unfold phi_torus
  have hsub : B \ ((p + q) +ᵥ B) ⊆ (B \ (p +ᵥ B)) ∪ (p +ᵥ (B \ (q +ᵥ B))) := by
    intro x hx
    simp only [Set.mem_diff, Set.mem_union, Set.mem_vadd_set, vadd_eq_add] at hx ⊢
    by_cases hxp : ∃ y ∈ B, p + y = x
    · right
      rcases hxp with ⟨y, hyB, rfl⟩
      refine ⟨y, ⟨hyB, ?_⟩, rfl⟩
      rintro ⟨z, hzB, rfl⟩
      exact hx.2 ⟨z, hzB, by abel⟩
    · left
      exact ⟨hx.1, hxp⟩
  calc volume.real (B \ ((p + q) +ᵥ B))
      ≤ volume.real ((B \ (p +ᵥ B)) ∪ (p +ᵥ (B \ (q +ᵥ B)))) := measureReal_mono hsub
    _ ≤ volume.real (B \ (p +ᵥ B)) + volume.real (p +ᵥ (B \ (q +ᵥ B))) :=
        measureReal_union_le _ _
    _ = volume.real (B \ (p +ᵥ B)) + volume.real (B \ (q +ᵥ B)) := by
        simp [Measure.real, measure_vadd]

private lemma hasSum_two_mul_phi_torus {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B)
    (p : Td d) :
    HasSum (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2)
      (2 * phi_torus B p) := by
  have hBm_p : MeasurableSet (p +ᵥ B) := measurableSet_vadd_td p hBm
  let fB : Td d → ℂ := B.indicator (fun _ => (1 : ℂ))
  let fBp : Td d → ℂ := (p +ᵥ B).indicator (fun _ => (1 : ℂ))
  let g : Td d → ℂ := fun x => fB x - fBp x
  have hg_lp : MemLp g 2 (volume : Measure (Td d)) :=
    (MemLp.indicator hBm.nullMeasurableSet (memLp_const (1 : ℂ))).sub
      (MemLp.indicator hBm_p.nullMeasurableSet (memLp_const (1 : ℂ)))
  have hp := hasSum_sq_mFourier_volume hg_lp
  have hcoeff : ∀ h : Zd d,
      ‖∫ x : Td d, UnitAddTorus.mFourier (-h) x * g x‖ ^ 2 =
        ‖hatInd_torus B h‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2 := by
    intro h
    have hint1 : Integrable (fun x : Td d => UnitAddTorus.mFourier (-h) x * fB x) volume :=
      integrable_mFourier_mul_indicator (-h) hBm
    have hint2 : Integrable (fun x : Td d => UnitAddTorus.mFourier (-h) x * fBp x) volume :=
      integrable_mFourier_mul_indicator (-h) hBm_p
    have hsub_eq : (fun x : Td d => UnitAddTorus.mFourier (-h) x * g x) =
        fun x : Td d =>
          UnitAddTorus.mFourier (-h) x * fB x - UnitAddTorus.mFourier (-h) x * fBp x := by
      ext x
      simp [g, mul_sub]
    have hshift :
        (∫ x : Td d, UnitAddTorus.mFourier (-h) x * fBp x) =
          UnitAddTorus.mFourier (-h) p * hatInd_torus B h := by
      let F : Td d → ℂ := fun y => UnitAddTorus.mFourier (-h) (p + y) * fB y
      have hFeq : (fun x : Td d => UnitAddTorus.mFourier (-h) x * fBp x) =
          fun x : Td d => F (-p + x) := by
        ext x
        have hmem : x ∈ p +ᵥ B ↔ -p + x ∈ B := by
          simp only [Set.mem_vadd_set, vadd_eq_add]
          constructor
          · rintro ⟨y, hy, rfl⟩
            simpa using hy
          · intro hx
            exact ⟨-p + x, hx, by abel⟩
        have hind : fBp x = fB (-p + x) := by
          by_cases hx : x ∈ p +ᵥ B
          · simp [fBp, fB, hx, hmem.mp hx]
          · have hx' : -p + x ∉ B := fun h' => hx (hmem.mpr h')
            simp [fBp, fB, hx, hx']
        have hadd : p + (-p + x) = x := by abel
        simp only [F, hind, hadd]
      rw [hFeq, integral_add_left_eq_self F (-p)]
      have hFmul : F = fun y : Td d =>
          UnitAddTorus.mFourier (-h) p * (UnitAddTorus.mFourier (-h) y * fB y) := by
        ext y
        simp only [F, mFourier_eval_add, mul_assoc]
      rw [hFmul, integral_const_mul, integral_mFourier_mul_indicator (-h) hBm]
      rfl
    rw [hsub_eq, integral_sub hint1 hint2, integral_mFourier_mul_indicator (-h) hBm, hshift]
    change ‖hatInd_torus B h - UnitAddTorus.mFourier (-h) p * hatInd_torus B h‖ ^ 2 = _
    have hfac : hatInd_torus B h - UnitAddTorus.mFourier (-h) p * hatInd_torus B h =
        hatInd_torus B h * (1 - UnitAddTorus.mFourier (-h) p) := by ring
    rw [hfac, norm_mul, mul_pow]
  have hint_rhs : (∫ x : Td d, ‖g x‖ ^ 2) = 2 * phi_torus B p := by
    have hpoint : (fun x : Td d => ‖g x‖ ^ 2) =
        fun x : Td d =>
          (B \ (p +ᵥ B)).indicator (fun _ => (1 : ℝ)) x +
            ((p +ᵥ B) \ B).indicator (fun _ => (1 : ℝ)) x := by
      ext x
      by_cases hxB : x ∈ B <;> by_cases hxpB : x ∈ p +ᵥ B <;>
        simp [g, fB, fBp, hxB, hxpB]
    rw [hpoint, integral_add ((integrable_const (1 : ℝ)).indicator (hBm.diff hBm_p))
      ((integrable_const (1 : ℝ)).indicator (hBm_p.diff hBm)),
      integral_indicator_const (1 : ℝ) (hBm.diff hBm_p),
      integral_indicator_const (1 : ℝ) (hBm_p.diff hBm)]
    simp only [smul_eq_mul, mul_one]
    have hneg : volume.real ((p +ᵥ B) \ B) = phi_torus B (-p) := by
      unfold phi_torus
      simp [Measure.real, measure_sdiff_neg_vadd]
    rw [hneg, phi_torus_neg hBm p]
    unfold phi_torus
    ring
  simpa only [hcoeff, hint_rhs] using hp

theorem phi_torus_continuous {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B) :
    Continuous (phi_torus B) := by
  have h2 : Continuous (fun p : Td d =>
      ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2) := by
    refine continuous_tsum
      (fun h => continuous_const.mul
        ((continuous_const.sub (UnitAddTorus.mFourier (-h)).continuous).norm.pow 2))
      ((hasSum_sq_hatInd_torus hBm).summable.mul_right 4) ?_
    intro h p
    have hnorm : ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ≤ 2 := by
      calc ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖
          ≤ ‖(1 : ℂ)‖ + ‖UnitAddTorus.mFourier (-h) p‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, norm_mFourier_apply]
        _ = 2 := by norm_num
    have hsq : ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((1 : ℂ) - UnitAddTorus.mFourier (-h) p)]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖hatInd_torus B h‖]
  have heq : phi_torus B = fun p : Td d =>
      (1 / 2 : ℝ) * ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 *
        ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2 := by
    ext p
    rw [(hasSum_two_mul_phi_torus hBm p).tsum_eq]
    ring
  rw [heq]
  exact continuous_const.mul h2

/-! ### 2. Lemma 2.1 on `𝕋^d` and `ℤ^d` -/

theorem macbeath_compact_torus {d : ℕ} {S : Set (Td d)} (hS : IsCompact S) (hSne : S.Nonempty) :
    min (1 : ℝ) (2 * volume.real S) ≤ volume.real (S + S) := by
  have hSS_closed : IsClosed (S + S) := (hS.add hS).isClosed
  have htend_meas :
      Tendsto (fun r : ℝ => volume (Metric.cthickening r (S + S)))
        (𝓝 0) (𝓝 (volume (S + S))) :=
    tendsto_measure_cthickening_of_isClosed ⟨1, zero_lt_one, measure_ne_top _ _⟩ hSS_closed
  have htend_real :
      Tendsto (fun δ : ℝ => volume.real (Metric.cthickening (2 * δ) (S + S)))
        (𝓝[>] (0 : ℝ)) (𝓝 (volume.real (S + S))) := by
    have hmul : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun δ : ℝ => 2 * δ) (𝓝 (0 : ℝ)) (𝓝 (2 * (0 : ℝ))) :=
        (continuous_const.mul continuous_id).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact ((ENNReal.tendsto_toReal (measure_ne_top volume (S + S))).comp htend_meas).comp hmul
  refine ge_of_tendsto htend_real ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  change 0 < δ at hδ
  let U : Set (Td d) := Metric.thickening δ S
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hSU : S ⊆ U := Metric.self_subset_thickening hδ S
  have hU_ne : U.Nonempty := hSne.mono hSU
  have hUU_sub : U + U ⊆ Metric.cthickening (2 * δ) (S + S) := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    obtain ⟨s, hs, hus⟩ := Metric.mem_thickening_iff.mp hu
    obtain ⟨t, ht, hvt⟩ := Metric.mem_thickening_iff.mp hv
    refine Metric.thickening_subset_cthickening (2 * δ) (S + S) ?_
    rw [Metric.mem_thickening_iff]
    refine ⟨s + t, Set.add_mem_add hs ht, ?_⟩
    calc dist (u + v) (s + t)
        = ‖(u + v) - (s + t)‖ := dist_eq_norm _ _
      _ = ‖(u - s) + (v - t)‖ := by congr 1; abel
      _ ≤ ‖u - s‖ + ‖v - t‖ := norm_add_le _ _
      _ = dist u s + dist v t := by rw [← dist_eq_norm, ← dist_eq_norm]
      _ < δ + δ := add_lt_add hus hvt
      _ = 2 * δ := by ring
  calc min (1 : ℝ) (2 * volume.real S)
      ≤ min (1 : ℝ) (volume.real U + volume.real U) := by
        have hle : volume.real S ≤ volume.real U := measureReal_mono hSU
        exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))
    _ ≤ volume.real (U + U) :=
        MeasureTheory.measure_real_add_ge_min_of_isOpen_torus hU_open hU_ne hU_open hU_ne
    _ ≤ volume.real (Metric.cthickening (2 * δ) (S + S)) := measureReal_mono hUU_sub

private lemma integral_phi_torus {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B) :
    (∫ p : Td d, phi_torus B p) = volume.real B - (volume.real B) ^ 2 := by
  let F : Zd d → Td d → ℝ := fun h p =>
    ‖hatInd_torus B h‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2
  have hF_int : ∀ h : Zd d, Integrable (F h) volume := fun h =>
    continuous_integrable_td (continuous_const.mul
      ((continuous_const.sub (UnitAddTorus.mFourier (-h)).continuous).norm.pow 2))
  have hF_bound : ∀ h : Zd d, ∀ p : Td d, ‖F h p‖ ≤ 4 * ‖hatInd_torus B h‖ ^ 2 := by
    intro h p
    have hnorm : ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ≤ 2 := by
      calc ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖
          ≤ ‖(1 : ℂ)‖ + ‖UnitAddTorus.mFourier (-h) p‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, norm_mFourier_apply]
        _ = 2 := by norm_num
    have hsq : ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((1 : ℂ) - UnitAddTorus.mFourier (-h) p)]
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg ‖hatInd_torus B h‖]
  have hF_sum : Summable (fun h : Zd d => ∫ p : Td d, ‖F h p‖) := by
    refine Summable.of_nonneg_of_le
      (fun h => integral_nonneg (fun p => norm_nonneg _))
      (fun h => ?_)
      ((hasSum_sq_hatInd_torus hBm).summable.mul_left 4)
    calc (∫ p : Td d, ‖F h p‖)
        ≤ ∫ _ : Td d, (4 * ‖hatInd_torus B h‖ ^ 2) :=
          integral_mono (hF_int h).norm (integrable_const _) (hF_bound h)
      _ = 4 * ‖hatInd_torus B h‖ ^ 2 := by simp
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hrhs : (∫ p : Td d, ∑' h : Zd d, F h p) = 2 * ∫ p : Td d, phi_torus B p := by
    have hpt : (fun p : Td d => ∑' h : Zd d, F h p) = fun p : Td d => 2 * phi_torus B p := by
      ext p
      exact (hasSum_two_mul_phi_torus hBm p).tsum_eq
    rw [hpt, integral_const_mul]
  have hterm : ∀ h : Zd d,
      (∫ p : Td d, F h p) = if h = 0 then 0 else 2 * ‖hatInd_torus B h‖ ^ 2 := by
    intro h
    dsimp [F]
    rw [integral_const_mul]
    have hsq_eq : (fun p : Td d => ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ^ 2) =
        fun p : Td d => 2 - 2 * (UnitAddTorus.mFourier (-h) p).re := by
      ext p
      have hn : ‖UnitAddTorus.mFourier (-h) p‖ ^ 2 = 1 := by
        rw [norm_mFourier_apply]
        norm_num
      rw [Complex.sq_norm] at hn ⊢
      rw [Complex.normSq_apply] at hn ⊢
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      have hring :
          (1 - (UnitAddTorus.mFourier (-h) p).re) * (1 - (UnitAddTorus.mFourier (-h) p).re) +
              (0 - (UnitAddTorus.mFourier (-h) p).im) * (0 - (UnitAddTorus.mFourier (-h) p).im) =
            1 - 2 * (UnitAddTorus.mFourier (-h) p).re +
              ((UnitAddTorus.mFourier (-h) p).re * (UnitAddTorus.mFourier (-h) p).re +
                (UnitAddTorus.mFourier (-h) p).im * (UnitAddTorus.mFourier (-h) p).im) := by ring
      linarith
    rw [hsq_eq]
    have hre_int : Integrable (fun p : Td d => (UnitAddTorus.mFourier (-h) p).re) volume :=
      continuous_integrable_td (Complex.continuous_re.comp (UnitAddTorus.mFourier (-h)).continuous)
    have hre_eq :
        (∫ p : Td d, (UnitAddTorus.mFourier (-h) p).re) =
          (∫ p : Td d, UnitAddTorus.mFourier (-h) p).re :=
      integral_re (continuous_integrable_td (UnitAddTorus.mFourier (-h)).continuous)
    rw [integral_sub (integrable_const (2 : ℝ)) (hre_int.const_mul 2),
      integral_const, integral_const_mul, hre_eq, integral_mFourier_eq (-h)]
    by_cases hh : h = 0
    · subst hh
      simp
    · have hnh : -h ≠ 0 := neg_ne_zero.mpr hh
      simp [hh, hnh]
      ring
  have hdecomp := (hasSum_sq_hatInd_torus hBm).summable.tsum_eq_add_tsum_ite (0 : Zd d)
  rw [(hasSum_sq_hatInd_torus hBm).tsum_eq, hatInd_torus_zero] at hdecomp
  have hnorm0 : ‖(volume.real B : ℂ)‖ ^ 2 = (volume.real B) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm0] at hdecomp
  have htsum_lhs : (∑' h : Zd d, ∫ p : Td d, F h p) =
      2 * (volume.real B - (volume.real B) ^ 2) := by
    simp_rw [hterm]
    have hfactor : (fun h : Zd d => if h = 0 then (0 : ℝ) else 2 * ‖hatInd_torus B h‖ ^ 2) =
        fun h : Zd d => 2 * (if h = 0 then (0 : ℝ) else ‖hatInd_torus B h‖ ^ 2) := by
      ext h
      by_cases hh : h = 0 <;> simp [hh]
    rw [hfactor, tsum_mul_left]
    linarith
  linarith

private lemma mul_measureReal_le_integral_of_le {d : ℕ} {f : Td d → ℝ} {s : Set (Td d)} {c : ℝ}
    (hf_int : Integrable f volume) (hf0 : ∀ p, 0 ≤ f p)
    (hs : MeasurableSet s) (hcf : ∀ p ∈ s, c ≤ f p) :
    c * volume.real s ≤ ∫ p : Td d, f p := by
  calc c * volume.real s
      ≤ ∫ p in s, f p :=
        setIntegral_ge_of_const_le_real hs (measure_ne_top volume s) hcf hf_int.integrableOn
    _ ≤ (∫ p in s, f p) + (∫ p in sᶜ, f p) :=
        le_add_of_nonneg_right (setIntegral_nonneg hs.compl (fun p _ => hf0 p))
    _ = ∫ p : Td d, f p := integral_add_compl hs hf_int

private lemma dyadic_eps_succ (M : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * M = ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * M) / 2 := by
  have hexp : (-(↑(j + 1) + 1 : ℤ)) = (-(↑j + 1 : ℤ)) - 1 := by push_cast; ring
  rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private lemma dyadic_cap_succ (M : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (1 - (↑(j + 1) : ℤ)) * M = ((2 : ℝ) ^ (1 - (j : ℤ)) * M) / 2 := by
  have hexp : (1 - (↑(j + 1) : ℤ)) = (1 - (j : ℤ)) - 1 := by push_cast; ring
  rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private lemma two_zpow_neg_succ_le_half (j : ℕ) :
    (2 : ℝ) ^ (-(↑j + 1 : ℤ)) ≤ 1 / 2 := by
  calc (2 : ℝ) ^ (-(↑j + 1 : ℤ))
      ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    _ = 1 / 2 := by norm_num

theorem lemma_2_1_torus {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B)
    (hB0 : 0 < volume.real B) (hBhalf : volume.real B ≤ 1 / 2) (j : ℕ) :
    volume.real (S_torus B ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B)) ≤
      (2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B := by
  have hphi_cont : Continuous (phi_torus B) := phi_torus_continuous hBm
  have hphi_le : ∀ p : Td d, phi_torus B p ≤ volume.real B := fun p =>
    measureReal_mono Set.diff_subset
  induction j with
  | zero =>
    have he0 : (2 : ℝ) ^ (-(↑(0 : ℕ) + 1 : ℤ)) * volume.real B = volume.real B / 2 := by
      norm_num
      ring
    have hc0 : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * volume.real B = 2 * volume.real B := by norm_num
    rw [he0, hc0]
    let S0 : Set (Td d) := S_torus B (volume.real B / 2)
    have hS0_meas : MeasurableSet S0 :=
      (isClosed_le hphi_cont continuous_const).measurableSet
    have hg_int : Integrable (fun p : Td d => volume.real B - phi_torus B p) volume :=
      continuous_integrable_td (continuous_const.sub hphi_cont)
    have hmarkov := mul_measureReal_le_integral_of_le (c := volume.real B / 2) hg_int
      (fun p => sub_nonneg.mpr (hphi_le p)) hS0_meas
      (fun p hp => by
        change phi_torus B p ≤ volume.real B / 2 at hp
        linarith)
    have hint_g : (∫ p : Td d, (volume.real B - phi_torus B p)) = (volume.real B) ^ 2 := by
      rw [integral_sub (integrable_const _) (continuous_integrable_td hphi_cont),
        integral_const, integral_phi_torus hBm]
      simp
    rw [hint_g] at hmarkov
    dsimp only [S0] at hmarkov
    nlinarith
  | succ j ih =>
    let ε : ℝ := (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B
    have hε_pos : 0 < ε := mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hB0
    have hε_le_half : ε ≤ volume.real B / 2 := by
      have h2 := two_zpow_neg_succ_le_half j
      dsimp [ε]
      nlinarith
    rw [dyadic_eps_succ (volume.real B) j, dyadic_cap_succ (volume.real B) j]
    change volume.real (S_torus B (ε / 2)) ≤ ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) / 2
    let S : Set (Td d) := S_torus B (ε / 2)
    have hS_closed : IsClosed S := isClosed_le hphi_cont continuous_const
    have hS_compact : IsCompact S := hS_closed.isCompact
    have hS_ne : S.Nonempty := ⟨0, by
      change phi_torus B 0 ≤ ε / 2
      rw [phi_torus_zero]
      linarith⟩
    have hSS_sub : S + S ⊆ S_torus B ε := by
      rintro _ ⟨p, hp, q, hq, rfl⟩
      change phi_torus B p ≤ ε / 2 at hp
      change phi_torus B q ≤ ε / 2 at hq
      change phi_torus B (p + q) ≤ ε
      have hsub := phi_torus_subadd hBm p q
      linarith
    have hmac := macbeath_compact_torus hS_compact hS_ne
    have hSS_lt_one : volume.real (S + S) < 1 := by
      by_contra hge
      push_neg at hge
      have hSS_closed : IsClosed (S + S) := (hS_compact.add hS_compact).isClosed
      have hcompl_empty : (S + S)ᶜ = ∅ := by
        by_contra hne
        have hne' : ((S + S)ᶜ).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
        have hopen : IsOpen ((S + S)ᶜ) := hSS_closed.isOpen_compl
        have hpos : 0 < volume.real ((S + S)ᶜ) :=
          ENNReal.toReal_pos (hopen.measure_ne_zero volume hne') (measure_ne_top volume _)
        have hsum := measureReal_add_measureReal_compl (μ := volume) hSS_closed.measurableSet
        have huniv : volume.real (Set.univ : Set (Td d)) = 1 := by simp
        rw [huniv] at hsum
        linarith
      have hSS_univ : S + S = Set.univ := compl_empty_iff.mp hcompl_empty
      have hphi_everywhere : ∀ p : Td d, phi_torus B p ≤ volume.real B / 2 := by
        intro p
        have hp : p ∈ S_torus B ε := hSS_sub (hSS_univ ▸ Set.mem_univ p)
        change phi_torus B p ≤ ε at hp
        linarith
      let g : Td d → ℝ := fun p => volume.real B / 2 - phi_torus B p
      have hg_cont : Continuous g := continuous_const.sub hphi_cont
      let U0 : Set (Td d) := {p : Td d | volume.real B / 4 < g p}
      have hU0_open : IsOpen U0 := isOpen_lt continuous_const hg_cont
      have hU0_ne : U0.Nonempty := ⟨0, by
        change volume.real B / 4 < volume.real B / 2 - phi_torus B 0
        rw [phi_torus_zero]
        linarith⟩
      have hU0_pos : 0 < volume.real U0 :=
        ENNReal.toReal_pos (hU0_open.measure_ne_zero volume hU0_ne) (measure_ne_top volume U0)
      have hmarkov := mul_measureReal_le_integral_of_le
        (continuous_integrable_td hg_cont)
        (fun p => sub_nonneg.mpr (hphi_everywhere p))
        hU0_open.measurableSet
        (fun p hp => le_of_lt hp)
      have hint_g : (∫ p : Td d, g p) = (volume.real B) ^ 2 - volume.real B / 2 := by
        dsimp [g]
        rw [integral_sub (integrable_const _) (continuous_integrable_td hphi_cont),
          integral_const, integral_phi_torus hBm]
        simp
        ring
      rw [hint_g] at hmarkov
      nlinarith
    have h2S : 2 * volume.real S ≤ volume.real (S + S) := by
      by_cases hle : 1 ≤ 2 * volume.real S
      · rw [min_eq_left hle] at hmac
        linarith
      · push_neg at hle
        rwa [min_eq_right hle.le] at hmac
    have hSS_le : volume.real (S + S) ≤ (2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B :=
      (measureReal_mono hSS_sub).trans ih
    linarith

private lemma two_mul_card_sub_one_le_card_add {d : ℕ} {S : Finset (Zd d)} (hSne : S.Nonempty) :
    S.card + S.card - 1 ≤ (S + S).card := by
  let SL : Finset (Lex (Zd d)) := S.image toLex
  have hSL_ne : SL.Nonempty := hSne.image toLex
  have hSL_card : SL.card = S.card := Finset.card_image_of_injective S toLex.injective
  have hcd := cauchy_davenport_add_of_linearOrder_isCancelAdd hSL_ne hSL_ne
  rw [hSL_card] at hcd
  refine hcd.trans (le_of_eq ?_)
  rw [← Finset.card_image_of_injective (S + S) toLex.injective]
  congr 1
  ext z
  simp only [SL, Finset.mem_add, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨toLex a, ⟨a, ha, rfl⟩, toLex b, ⟨b, hb, rfl⟩, rfl⟩

theorem lemma_2_1_lat {d : ℕ} {A : Finset (Zd d)} (hAne : A.Nonempty) (j : ℕ) :
    (S_lat A ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ))).Finite ∧
    ((S_lat A ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ))).ncard : ℝ) ≤
      1 + (2 : ℝ) ^ (1 - (j : ℤ)) * (A.card : ℝ) := by
  have hA_pos_nat : 0 < A.card := Finset.card_pos.mpr hAne
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos_nat
  have hfin_all : ∀ k : ℕ,
      (S_lat A ((2 : ℝ) ^ (-(↑k + 1 : ℤ)) * (A.card : ℝ))).Finite := by
    intro k
    refine (phi_lat_eq_card_of_large A).subset ?_
    intro h hh
    change (phi_lat A h : ℝ) ≤ (2 : ℝ) ^ (-(↑k + 1 : ℤ)) * (A.card : ℝ) at hh
    simp only [Set.mem_setOf_eq]
    have h2 := two_zpow_neg_succ_le_half k
    have hlt : (phi_lat A h : ℝ) < (A.card : ℝ) := by nlinarith
    exact Nat.cast_lt.mp hlt
  refine ⟨hfin_all j, ?_⟩
  induction j with
  | zero =>
    let F0 : Finset (Zd d) := (hfin_all 0).toFinset
    rw [Set.ncard_eq_toFinset_card _ (hfin_all 0)]
    change (F0.card : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * (A.card : ℝ)
    have hsum_nat : ∑ h ∈ F0, (A.card - phi_lat A h) ≤ A.card * A.card := by
      have hterm : ∀ h : Zd d, A.card - phi_lat A h =
          (A.filter (fun y => y - h ∈ A)).card := by
        intro h
        unfold phi_lat
        have hsd := Finset.card_sdiff_add_card_inter A (A.image (fun x => x + h))
        have hinter : A ∩ A.image (fun x => x + h) = A.filter (fun y => y - h ∈ A) := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          constructor
          · rintro ⟨x, hxA, rfl⟩
            simpa using hxA
          · intro hy
            exact ⟨y - h, hy, by abel⟩
        rw [hinter] at hsd
        omega
      calc ∑ h ∈ F0, (A.card - phi_lat A h)
          = ∑ h ∈ F0, (A.filter (fun y => y - h ∈ A)).card :=
            Finset.sum_congr rfl (fun h _ => hterm h)
        _ = ∑ h ∈ F0, ∑ y ∈ A, (if y - h ∈ A then 1 else 0) := by
            refine Finset.sum_congr rfl fun h _ => ?_
            rw [Finset.card_filter]
        _ = ∑ y ∈ A, ∑ h ∈ F0, (if y - h ∈ A then 1 else 0) := Finset.sum_comm
        _ = ∑ y ∈ A, (F0.filter (fun h => y - h ∈ A)).card := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.card_filter]
        _ ≤ ∑ _y ∈ A, A.card := by
            refine Finset.sum_le_sum fun y _ => ?_
            have hinj : Function.Injective (fun h : Zd d => y - h) := fun h₁ h₂ heq =>
              sub_right_inj.mp heq
            calc (F0.filter (fun h => y - h ∈ A)).card
                = ((F0.filter (fun h => y - h ∈ A)).image (fun h => y - h)).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ A.card := by
                  refine Finset.card_le_card ?_
                  intro z hz
                  simp only [Finset.mem_image, Finset.mem_filter] at hz
                  rcases hz with ⟨h, ⟨_, hzA⟩, rfl⟩
                  exact hzA
        _ = A.card * A.card := by simp
    have hsum_real : (F0.card : ℝ) * ((A.card : ℝ) / 2) ≤ (A.card : ℝ) * (A.card : ℝ) := by
      calc (F0.card : ℝ) * ((A.card : ℝ) / 2)
          = ∑ _h ∈ F0, ((A.card : ℝ) / 2) := by simp
        _ ≤ ∑ h ∈ F0, ((A.card - phi_lat A h : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh' : h ∈ S_lat A ((2 : ℝ) ^ (-(↑(0 : ℕ) + 1 : ℤ)) * (A.card : ℝ)) :=
              (hfin_all 0).mem_toFinset.mp hh
            change (phi_lat A h : ℝ) ≤ (2 : ℝ) ^ (-(↑(0 : ℕ) + 1 : ℤ)) * (A.card : ℝ) at hh'
            norm_num at hh'
            rw [Nat.cast_sub (phi_lat_le_card A h)]
            linarith
        _ = ((∑ h ∈ F0, (A.card - phi_lat A h) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((A.card * A.card : ℕ) : ℝ) := Nat.cast_le.mpr hsum_nat
        _ = (A.card : ℝ) * (A.card : ℝ) := by push_cast; rfl
    have hc0 : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * (A.card : ℝ) = 2 * (A.card : ℝ) := by norm_num
    rw [hc0]
    nlinarith
  | succ j ih =>
    let F_j : Finset (Zd d) := (hfin_all j).toFinset
    let F_succ : Finset (Zd d) := (hfin_all (j + 1)).toFinset
    rw [Set.ncard_eq_toFinset_card _ (hfin_all j)] at ih
    rw [Set.ncard_eq_toFinset_card _ (hfin_all (j + 1))]
    change (F_j.card : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - (j : ℤ)) * (A.card : ℝ) at ih
    change (F_succ.card : ℝ) ≤ 1 + (2 : ℝ) ^ (1 - (↑(j + 1) : ℤ)) * (A.card : ℝ)
    rw [dyadic_cap_succ (A.card : ℝ) j]
    have hne : F_succ.Nonempty := ⟨0, by
      rw [(hfin_all (j + 1)).mem_toFinset]
      change (phi_lat A 0 : ℝ) ≤ (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * (A.card : ℝ)
      rw [phi_lat_zero, Nat.cast_zero]
      positivity⟩
    have hsub : F_succ + F_succ ⊆ F_j := by
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hz
      rw [(hfin_all (j + 1)).mem_toFinset] at hx hy
      rw [(hfin_all j).mem_toFinset]
      change (phi_lat A x : ℝ) ≤ (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * (A.card : ℝ) at hx
      change (phi_lat A y : ℝ) ≤ (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * (A.card : ℝ) at hy
      change (phi_lat A (x + y) : ℝ) ≤ (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (A.card : ℝ)
      rw [dyadic_eps_succ (A.card : ℝ) j] at hx hy
      have hsubadd : (phi_lat A (x + y) : ℝ) ≤ (phi_lat A x : ℝ) + (phi_lat A y : ℝ) := by
        exact_mod_cast phi_lat_subadd A x y
      linarith
    have hcd : F_succ.card + F_succ.card - 1 ≤ F_j.card :=
      (two_mul_card_sub_one_le_card_add hne).trans (Finset.card_le_card hsub)
    have h1 : 1 ≤ F_succ.card := Finset.card_pos.mpr hne
    have hcd_nat : 2 * F_succ.card ≤ F_j.card + 1 := by omega
    have hcd_real : 2 * (F_succ.card : ℝ) ≤ (F_j.card : ℝ) + 1 := by exact_mod_cast hcd_nat
    linarith

/-! ### 3. Lemma 3.1, particle-hole symmetry, and Proposition 3.2 on `ℤ^d` -/

theorem V_lat_eq_tsum {d : ℕ} (A : Finset (Zd d)) {B : Set (Td d)} (hBm : MeasurableSet B) :
    Summable (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) ∧
    V_lat A B = ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ) := by
  have hsumB := hasSum_sq_hatInd_torus hBm
  have hsummable : Summable (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by
    refine Summable.of_nonneg_of_le
      (fun h => by positivity)
      (fun h => mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (phi_lat_le_card A h)) (sq_nonneg _))
      (hsumB.summable.mul_right (A.card : ℝ))
  refine ⟨hsummable, ?_⟩
  unfold V_lat T_lat
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Finset.univ_eq_attach, Complex.re_sum, Complex.sub_re]
  rw [Finset.sum_attach A (fun x =>
      (hatInd_torus B (x - x)).re -
        ∑ y ∈ A.attach, (hatInd_torus B (y.1 - x) * hatInd_torus B (x - y.1)).re)]
  have hrow : ∀ x ∈ A,
      (hatInd_torus B (x - x)).re -
          ∑ y ∈ A.attach, (hatInd_torus B (y.1 - x) * hatInd_torus B (x - y.1)).re =
        ∑' h : Zd d, if x ∈ A.image (fun y => y + h) then (0 : ℝ) else ‖hatInd_torus B h‖ ^ 2 := by
    intro x _hx
    rw [Finset.sum_attach A (fun y => (hatInd_torus B (y - x) * hatInd_torus B (x - y)).re)]
    have hdiag : (hatInd_torus B (x - x)).re = ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 := by
      rw [sub_self, hatInd_torus_zero, Complex.ofReal_re, hsumB.tsum_eq]
    have hprod : ∀ y : Zd d,
        (hatInd_torus B (y - x) * hatInd_torus B (x - y)).re = ‖hatInd_torus B (x - y)‖ ^ 2 := by
      intro y
      have hneg : y - x = -(x - y) := by abel
      rw [hneg, hatInd_torus_neg, mul_comm, Complex.mul_conj']
      norm_cast
    simp_rw [hprod]
    let Sx : Finset (Zd d) := A.image (fun y => x - y)
    have hmem_iff : ∀ h : Zd d, x ∈ A.image (fun y => y + h) ↔ h ∈ Sx := by
      intro h
      simp only [Sx, Finset.mem_image]
      constructor
      · rintro ⟨y, hyA, hyx⟩
        refine ⟨y, hyA, ?_⟩
        calc x - y = (y + h) - y := by rw [hyx]
          _ = h := by abel
      · rintro ⟨y, hyA, rfl⟩
        exact ⟨y, hyA, by abel⟩
    let g2 : Zd d → ℝ := fun h =>
      if x ∈ A.image (fun y => y + h) then ‖hatInd_torus B h‖ ^ 2 else 0
    have hg2_sum : Summable g2 := by
      refine summable_of_ne_finset_zero (s := Sx) fun h hh => ?_
      have hnot : x ∉ A.image (fun y => y + h) := fun h' => hh ((hmem_iff h).mp h')
      exact if_neg hnot
    have hg2_tsum : (∑ y ∈ A, ‖hatInd_torus B (x - y)‖ ^ 2) = ∑' h : Zd d, g2 h := by
      rw [tsum_eq_sum (s := Sx) (fun h hh => by
        have hnot : x ∉ A.image (fun y => y + h) := fun h' => hh ((hmem_iff h).mp h')
        exact if_neg hnot)]
      have hcongr : ∑ h ∈ Sx, g2 h = ∑ h ∈ Sx, ‖hatInd_torus B h‖ ^ 2 := by
        refine Finset.sum_congr rfl fun h hh => ?_
        exact if_pos ((hmem_iff h).mpr hh)
      rw [hcongr]
      exact (Finset.sum_image (f := fun h => ‖hatInd_torus B h‖ ^ 2)
        (fun y₁ _ y₂ _ heq => sub_right_inj.mp heq)).symm
    rw [hdiag, hg2_tsum, ← hsumB.summable.tsum_sub hg2_sum]
    refine tsum_congr fun h => ?_
    by_cases hximg : x ∈ A.image (fun y => y + h) <;>
      simp only [g2, hximg, ↓reduceIte, sub_self, sub_zero]
  rw [Finset.sum_congr rfl hrow]
  have hrow_sum : ∀ x ∈ A, Summable (fun h : Zd d =>
      if x ∈ A.image (fun y => y + h) then (0 : ℝ) else ‖hatInd_torus B h‖ ^ 2) := by
    intro x _
    refine Summable.of_nonneg_of_le
      (fun h => by split_ifs <;> positivity)
      (fun h => by split_ifs <;> simp [sq_nonneg])
      hsumB.summable
  rw [← Summable.tsum_finsetSum hrow_sum]
  refine tsum_congr fun h => ?_
  have hinner :
      (∑ x ∈ A, if x ∈ A.image (fun y => y + h) then (0 : ℝ) else ‖hatInd_torus B h‖ ^ 2) =
        ‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ) := by
    have hite : (fun x : Zd d =>
          if x ∈ A.image (fun y => y + h) then (0 : ℝ) else ‖hatInd_torus B h‖ ^ 2) =
        fun x : Zd d =>
          (if x ∉ A.image (fun y => y + h) then (1 : ℝ) else 0) * ‖hatInd_torus B h‖ ^ 2 := by
      ext x
      by_cases hx : x ∈ A.image (fun y => y + h) <;>
        simp only [hx, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_mul, one_mul]
    rw [Finset.sum_congr rfl (fun x _ => congr_fun hite x), ← Finset.sum_mul]
    unfold phi_lat
    rw [Finset.sdiff_eq_filter, Finset.sum_boole, mul_comm]
  exact hinner

theorem V_lat_compl {d : ℕ} (A : Finset (Zd d)) {B : Set (Td d)} (hBm : MeasurableSet B) :
    V_lat A Bᶜ = V_lat A B := by
  rw [(V_lat_eq_tsum A hBm.compl).2, (V_lat_eq_tsum A hBm).2]
  refine tsum_congr fun h => ?_
  by_cases hh : h = 0
  · subst hh
    simp [phi_lat_zero]
  · have hadd : hatInd_torus B h + hatInd_torus Bᶜ h = 0 := by
      unfold hatInd_torus
      rw [integral_add_compl hBm
        (continuous_integrable_td (UnitAddTorus.mFourier (-h)).continuous),
        integral_mFourier_eq (-h), if_neg (neg_ne_zero.mpr hh)]
    have hneg : hatInd_torus Bᶜ h = -hatInd_torus B h := eq_neg_of_add_eq_zero_right hadd
    rw [hneg, norm_neg]

private lemma mFourier_integral_finset_sum {d : ℕ} (s : Zd d → ℝ) {F : Finset (Zd d)}
    (hF : ∀ x ∉ F, s x = 0) (n : Zd d) :
    (∫ p : Td d, UnitAddTorus.mFourier (-n) p *
        (∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p)) =
      (s (-n) : ℂ) := by
  have hfun : (fun p : Td d => UnitAddTorus.mFourier (-n) p *
        (∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p)) =
      fun p : Td d => ∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-(n + x)) p := by
    ext p
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hneg_add : -(n + x) = -n + -x := by abel
    rw [hneg_add, UnitAddTorus.mFourier_add]
    ring
  rw [hfun, integral_finsetSum F (fun x _ =>
    (continuous_integrable_td (UnitAddTorus.mFourier (-(n + x))).continuous).const_mul (s x : ℂ))]
  have hterm : ∀ x ∈ F,
      (∫ p : Td d, (s x : ℂ) * UnitAddTorus.mFourier (-(n + x)) p) =
        if x = -n then (s (-n) : ℂ) else 0 := by
    intro x _
    rw [integral_const_mul, integral_mFourier_eq (-(n + x))]
    by_cases hxn : x = -n
    · subst hxn
      simp
    · have hne : -(n + x) ≠ 0 := by
        intro hz
        have hnx : n + x = 0 := neg_eq_zero.mp hz
        exact hxn (eq_neg_of_add_eq_zero_right hnx)
      rw [if_neg hne, if_neg hxn, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmem : -n ∈ F
  · simp [hmem]
  · simp [hmem, hF (-n) hmem]

private lemma parseval_shat_diff_lat {d : ℕ} (s : Zd d → ℝ) (hs : s.support.Finite) (h : Zd d) :
    (∑' x : Zd d, (s x - s (x - h)) ^ 2) =
      ∫ p : Td d,
        ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
          ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2 := by
  let F : Finset (Zd d) := hs.toFinset
  have hF : ∀ x ∉ F, s x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hs.mem_toFinset.mpr hne)
  let shat : Td d → ℂ := fun p => ∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p
  have hshat_eq : ∀ p : Td d,
      (∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p) = shat p := fun p =>
    tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])
  have hshat_cont : Continuous shat :=
    continuous_finsetSum F (fun x _ => continuous_const.mul (UnitAddTorus.mFourier (-x)).continuous)
  let g : Td d → ℂ := fun p => shat p * (1 - UnitAddTorus.mFourier (-h) p)
  have hg_cont : Continuous g :=
    hshat_cont.mul (continuous_const.sub (UnitAddTorus.mFourier (-h)).continuous)
  have hp := hasSum_sq_mFourier_volume (continuous_memLp_two_td hg_cont)
  have hcoeff : ∀ n : Zd d,
      ‖∫ p : Td d, UnitAddTorus.mFourier (-n) p * g p‖ ^ 2 = (s (-n) - s (-n - h)) ^ 2 := by
    intro n
    have hsplit : (fun p : Td d => UnitAddTorus.mFourier (-n) p * g p) =
        fun p : Td d =>
          UnitAddTorus.mFourier (-n) p * shat p -
            UnitAddTorus.mFourier (-(n + h)) p * shat p := by
      ext p
      have hneg_add : -(n + h) = -n + -h := by abel
      rw [hneg_add, UnitAddTorus.mFourier_add]
      dsimp [g]
      ring
    have hint1 : Integrable (fun p : Td d => UnitAddTorus.mFourier (-n) p * shat p) volume :=
      continuous_integrable_td ((UnitAddTorus.mFourier (-n)).continuous.mul hshat_cont)
    have hint2 : Integrable (fun p : Td d => UnitAddTorus.mFourier (-(n + h)) p * shat p) volume :=
      continuous_integrable_td ((UnitAddTorus.mFourier (-(n + h))).continuous.mul hshat_cont)
    rw [hsplit, integral_sub hint1 hint2,
      mFourier_integral_finset_sum s hF n, mFourier_integral_finset_sum s hF (n + h)]
    have hsub_idx : -(n + h) = -n - h := by abel
    rw [hsub_idx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrhs : (∫ p : Td d, ‖g p‖ ^ 2) =
      ∫ p : Td d,
        ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
          ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2 := by
    refine congr_arg (fun fn : Td d → ℝ => ∫ p : Td d, fn p) ?_
    ext p
    rw [hshat_eq p]
    dsimp [g]
    rw [norm_mul, mul_pow]
  have htsum := hp.tsum_eq
  simp_rw [hcoeff] at htsum
  have hneg_tsum :
      (∑' n : Zd d, (s (-n) - s (-n - h)) ^ 2) = ∑' x : Zd d, (s x - s (x - h)) ^ 2 :=
    tsum_comp_neg (fun x : Zd d => (s x - s (x - h)) ^ 2)
  rw [hneg_tsum] at htsum
  exact htsum.trans hrhs

private lemma parseval_shat_lat {d : ℕ} (s : Zd d → ℝ) (hs : s.support.Finite) :
    (∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2) =
      ∑' x : Zd d, (s x) ^ 2 := by
  let F : Finset (Zd d) := hs.toFinset
  have hF : ∀ x ∉ F, s x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hs.mem_toFinset.mpr hne)
  let shat : Td d → ℂ := fun p => ∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p
  have hshat_eq : ∀ p : Td d,
      (∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p) = shat p := fun p =>
    tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])
  have hshat_cont : Continuous shat :=
    continuous_finsetSum F (fun x _ => continuous_const.mul (UnitAddTorus.mFourier (-x)).continuous)
  have hp := hasSum_sq_mFourier_volume (continuous_memLp_two_td hshat_cont)
  have hcoeff : ∀ n : Zd d,
      ‖∫ p : Td d, UnitAddTorus.mFourier (-n) p * shat p‖ ^ 2 = (s (-n)) ^ 2 := by
    intro n
    rw [mFourier_integral_finset_sum s hF n, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htsum := hp.tsum_eq
  simp_rw [hcoeff] at htsum
  have hneg_tsum : (∑' n : Zd d, (s (-n)) ^ 2) = ∑' x : Zd d, (s x) ^ 2 :=
    tsum_comp_neg (fun x : Zd d => (s x) ^ 2)
  rw [hneg_tsum] at htsum
  have hint_eq :
      (∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2) =
        ∫ p : Td d, ‖shat p‖ ^ 2 := by
    refine congr_arg (fun fn : Td d → ℝ => ∫ p : Td d, fn p) ?_
    ext p
    rw [hshat_eq p]
  exact hint_eq.trans htsum.symm

private lemma norm_shat_le_norm1 {d : ℕ} (s : Zd d → ℝ) (hs : s.support.Finite) (p : Td d) :
    ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ≤ ∑' x : Zd d, |s x| := by
  let F : Finset (Zd d) := hs.toFinset
  have hF : ∀ x ∉ F, s x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hs.mem_toFinset.mpr hne)
  rw [tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx]),
    tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])]
  calc ‖∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖
      ≤ ∑ x ∈ F, ‖(s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ := norm_sum_le F _
    _ = ∑ x ∈ F, |s x| := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem lemma_3_1_s_lat {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B)
    (s : Zd d → ℝ) (hs : s.support.Finite) :
    Summable (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2 * ∑' x : Zd d, (s x - s (x - h)) ^ 2) ∧
    ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 * (∑' x : Zd d, (s x - s (x - h)) ^ 2) =
      2 * ∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
        phi_torus B p := by
  let F : Finset (Zd d) := hs.toFinset
  have hF : ∀ x ∉ F, s x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hs.mem_toFinset.mpr hne)
  let shat : Td d → ℂ := fun p => ∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p
  have hshat_cont : Continuous shat := by
    have heq : shat = fun p : Td d => ∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p := by
      ext p
      exact tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])
    rw [heq]
    exact continuous_finsetSum F
      (fun x _ => continuous_const.mul (UnitAddTorus.mFourier (-x)).continuous)
  let norm1 : ℝ := ∑' x : Zd d, |s x|
  have hnorm1_nonneg : 0 ≤ norm1 := tsum_nonneg (fun x => abs_nonneg (s x))
  let Φ : Zd d → Td d → ℝ := fun h p =>
    ‖hatInd_torus B h‖ ^ 2 * (‖shat p‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2)
  have hΦ_int : ∀ h : Zd d, Integrable (Φ h) volume := fun h =>
    continuous_integrable_td (continuous_const.mul ((hshat_cont.norm.pow 2).mul
      ((continuous_const.sub (UnitAddTorus.mFourier (-h)).continuous).norm.pow 2)))
  have hΦ_bound : ∀ h : Zd d, ∀ p : Td d,
      ‖Φ h p‖ ≤ (4 * norm1 ^ 2) * ‖hatInd_torus B h‖ ^ 2 := by
    intro h p
    have h1 : ‖shat p‖ ≤ norm1 := norm_shat_le_norm1 s hs p
    have h1_sq : ‖shat p‖ ^ 2 ≤ norm1 ^ 2 := by nlinarith [norm_nonneg (shat p)]
    have h2 : ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ≤ 2 := by
      calc ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖
          ≤ ‖(1 : ℂ)‖ + ‖UnitAddTorus.mFourier (-h) p‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_one, norm_mFourier_apply]
        _ = 2 := by norm_num
    have h2_sq : ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg ((1 : ℂ) - UnitAddTorus.mFourier (-h) p)]
    have hprod_le : ‖shat p‖ ^ 2 * ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ^ 2 ≤
        4 * norm1 ^ 2 := by
      calc ‖shat p‖ ^ 2 * ‖(1 : ℂ) - UnitAddTorus.mFourier (-h) p‖ ^ 2
          ≤ norm1 ^ 2 * 4 := mul_le_mul h1_sq h2_sq (sq_nonneg _) (sq_nonneg _)
        _ = 4 * norm1 ^ 2 := mul_comm _ _
    rw [Real.norm_of_nonneg (by positivity)]
    calc ‖hatInd_torus B h‖ ^ 2 * (‖shat p‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2)
        ≤ ‖hatInd_torus B h‖ ^ 2 * (4 * norm1 ^ 2) :=
          mul_le_mul_of_nonneg_left hprod_le (sq_nonneg _)
      _ = (4 * norm1 ^ 2) * ‖hatInd_torus B h‖ ^ 2 := mul_comm _ _
  have hΦ_sum_norm : Summable (fun h : Zd d => ∫ p : Td d, ‖Φ h p‖) := by
    refine Summable.of_nonneg_of_le
      (fun h => integral_nonneg (fun _ => norm_nonneg _))
      (fun h => ?_)
      ((hasSum_sq_hatInd_torus hBm).summable.mul_left (4 * norm1 ^ 2))
    calc (∫ p : Td d, ‖Φ h p‖)
        ≤ ∫ _ : Td d, ((4 * norm1 ^ 2) * ‖hatInd_torus B h‖ ^ 2) :=
          integral_mono (hΦ_int h).norm (integrable_const _) (hΦ_bound h)
      _ = (4 * norm1 ^ 2) * ‖hatInd_torus B h‖ ^ 2 := by simp
  have hΦ_eval : ∀ h : Zd d,
      (∫ p : Td d, Φ h p) = ‖hatInd_torus B h‖ ^ 2 * ∑' x : Zd d, (s x - s (x - h)) ^ 2 := by
    intro h
    dsimp [Φ]
    rw [integral_const_mul, parseval_shat_diff_lat s hs h]
  have hsummable :
      Summable (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2 * ∑' x : Zd d, (s x - s (x - h)) ^ 2) := by
    refine Summable.of_nonneg_of_le
      (fun h => mul_nonneg (sq_nonneg _) (tsum_nonneg (fun _ => sq_nonneg _)))
      (fun h => ?_)
      hΦ_sum_norm
    rw [← hΦ_eval h]
    exact integral_mono (hΦ_int h) (hΦ_int h).norm (fun p => Real.le_norm_self _)
  refine ⟨hsummable, ?_⟩
  simp_rw [← hΦ_eval]
  rw [integral_tsum_of_summable_integral_norm hΦ_int hΦ_sum_norm]
  have hpt : (fun p : Td d => ∑' h : Zd d, Φ h p) =
      fun p : Td d => 2 * (‖shat p‖ ^ 2 * phi_torus B p) := by
    ext p
    have hpull : (fun h : Zd d => Φ h p) =
        fun h : Zd d =>
          ‖shat p‖ ^ 2 * (‖hatInd_torus B h‖ ^ 2 * ‖1 - UnitAddTorus.mFourier (-h) p‖ ^ 2) := by
      ext h
      dsimp [Φ]
      ring
    rw [hpull, tsum_mul_left, (hasSum_two_mul_phi_torus hBm p).tsum_eq]
    ring
  rw [hpt, integral_const_mul]

private lemma nat_le_two_pow_real (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    calc (n : ℝ) + 1 ≤ (2 : ℝ) ^ n + (2 : ℝ) ^ n := by linarith
      _ = (2 : ℝ) ^ (n + 1) := by ring

private lemma exists_pow_two_sandwich_aux {x : ℝ} (hx : 1 < x) :
    ∀ n : ℕ, x ≤ (2 : ℝ) ^ n → ∃ j : ℕ, x ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < 2 * x
  | 0, h0 => by norm_num at h0; linarith
  | n + 1, hn => by
    by_cases hprev : x ≤ (2 : ℝ) ^ n
    · exact exists_pow_two_sandwich_aux hx n hprev
    · refine ⟨n + 1, hn, ?_⟩
      push_neg at hprev
      calc (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by ring
        _ < 2 * x := by linarith

private lemma exists_pow_two_sandwich {x : ℝ} (hx : 1 < x) :
    ∃ j : ℕ, x ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < 2 * x :=
  exists_pow_two_sandwich_aux hx (Nat.ceil x)
    ((Nat.le_ceil x).trans (nat_le_two_pow_real (Nat.ceil x)))

theorem prop_3_2_lat {d : ℕ} {B : Set (Td d)} (hBm : MeasurableSet B)
    (hB0 : 0 < volume.real B) (hBhalf : volume.real B ≤ 1 / 2)
    (s : Zd d → ℝ) (hs : s.support.Finite)
    (hs_pos : 0 < ∑' x : Zd d, (s x) ^ 2) :
    let norm1 := ∑' x : Zd d, |s x|
    let norm2sq := ∑' x : Zd d, (s x) ^ 2
    let m := norm1 ^ 2 / norm2sq
    let r := (1 : ℝ) / (4 * m * volume.real B)
    (1 / 8 : ℝ) * volume.real B * norm2sq * min 2 r ≤
      ∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
        phi_torus B p := by
  intro norm1 norm2sq m r
  have hnorm2_pos : 0 < norm2sq := hs_pos
  let F : Finset (Zd d) := hs.toFinset
  have hF : ∀ x ∉ F, s x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hs.mem_toFinset.mpr hne)
  let shat : Td d → ℂ := fun p => ∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p
  have hshat_cont : Continuous shat := by
    have heq : shat = fun p : Td d => ∑ x ∈ F, (s x : ℂ) * UnitAddTorus.mFourier (-x) p := by
      ext p
      exact tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])
    rw [heq]
    exact continuous_finsetSum F
      (fun x _ => continuous_const.mul (UnitAddTorus.mFourier (-x)).continuous)
  have hphi_cont : Continuous (phi_torus B) := phi_torus_continuous hBm
  have hnorm1_pos : 0 < norm1 := by
    by_contra hle
    push_neg at hle
    have hsum_eq : norm1 = ∑ x ∈ F, |s x| :=
      tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])
    have hall0 : ∀ x ∈ F, s x = 0 := by
      intro x hx
      have hnonneg : ∀ y ∈ F, 0 ≤ |s y| := fun y _ => abs_nonneg (s y)
      have hle_sum : |s x| ≤ ∑ y ∈ F, |s y| := Finset.single_le_sum hnonneg hx
      have habs0 : |s x| ≤ 0 := by linarith
      exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
    have hsq0 : norm2sq = 0 := by
      dsimp [norm2sq]
      rw [tsum_eq_sum (s := F) (fun x hx => by simp [hF x hx])]
      exact Finset.sum_eq_zero (fun x hx => by simp [hall0 x hx])
    linarith
  have hm_pos : 0 < m := div_pos (sq_pos_of_pos hnorm1_pos) hs_pos
  have hr_pos : 0 < r := div_pos one_pos (by positivity)
  have hshat_sq_le : ∀ p : Td d, ‖shat p‖ ^ 2 ≤ m * norm2sq := by
    intro p
    have h1 : ‖shat p‖ ≤ norm1 := norm_shat_le_norm1 s hs p
    have hsq : ‖shat p‖ ^ 2 ≤ norm1 ^ 2 := by nlinarith [norm_nonneg (shat p)]
    have hmn : m * norm2sq = norm1 ^ 2 := div_mul_cancel₀ (norm1 ^ 2) hs_pos.ne'
    linarith
  have hshat_int : (∫ p : Td d, ‖shat p‖ ^ 2) = norm2sq := parseval_shat_lat s hs
  have hscale_bound : ∀ j : ℕ,
      ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B) *
          (norm2sq - ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq)) ≤
        ∫ p : Td d, ‖shat p‖ ^ 2 * phi_torus B p := by
    intro j
    let ε : ℝ := (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B
    have hε_pos : 0 < ε := mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hB0
    let S : Set (Td d) := S_torus B ε
    have hS_meas : MeasurableSet S := (isClosed_le hphi_cont continuous_const).measurableSet
    have hfg_int : Integrable (fun p : Td d => ‖shat p‖ ^ 2 * phi_torus B p) volume :=
      continuous_integrable_td ((hshat_cont.norm.pow 2).mul hphi_cont)
    have hsq_int : Integrable (fun p : Td d => ‖shat p‖ ^ 2) volume :=
      continuous_integrable_td (hshat_cont.norm.pow 2)
    have h1 : ε * (∫ p in Sᶜ, ‖shat p‖ ^ 2) ≤ ∫ p : Td d, ‖shat p‖ ^ 2 * phi_torus B p := by
      calc ε * (∫ p in Sᶜ, ‖shat p‖ ^ 2)
          = ∫ p in Sᶜ, ε * ‖shat p‖ ^ 2 := (integral_const_mul ε _).symm
        _ ≤ ∫ p in Sᶜ, ‖shat p‖ ^ 2 * phi_torus B p := by
            refine setIntegral_mono_on (hsq_int.const_mul ε).integrableOn
              hfg_int.integrableOn hS_meas.compl ?_
            intro p hp
            have hp' : ¬ phi_torus B p ≤ ε := hp
            push_neg at hp'
            calc ε * ‖shat p‖ ^ 2
                = ‖shat p‖ ^ 2 * ε := mul_comm _ _
              _ ≤ ‖shat p‖ ^ 2 * phi_torus B p :=
                  mul_le_mul_of_nonneg_left hp'.le (sq_nonneg _)
        _ ≤ (∫ p in S, ‖shat p‖ ^ 2 * phi_torus B p) +
              (∫ p in Sᶜ, ‖shat p‖ ^ 2 * phi_torus B p) :=
            le_add_of_nonneg_left
              (setIntegral_nonneg hS_meas (fun p _ =>
                mul_nonneg (sq_nonneg _) (phi_torus_nonneg B p)))
        _ = ∫ p : Td d, ‖shat p‖ ^ 2 * phi_torus B p :=
            integral_add_compl hS_meas hfg_int
    have hsplit : (∫ p in S, ‖shat p‖ ^ 2) + (∫ p in Sᶜ, ‖shat p‖ ^ 2) = norm2sq :=
      (integral_add_compl hS_meas hsq_int).trans hshat_int
    have hS_int_le : (∫ p in S, ‖shat p‖ ^ 2) ≤
        ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq) := by
      calc (∫ p in S, ‖shat p‖ ^ 2)
          ≤ ∫ _ in S, (m * norm2sq) :=
            setIntegral_mono_on hsq_int.integrableOn
              (integrable_const _).integrableOn hS_meas (fun p _ => hshat_sq_le p)
        _ = volume.real S * (m * norm2sq) := by simp [setIntegral_const]
        _ ≤ ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq) :=
            mul_le_mul_of_nonneg_right (lemma_2_1_torus hBm hB0 hBhalf j)
              (mul_nonneg hm_pos.le hnorm2_pos.le)
    have hSc_ge : norm2sq - ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq) ≤
        ∫ p in Sᶜ, ‖shat p‖ ^ 2 := by linarith
    calc ε * (norm2sq - ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq))
        ≤ ε * (∫ p in Sᶜ, ‖shat p‖ ^ 2) := mul_le_mul_of_nonneg_left hSc_ge hε_pos.le
      _ ≤ ∫ p : Td d, ‖shat p‖ ^ 2 * phi_torus B p := h1
  by_cases hbig : 4 * m * volume.real B ≤ 1
  · have hj0 := hscale_bound 0
    have he0 : (2 : ℝ) ^ (-(↑(0 : ℕ) + 1 : ℤ)) * volume.real B =
        (1 / 2 : ℝ) * volume.real B := by norm_num
    have hc0 : (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * volume.real B = 2 * volume.real B := by norm_num
    rw [he0, hc0] at hj0
    have hhalf_sq : (1 / 2 : ℝ) * norm2sq ≤
        norm2sq - (2 * volume.real B) * (m * norm2sq) := by
      have h2mB : 2 * volume.real B * m ≤ 1 / 2 := by
        have hrew : 4 * m * volume.real B = 2 * (2 * volume.real B * m) := by ring
        linarith
      have hmul : (2 * volume.real B) * (m * norm2sq) ≤ (1 / 2 : ℝ) * norm2sq := by
        calc (2 * volume.real B) * (m * norm2sq)
            = (2 * volume.real B * m) * norm2sq := by ring
          _ ≤ (1 / 2 : ℝ) * norm2sq := mul_le_mul_of_nonneg_right h2mB hnorm2_pos.le
      linarith
    have hquarter : (1 / 4 : ℝ) * volume.real B * norm2sq ≤
        ((1 / 2 : ℝ) * volume.real B) *
          (norm2sq - (2 * volume.real B) * (m * norm2sq)) := by
      calc (1 / 4 : ℝ) * volume.real B * norm2sq
          = ((1 / 2 : ℝ) * volume.real B) * ((1 / 2 : ℝ) * norm2sq) := by ring
        _ ≤ ((1 / 2 : ℝ) * volume.real B) *
              (norm2sq - (2 * volume.real B) * (m * norm2sq)) :=
            mul_le_mul_of_nonneg_left hhalf_sq (by positivity)
    have hmin_le : min (2 : ℝ) r ≤ 2 := min_le_left _ _
    have htarget : (1 / 8 : ℝ) * volume.real B * norm2sq * min 2 r ≤
        (1 / 4 : ℝ) * volume.real B * norm2sq := by
      have hnn : 0 ≤ (1 / 8 : ℝ) * volume.real B * norm2sq :=
        mul_nonneg (by positivity) hnorm2_pos.le
      calc (1 / 8 : ℝ) * volume.real B * norm2sq * min 2 r
          ≤ (1 / 8 : ℝ) * volume.real B * norm2sq * 2 :=
            mul_le_mul_of_nonneg_left hmin_le hnn
        _ = (1 / 4 : ℝ) * volume.real B * norm2sq := by ring
    exact htarget.trans (hquarter.trans hj0)
  · push_neg at hbig
    obtain ⟨j, hj_low, hj_high⟩ := exists_pow_two_sandwich hbig
    have hr_lt_one : r < 1 := by
      dsimp [r]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hmin_eq : min (2 : ℝ) r = r := min_eq_right (by linarith)
    rw [hmin_eq]
    have hj_bound := hscale_bound j
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hcap : ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * m ≤ 1 / 2 := by
      have hexp : (2 : ℝ) ^ (1 - (j : ℤ)) = 2 / (2 : ℝ) ^ j := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, zpow_natCast]
      rw [hexp]
      have hmul : (2 / (2 : ℝ) ^ j * volume.real B) * m =
          (2 * m * volume.real B) / (2 : ℝ) ^ j := by ring
      rw [hmul, div_le_div_iff₀ hpow_pos (by norm_num : (0 : ℝ) < 2)]
      have h24 : (2 * m * volume.real B) * 2 = 4 * m * volume.real B := by ring
      linarith
    have hrem_ge : (1 / 2 : ℝ) * norm2sq ≤
        norm2sq - ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq) := by
      have hmul : ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq) ≤
          (1 / 2 : ℝ) * norm2sq := by
        calc ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq)
            = (((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * m) * norm2sq := by ring
          _ ≤ (1 / 2 : ℝ) * norm2sq := mul_le_mul_of_nonneg_right hcap hnorm2_pos.le
      linarith
    have heps_ge : (r / 4) * volume.real B ≤
        (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B := by
      have hexp : (2 : ℝ) ^ (-(↑j + 1 : ℤ)) = 1 / (2 * (2 : ℝ) ^ j) := by
        have hneg : (-(↑j + 1 : ℤ)) = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [hneg, zpow_neg, zpow_natCast, pow_succ']
        ring
      rw [hexp]
      refine mul_le_mul_of_nonneg_right ?_ hB0.le
      dsimp [r]
      have hdiv : 1 / (4 * m * volume.real B) / 4 =
          1 / (16 * m * volume.real B) := by ring
      rw [hdiv, div_le_div_iff₀ (by positivity) (by positivity)]
      have h216 : 2 * (4 * m * volume.real B) = (16 * m * volume.real B) / 2 := by ring
      linarith
    have hprod_le : ((r / 4) * volume.real B) * ((1 / 2 : ℝ) * norm2sq) ≤
        ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B) *
          (norm2sq - ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq)) :=
      mul_le_mul heps_ge hrem_ge (mul_nonneg (by norm_num) hnorm2_pos.le) (by positivity)
    calc (1 / 8 : ℝ) * volume.real B * norm2sq * r
        = ((r / 4) * volume.real B) * ((1 / 2 : ℝ) * norm2sq) := by ring
      _ ≤ ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real B) *
            (norm2sq - ((2 : ℝ) ^ (1 - (j : ℤ)) * volume.real B) * (m * norm2sq)) := hprod_le
      _ ≤ ∫ p : Td d, ‖shat p‖ ^ 2 * phi_torus B p := hj_bound

/-! ### 4. Theorem 1.5(a) -/

private lemma abs_max_zero_sub_le (u v : ℝ) :
    |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := by
  simp only [max_def]
  rcases le_total 0 (u - v) with huv | huv
  · rw [abs_of_nonneg huv]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [abs_of_nonpos huv]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

private lemma single_scale_V_lat_ge {d : ℕ} {A : Finset (Zd d)} {B : Set (Td d)}
    (hAne : A.Nonempty) (hBm : MeasurableSet B)
    (hB0 : 0 < volume.real B) (hBhalf : volume.real B ≤ 1 / 2) :
    let X := (A.card : ℝ) * volume.real B
    min (X / 4) (1 / 32) ≤ V_lat A B := by
  intro X
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hX_pos : 0 < X := mul_pos hA_pos hB0
  let s : Zd d → ℝ := fun x => if x ∈ A then 1 else 0
  have hs_fin : s.support.Finite := by
    refine A.finite_toSet.subset ?_
    intro x hx
    simp only [Function.mem_support, s] at hx
    exact Finset.mem_coe.mpr (by by_contra hnot; simp [hnot] at hx)
  have hnorm1 : (∑' x : Zd d, |s x|) = (A.card : ℝ) := by
    rw [tsum_eq_sum (s := A) (fun x hx => by simp [s, hx])]
    have h1 : ∑ x ∈ A, |s x| = ∑ _x ∈ A, (1 : ℝ) :=
      Finset.sum_congr rfl (fun x hx => by simp [s, hx])
    rw [h1]
    simp
  have hnorm2 : (∑' x : Zd d, (s x) ^ 2) = (A.card : ℝ) := by
    rw [tsum_eq_sum (s := A) (fun x hx => by simp [s, hx])]
    have h1 : ∑ x ∈ A, (s x) ^ 2 = ∑ _x ∈ A, (1 : ℝ) :=
      Finset.sum_congr rfl (fun x hx => by simp [s, hx])
    rw [h1]
    simp
  have hs_pos : 0 < ∑' x : Zd d, (s x) ^ 2 := by rw [hnorm2]; exact hA_pos
  have hprop := prop_3_2_lat hBm hB0 hBhalf s hs_fin hs_pos
  dsimp only at hprop
  rw [hnorm1, hnorm2] at hprop
  have hm_simp : (A.card : ℝ) ^ 2 / (A.card : ℝ) = (A.card : ℝ) := by
    rw [sq, mul_div_cancel_right₀ _ hA_pos.ne']
  rw [hm_simp] at hprop
  have hdiff_s : ∀ h : Zd d,
      (∑' x : Zd d, (s x - s (x - h)) ^ 2) = 2 * (phi_lat A h : ℝ) := by
    intro h
    let U : Finset (Zd d) := A ∪ A.image (fun y => y + h)
    have hmem_shift : ∀ x : Zd d, x - h ∈ A ↔ x ∈ A.image (fun y => y + h) := by
      intro x
      simp only [Finset.mem_image]
      constructor
      · intro hx
        exact ⟨x - h, hx, by abel⟩
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
    rw [tsum_eq_sum (s := U) (fun x hx => by
      simp only [U, Finset.mem_union] at hx
      push_neg at hx
      have hx2 : x - h ∉ A := fun h' => hx.2 ((hmem_shift x).mp h')
      simp [s, hx.1, hx2])]
    let D1 : Finset (Zd d) := A \ A.image (fun y => y + h)
    let D2 : Finset (Zd d) := A.image (fun y => y + h) \ A
    have hdisj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [D1, D2, Finset.mem_sdiff] at hx1 hx2
      exact hx2.2 hx1.1
    have hsub_U : D1 ∪ D2 ⊆ U := by
      intro x hx
      simp only [D1, D2, U, Finset.mem_union, Finset.mem_sdiff] at hx ⊢
      tauto
    have hzero_out : ∀ x ∈ U, x ∉ D1 ∪ D2 → (s x - s (x - h)) ^ 2 = 0 := by
      intro x _hx hnot
      simp only [D1, D2, Finset.mem_union, Finset.mem_sdiff] at hnot
      by_cases hxA : x ∈ A
      · have hxB : x ∈ A.image (fun y => y + h) := by tauto
        have hx2 : x - h ∈ A := (hmem_shift x).mpr hxB
        simp [s, hxA, hx2]
      · have hxB : x ∉ A.image (fun y => y + h) := by tauto
        have hx2 : x - h ∉ A := fun h' => hxB ((hmem_shift x).mp h')
        simp [s, hxA, hx2]
    rw [← Finset.sum_subset hsub_U hzero_out, Finset.sum_union hdisj]
    have hD1 : ∑ x ∈ D1, (s x - s (x - h)) ^ 2 = (D1.card : ℝ) := by
      have hc : ∑ x ∈ D1, (s x - s (x - h)) ^ 2 = ∑ _x ∈ D1, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [D1, Finset.mem_sdiff] at hx
        have hx2 : x - h ∉ A := fun h' => hx.2 ((hmem_shift x).mp h')
        simp [s, hx.1, hx2]
      rw [hc]
      simp
    have hD2 : ∑ x ∈ D2, (s x - s (x - h)) ^ 2 = (D2.card : ℝ) := by
      have hc : ∑ x ∈ D2, (s x - s (x - h)) ^ 2 = ∑ _x ∈ D2, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [D2, Finset.mem_sdiff] at hx
        have hx2 : x - h ∈ A := (hmem_shift x).mpr hx.1
        simp [s, hx.2, hx2]
      rw [hc]
      simp
    rw [hD1, hD2]
    have hD2_card : D2.card = D1.card := by
      have hcard_img : (A.image (fun y => y + h)).card = A.card :=
        Finset.card_image_of_injective A (add_left_injective h)
      have hs1 := Finset.card_sdiff_add_card_inter A (A.image (fun y => y + h))
      have hs2 := Finset.card_sdiff_add_card_inter (A.image (fun y => y + h)) A
      rw [Finset.inter_comm (A.image (fun y => y + h)) A, hcard_img] at hs2
      dsimp [D1, D2]
      omega
    rw [hD2_card]
    dsimp [D1, phi_lat]
    ring
  have h31 := (lemma_3_1_s_lat hBm s hs_fin).2
  simp_rw [hdiff_s] at h31
  have hpull : (∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 * (2 * (phi_lat A h : ℝ))) =
      2 * V_lat A B := by
    have hfun : (fun h : Zd d => ‖hatInd_torus B h‖ ^ 2 * (2 * (phi_lat A h : ℝ))) =
        fun h : Zd d => 2 * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by
      ext h
      ring
    rw [hfun, tsum_mul_left, (V_lat_eq_tsum A hBm).2]
  rw [hpull] at h31
  have hV_eq : V_lat A B =
      ∫ p : Td d, ‖∑' x : Zd d, (s x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
        phi_torus B p := by linarith
  rw [hV_eq]
  refine le_trans ?_ hprop
  have hr_eq : (1 : ℝ) / (4 * (A.card : ℝ) * volume.real B) = 1 / (4 * X) := by
    dsimp [X]
    ring
  rw [hr_eq]
  have hprod_X : (1 / 8 : ℝ) * volume.real B * (A.card : ℝ) = X / 8 := by
    dsimp [X]
    ring
  rw [hprod_X]
  by_cases hcmp : (2 : ℝ) ≤ 1 / (4 * X)
  · rw [min_eq_left hcmp]
    have hmin_le : min (X / 4) (1 / 32) ≤ X / 4 := min_le_left _ _
    linarith
  · push_neg at hcmp
    rw [min_eq_right hcmp.le]
    have hcancel : (X / 8) * (1 / (4 * X)) = 1 / 32 := by
      field_simp [hX_pos.ne']
      try ring
    rw [hcancel]
    exact min_le_right _ _

private lemma multiscale_V_lat_ge {d : ℕ} {A : Finset (Zd d)} {B : Set (Td d)}
    (hAne : A.Nonempty) (hBm : MeasurableSet B)
    (hB0 : 0 < volume.real B) (hBhalf : volume.real B ≤ 1 / 2)
    (hX16 : 16 ≤ (A.card : ℝ) * volume.real B) :
    ((1 : ℝ) / (256 * 512 * 48)) * Real.log (2 + (A.card : ℝ) * volume.real B) ≤
      V_lat A B := by
  let M : ℝ := (A.card : ℝ)
  let X : ℝ := M * volume.real B
  change 16 ≤ X at hX16
  have hX_pos : 0 < X := by linarith
  have hM_ge : 32 ≤ M := by
    have h1 : 16 ≤ M * (1 / 2) :=
      hX16.trans (mul_le_mul_of_nonneg_left hBhalf (Nat.cast_nonneg _))
    linarith
  have hM_pos : 0 < M := by linarith
  have hlog_pos : 0 < Real.logb 2 X :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hlog_le : Real.log (2 + X) ≤ Real.logb 2 X := log_two_add_le_logb_two hX16
  have hlog2_pos : 0 ≤ Real.log (2 + X) :=
    Real.log_nonneg (by linarith)
  let N : ℕ := Nat.ceil (Real.logb 2 X / 2)
  have hN_pos : 1 ≤ N := Nat.one_le_ceil_iff.mpr (by positivity)
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ge : Real.logb 2 X / 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ Real.logb 2 X / 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  let ε : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * M
  have hε_pos : ∀ j : ℕ, 0 < ε j := fun j =>
    mul_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hM_pos
  have hfin : ∀ j : ℕ, (S_lat A (ε j)).Finite := fun j => (lemma_2_1_lat hAne j).1
  let F : ℕ → Finset (Zd d) := fun j => (hfin j).toFinset
  let σ : ℕ → ℝ := fun j => ((S_lat A (ε j)).ncard : ℝ)
  have hσ_eq_card : ∀ j : ℕ, σ j = ((F j).card : ℝ) := fun j => by
    dsimp [σ, F]
    rw [Set.ncard_eq_toFinset_card _ (hfin j)]
  have h0_mem : ∀ j : ℕ, (0 : Zd d) ∈ F j := by
    intro j
    rw [(hfin j).mem_toFinset]
    change (phi_lat A 0 : ℝ) ≤ ε j
    rw [phi_lat_zero, Nat.cast_zero]
    exact (hε_pos j).le
  have hσ_pos : ∀ j : ℕ, 0 < σ j := by
    intro j
    rw [hσ_eq_card j]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0_mem j⟩)
  have hF_anti : ∀ j : ℕ, F (j + 1) ⊆ F j := by
    intro j x hx
    rw [(hfin (j + 1)).mem_toFinset] at hx
    rw [(hfin j).mem_toFinset]
    change (phi_lat A x : ℝ) ≤ ε (j + 1) at hx
    change (phi_lat A x : ℝ) ≤ ε j
    have heps_le : ε (j + 1) ≤ ε j := by
      have hstep : ε (j + 1) = ε j / 2 := dyadic_eps_succ M j
      linarith [hε_pos j]
    exact hx.trans heps_le
  have hσ_anti : ∀ j : ℕ, σ (j + 1) ≤ σ j := by
    intro j
    rw [hσ_eq_card (j + 1), hσ_eq_card j]
    exact Nat.cast_le.mpr (Finset.card_le_card (hF_anti j))
  have hσ_anti_le : ∀ {i k : ℕ}, i ≤ k → σ k ≤ σ i := by
    intro i k hik
    induction hik with
    | refl => exact le_rfl
    | @step m _ ih => exact (hσ_anti m).trans ih
  by_cases hcase : σ N * volume.real B ≤ 1 / 2
  · have hV_tsum := (V_lat_eq_tsum A hBm).2
    have hsumB := hasSum_sq_hatInd_torus hBm
    let g_in : Zd d → ℝ := fun h => if h ∈ F N then ‖hatInd_torus B h‖ ^ 2 else 0
    have hg_in_sum : Summable g_in :=
      summable_of_ne_finset_zero (s := F N) (fun _ hh => if_neg hh)
    have hg_in_tsum : (∑' h : Zd d, g_in h) = ∑ h ∈ F N, ‖hatInd_torus B h‖ ^ 2 := by
      rw [tsum_eq_sum (s := F N) (fun _ hh => if_neg hh)]
      exact Finset.sum_congr rfl (fun _ hh => if_pos hh)
    have hg_in_le : ∑ h ∈ F N, ‖hatInd_torus B h‖ ^ 2 ≤ (1 / 2 : ℝ) * volume.real B := by
      calc ∑ h ∈ F N, ‖hatInd_torus B h‖ ^ 2
          ≤ ∑ _h ∈ F N, (volume.real B) ^ 2 := by
            refine Finset.sum_le_sum fun h _ => ?_
            have hn := norm_hatInd_torus_le B h
            nlinarith [norm_nonneg (hatInd_torus B h)]
        _ = ((F N).card : ℝ) * (volume.real B) ^ 2 := by simp
        _ = (σ N * volume.real B) * volume.real B := by rw [← hσ_eq_card N]; ring
        _ ≤ (1 / 2 : ℝ) * volume.real B := mul_le_mul_of_nonneg_right hcase hB0.le
    have htail_le :
        ε N * ((1 / 2 : ℝ) * volume.real B) ≤ V_lat A B := by
      rw [hV_tsum]
      have hpt : ∀ h : Zd d,
          ε N * (‖hatInd_torus B h‖ ^ 2 - g_in h) ≤
            ‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ) := by
        intro h
        by_cases hh : h ∈ F N
        · simp only [g_in, hh, ↓reduceIte, sub_self, mul_zero]
          positivity
        · simp only [g_in, hh, ↓reduceIte, sub_zero]
          have hnot : h ∉ S_lat A (ε N) := fun h' => hh ((hfin N).mem_toFinset.mpr h')
          change ¬ (phi_lat A h : ℝ) ≤ ε N at hnot
          push_neg at hnot
          calc ε N * ‖hatInd_torus B h‖ ^ 2
              = ‖hatInd_torus B h‖ ^ 2 * ε N := mul_comm _ _
            _ ≤ ‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ) :=
                mul_le_mul_of_nonneg_left hnot.le (sq_nonneg _)
      have hsub_sum : Summable (fun h : Zd d => ε N * (‖hatInd_torus B h‖ ^ 2 - g_in h)) :=
        (hsumB.summable.sub hg_in_sum).mul_left (ε N)
      have htsum_le := Summable.tsum_le_tsum hpt hsub_sum (V_lat_eq_tsum A hBm).1
      rw [tsum_mul_left, hsumB.summable.tsum_sub hg_in_sum, hsumB.tsum_eq, hg_in_tsum] at htsum_le
      have hrem : (1 / 2 : ℝ) * volume.real B ≤
          volume.real B - ∑ h ∈ F N, ‖hatInd_torus B h‖ ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left hrem (hε_pos N).le).trans htsum_le
    have h2N_le : (2 : ℝ) ^ (N : ℤ) ≤ 2 * X ^ ((1 : ℝ) / 2) := by
      calc (2 : ℝ) ^ (N : ℤ)
          = (2 : ℝ) ^ ((N : ℤ) : ℝ) := (Real.rpow_intCast 2 (N : ℤ)).symm
        _ = (2 : ℝ) ^ (N : ℝ) := by norm_cast
        _ ≤ (2 : ℝ) ^ (Real.logb 2 X / 2 + 1) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hN_le
        _ = (2 : ℝ) ^ (Real.logb 2 X * ((1 : ℝ) / 2)) * (2 : ℝ) ^ (1 : ℝ) := by
            rw [show Real.logb 2 X / 2 + 1 = Real.logb 2 X * ((1 : ℝ) / 2) + 1 by ring,
              Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = ((2 : ℝ) ^ (Real.logb 2 X)) ^ ((1 : ℝ) / 2) * 2 := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
        _ = 2 * X ^ ((1 : ℝ) / 2) := by
            rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hX_pos,
              mul_comm]
    have hsqrt_pos : 0 < X ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hX_pos _
    have hX_split : X = X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := by
      conv_lhs =>
        rw [← Real.rpow_one X, show (1 : ℝ) = (1 : ℝ) / 2 + (1 : ℝ) / 2 by norm_num,
          Real.rpow_add hX_pos]
    have heps_X : ε N * ((1 / 2 : ℝ) * volume.real B) =
        (1 / 4 : ℝ) * ((2 : ℝ) ^ (N : ℤ))⁻¹ * X := by
      dsimp [ε, X]
      have hexp : (-(↑N + 1 : ℤ)) = -(N : ℤ) - 1 := by ring
      rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_one]
      ring
    have hinv_ge : (2 * X ^ ((1 : ℝ) / 2))⁻¹ ≤ ((2 : ℝ) ^ (N : ℤ))⁻¹ :=
      inv_anti₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _) h2N_le
    have hlow1 : (1 / 8 : ℝ) * X ^ ((1 : ℝ) / 2) ≤ ε N * ((1 / 2 : ℝ) * volume.real B) := by
      have h2sqrt_ne : (2 * X ^ ((1 : ℝ) / 2)) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hsqrt_pos)
      rw [heps_X]
      calc (1 / 8 : ℝ) * X ^ ((1 : ℝ) / 2)
          = (1 / 4 : ℝ) * ((2 * X ^ ((1 : ℝ) / 2))⁻¹ *
              (2 * X ^ ((1 : ℝ) / 2))) * ((1 / 2 : ℝ) * X ^ ((1 : ℝ) / 2)) := by
            rw [inv_mul_cancel₀ h2sqrt_ne]
            ring
        _ = (1 / 4 : ℝ) * (2 * X ^ ((1 : ℝ) / 2))⁻¹ *
              (X ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2)) := by ring
        _ = (1 / 4 : ℝ) * (2 * X ^ ((1 : ℝ) / 2))⁻¹ * X :=
            congr_arg (fun t => (1 / 4 : ℝ) * (2 * X ^ ((1 : ℝ) / 2))⁻¹ * t) hX_split.symm
        _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ (N : ℤ))⁻¹ * X := by
            have h1 : (1 / 4 : ℝ) * (2 * X ^ ((1 : ℝ) / 2))⁻¹ ≤
                (1 / 4 : ℝ) * ((2 : ℝ) ^ (N : ℤ))⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_ge (by norm_num)
            exact mul_le_mul_of_nonneg_right h1 hX_pos.le
    have hrpow : Real.logb 2 X / 4 ≤ X ^ ((1 : ℝ) / 2) := by
      simpa only [Nat.cast_one, mul_one] using rpow_ge_logb_div (D := 1) le_rfl hX16
    calc ((1 : ℝ) / (256 * 512 * 48)) * Real.log (2 + X)
        ≤ (1 / 32 : ℝ) * Real.logb 2 X := by linarith
      _ ≤ (1 / 8 : ℝ) * X ^ ((1 : ℝ) / 2) := by linarith
      _ ≤ V_lat A B := hlow1.trans htail_le
  · push_neg at hcase
    let s : ℕ → Zd d → ℝ := fun j x => max 0 (1 - (phi_lat A x : ℝ) / ε j)
    have hs_nonneg : ∀ j x, 0 ≤ s j x := fun j x => le_max_left 0 _
    have hs_le_one : ∀ j x, s j x ≤ 1 := by
      intro j x
      dsimp [s]
      refine max_le zero_le_one ?_
      have hdiv : 0 ≤ (phi_lat A x : ℝ) / ε j := div_nonneg (Nat.cast_nonneg _) (hε_pos j).le
      linarith
    have hs_zero_out : ∀ j : ℕ, ∀ x ∉ F j, s j x = 0 := by
      intro j x hx
      have hnot : x ∉ S_lat A (ε j) := fun h' => hx ((hfin j).mem_toFinset.mpr h')
      change ¬ (phi_lat A x : ℝ) ≤ ε j at hnot
      push_neg at hnot
      have hdiv : 1 < (phi_lat A x : ℝ) / ε j := (one_lt_div (hε_pos j)).mpr hnot
      dsimp [s]
      exact max_eq_left (by linarith)
    have hs_fin : ∀ j : ℕ, (s j).support.Finite := by
      intro j
      refine (F j).finite_toSet.subset ?_
      intro x hx
      by_contra hxF
      exact hx (hs_zero_out j x hxF)
    have hnorm1_le : ∀ j : ℕ, (∑' x : Zd d, |s j x|) ≤ σ j := by
      intro j
      rw [tsum_eq_sum (s := F j) (fun x hx => by simp [hs_zero_out j x hx]), hσ_eq_card j]
      calc ∑ x ∈ F j, |s j x|
          ≤ ∑ _x ∈ F j, (1 : ℝ) := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_of_nonneg (hs_nonneg j x)]
            exact hs_le_one j x
        _ = ((F j).card : ℝ) := by simp
    have hnorm2_ge : ∀ j : ℕ, (1 / 4 : ℝ) * σ (j + 1) ≤ ∑' x : Zd d, (s j x) ^ 2 := by
      intro j
      rw [tsum_eq_sum (s := F j) (fun x hx => by simp [hs_zero_out j x hx]), hσ_eq_card (j + 1)]
      calc (1 / 4 : ℝ) * ((F (j + 1)).card : ℝ)
          = ∑ _x ∈ F (j + 1), (1 / 4 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ x ∈ F (j + 1), (s j x) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx' : x ∈ S_lat A (ε (j + 1)) := (hfin (j + 1)).mem_toFinset.mp hx
            change (phi_lat A x : ℝ) ≤ ε (j + 1) at hx'
            have heps_half : ε (j + 1) = ε j / 2 := dyadic_eps_succ M j
            rw [heps_half] at hx'
            have hdiv : (phi_lat A x : ℝ) / ε j ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (hε_pos j) (by norm_num : (0 : ℝ) < 2)]
              linarith
            have hval : 1 / 2 ≤ s j x := le_trans (by linarith) (le_max_right 0 _)
            nlinarith
        _ ≤ ∑ x ∈ F j, (s j x) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (hF_anti j) (fun _ _ _ => sq_nonneg _)
    have hs_pos : ∀ j : ℕ, 0 < ∑' x : Zd d, (s j x) ^ 2 := fun j =>
      lt_of_lt_of_le (mul_pos (by norm_num) (hσ_pos (j + 1))) (hnorm2_ge j)
    have hσ_le_six_eps : ∀ j ∈ Finset.range N, σ j ≤ 6 * ε j := by
      intro j hj
      have hj_lt : (j : ℝ) < Real.logb 2 X / 2 := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      have h2j_le_M : (2 : ℝ) ^ (j : ℤ) ≤ M := by
        calc (2 : ℝ) ^ (j : ℤ)
            = (2 : ℝ) ^ (j : ℝ) := by rw [← Real.rpow_intCast]; norm_cast
          _ ≤ (2 : ℝ) ^ (Real.logb 2 X) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith)
          _ = X := Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hX_pos
          _ = M * volume.real B := rfl
          _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hBhalf hM_pos.le
          _ ≤ M := by linarith
      have h1_le : 1 ≤ (2 : ℝ) ^ (-(j : ℤ)) * M := by
        calc (1 : ℝ)
            = (2 : ℝ) ^ (-(j : ℤ)) * (2 : ℝ) ^ (j : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), neg_add_cancel, zpow_zero]
          _ ≤ (2 : ℝ) ^ (-(j : ℤ)) * M :=
              mul_le_mul_of_nonneg_left h2j_le_M (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le
      have hlat := (lemma_2_1_lat hAne j).2
      change σ j ≤ 1 + (2 : ℝ) ^ (1 - (j : ℤ)) * M at hlat
      have hcap_eq : (2 : ℝ) ^ (1 - (j : ℤ)) * M = 2 * ((2 : ℝ) ^ (-(j : ℤ)) * M) := by
        have hexp : (1 - (j : ℤ)) = 1 + -(j : ℤ) := by ring
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      have heps_eq : ε j = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(j : ℤ)) * M) := by
        dsimp [ε]
        have hexp : (-(↑j + 1 : ℤ)) = -(j : ℤ) - 1 := by ring
        rw [hexp, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
        ring
      linarith
    have hdiff_bound : ∀ j ∈ Finset.range N, ∀ h : Zd d,
        (∑' x : Zd d, (s j x - s j (x - h)) ^ 2) ≤
          12 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) := by
      intro j hj h
      let U : Finset (Zd d) := F j ∪ (F j).image (fun y => y + h)
      have hU_card : (U.card : ℝ) ≤ 2 * σ j := by
        have hc : U.card ≤ (F j).card + (F j).card :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
        rw [hσ_eq_card j]
        have hcr : (U.card : ℝ) ≤ ((F j).card : ℝ) + ((F j).card : ℝ) := by exact_mod_cast hc
        linarith
      rw [tsum_eq_sum (s := U) (fun x hx => by
        simp only [U, Finset.mem_union, Finset.mem_image] at hx
        push_neg at hx
        have hx2 : x - h ∉ F j := fun h' => hx.2 (x - h) h' (by abel)
        simp [hs_zero_out j x hx.1, hs_zero_out j (x - h) hx2])]
      have hpt : ∀ x : Zd d,
          (s j x - s j (x - h)) ^ 2 ≤ (1 / ε j) * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) := by
        intro x
        have habs1 : |s j x - s j (x - h)| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hs_nonneg j x, hs_le_one j x,
            hs_nonneg j (x - h), hs_le_one j (x - h)]
        have hphi_diff : |(phi_lat A (x - h) : ℝ) - (phi_lat A x : ℝ)| ≤ (phi_lat A h : ℝ) := by
          have h1 : phi_lat A (x - h) ≤ phi_lat A x + phi_lat A h := by
            have heq : x - h = x + -h := by abel
            rw [heq, ← phi_lat_neg A h]
            exact phi_lat_subadd A x (-h)
          have h2 : phi_lat A x ≤ phi_lat A (x - h) + phi_lat A h := by
            have heq : x = (x - h) + h := by abel
            conv_lhs => rw [heq]
            exact phi_lat_subadd A (x - h) h
          have h1r : (phi_lat A (x - h) : ℝ) ≤ (phi_lat A x : ℝ) + (phi_lat A h : ℝ) := by
            exact_mod_cast h1
          have h2r : (phi_lat A x : ℝ) ≤ (phi_lat A (x - h) : ℝ) + (phi_lat A h : ℝ) := by
            exact_mod_cast h2
          rw [abs_le]
          constructor <;> linarith
        have habs2 : |s j x - s j (x - h)| ≤ (phi_lat A h : ℝ) / ε j := by
          calc |s j x - s j (x - h)|
              ≤ |(1 - (phi_lat A x : ℝ) / ε j) - (1 - (phi_lat A (x - h) : ℝ) / ε j)| :=
                abs_max_zero_sub_le _ _
            _ = |((phi_lat A (x - h) : ℝ) - (phi_lat A x : ℝ)) / ε j| := by
                congr 1; ring
            _ = |(phi_lat A (x - h) : ℝ) - (phi_lat A x : ℝ)| / ε j := by
                rw [abs_div, abs_of_pos (hε_pos j)]
            _ ≤ (phi_lat A h : ℝ) / ε j :=
                div_le_div_of_nonneg_right hphi_diff (hε_pos j).le
        by_cases hcmp : ε j ≤ (phi_lat A h : ℝ) ^ 2 / ε j
        · rw [min_eq_left hcmp, one_div_mul_cancel (hε_pos j).ne']
          nlinarith [abs_nonneg (s j x - s j (x - h)), sq_abs (s j x - s j (x - h))]
        · push_neg at hcmp
          rw [min_eq_right hcmp.le]
          have hsq : (s j x - s j (x - h)) ^ 2 ≤ ((phi_lat A h : ℝ) / ε j) ^ 2 := by
            nlinarith [abs_nonneg (s j x - s j (x - h)), sq_abs (s j x - s j (x - h))]
          have hrew : (1 / ε j) * ((phi_lat A h : ℝ) ^ 2 / ε j) =
              ((phi_lat A h : ℝ) / ε j) ^ 2 := by ring
          linarith
      calc ∑ x ∈ U, (s j x - s j (x - h)) ^ 2
          ≤ ∑ _x ∈ U, (1 / ε j) * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) :=
            Finset.sum_le_sum (fun x _ => hpt x)
        _ = (U.card : ℝ) * ((1 / ε j) * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j)) := by simp
        _ = ((U.card : ℝ) / ε j) * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) := by ring
        _ ≤ 12 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) := by
            have hmin_nn : 0 ≤ min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) :=
              le_min (hε_pos j).le (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ hmin_nn
            rw [div_le_iff₀ (hε_pos j)]
            linarith [hU_card, hσ_le_six_eps j hj]
    let I : ℕ → ℝ := fun j =>
      ∫ p : Td d, ‖∑' x : Zd d, (s j x : ℂ) * UnitAddTorus.mFourier (-x) p‖ ^ 2 *
        phi_torus B p
    have hsum_I_le : ∑ j ∈ Finset.range N, I j ≤ 24 * V_lat A B := by
      have h2_sum : 2 * ∑ j ∈ Finset.range N, I j ≤ 48 * V_lat A B := by
        rw [Finset.mul_sum]
        have hterm31 : ∀ j ∈ Finset.range N,
            2 * I j =
              ∑' h : Zd d, ‖hatInd_torus B h‖ ^ 2 *
                ∑' x : Zd d, (s j x - s j (x - h)) ^ 2 :=
          fun j _ => (lemma_3_1_s_lat hBm (s j) (hs_fin j)).2.symm
        rw [Finset.sum_congr rfl hterm31,
          ← Summable.tsum_finsetSum (fun j _ => (lemma_3_1_s_lat hBm (s j) (hs_fin j)).1)]
        have hpt : ∀ h : Zd d,
            (∑ j ∈ Finset.range N,
                ‖hatInd_torus B h‖ ^ 2 * ∑' x : Zd d, (s j x - s j (x - h)) ^ 2) ≤
              48 * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by
          intro h
          rw [← Finset.mul_sum]
          have hdyadic :
              ∑ j ∈ Finset.range N, ∑' x : Zd d, (s j x - s j (x - h)) ^ 2 ≤
                48 * (phi_lat A h : ℝ) := by
            calc ∑ j ∈ Finset.range N, ∑' x : Zd d, (s j x - s j (x - h)) ^ 2
                ≤ ∑ j ∈ Finset.range N, 12 * min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) :=
                  Finset.sum_le_sum (fun j hj => hdiff_bound j hj h)
              _ = 12 * ∑ j ∈ Finset.range N, min (ε j) ((phi_lat A h : ℝ) ^ 2 / ε j) :=
                  (Finset.mul_sum _ _ _).symm
              _ ≤ 12 * (4 * (phi_lat A h : ℝ)) :=
                  mul_le_mul_of_nonneg_left
                    (dyadic_min_sum_le hM_pos (Nat.cast_nonneg _) N) (by norm_num)
              _ = 48 * (phi_lat A h : ℝ) := by ring
          calc ‖hatInd_torus B h‖ ^ 2 *
                ∑ j ∈ Finset.range N, ∑' x : Zd d, (s j x - s j (x - h)) ^ 2
              ≤ ‖hatInd_torus B h‖ ^ 2 * (48 * (phi_lat A h : ℝ)) :=
                mul_le_mul_of_nonneg_left hdyadic (sq_nonneg _)
            _ = 48 * (‖hatInd_torus B h‖ ^ 2 * (phi_lat A h : ℝ)) := by ring
        have hsum_lhs : Summable (fun h : Zd d =>
            ∑ j ∈ Finset.range N,
              ‖hatInd_torus B h‖ ^ 2 * ∑' x : Zd d, (s j x - s j (x - h)) ^ 2) :=
          summable_sum (fun j _ => (lemma_3_1_s_lat hBm (s j) (hs_fin j)).1)
        have htsum_le := Summable.tsum_le_tsum hpt hsum_lhs
          ((V_lat_eq_tsum A hBm).1.mul_left 48)
        rwa [tsum_mul_left, ← (V_lat_eq_tsum A hBm).2] at htsum_le
      linarith
    have hI_ge : ∀ j ∈ Finset.range N,
        (1 / 512 : ℝ) * (σ j / σ (j + 1)) ^ (-2 : ℝ) ≤ I j := by
      intro j hj
      have hj_le_N : j + 1 ≤ N := Finset.mem_range.mp hj
      have hprop := prop_3_2_lat hBm hB0 hBhalf (s j) (hs_fin j) (hs_pos j)
      dsimp only at hprop
      let n1 := ∑' x : Zd d, |s j x|
      let n2 := ∑' x : Zd d, (s j x) ^ 2
      let mj := n1 ^ 2 / n2
      let rj := (1 : ℝ) / (4 * mj * volume.real B)
      change (1 / 8 : ℝ) * volume.real B * n2 * min 2 rj ≤ I j at hprop
      have hn2_pos : 0 < n2 := hs_pos j
      have hn1_pos : 0 < n1 := by
        by_contra hle
        push_neg at hle
        have h0 : ∀ x ∈ F j, s j x = 0 := by
          intro x hx
          have heq : n1 = ∑ y ∈ F j, |s j y| :=
            tsum_eq_sum (s := F j) (fun y hy => by simp [hs_zero_out j y hy])
          have hle_sum : |s j x| ≤ ∑ y ∈ F j, |s j y| :=
            Finset.single_le_sum (fun y _ => abs_nonneg (s j y)) hx
          have habs0 : |s j x| ≤ 0 := by linarith
          exact abs_eq_zero.mp (le_antisymm habs0 (abs_nonneg _))
        have hn2_0 : n2 = 0 := by
          dsimp [n2]
          rw [tsum_eq_sum (s := F j) (fun y hy => by simp [hs_zero_out j y hy])]
          exact Finset.sum_eq_zero (fun y hy => by simp [h0 y hy])
        linarith
      have hratio_ge_one : 1 ≤ σ j / σ (j + 1) :=
        (one_le_div (hσ_pos (j + 1))).mpr (hσ_anti j)
      have hrpow_eq : (σ j / σ (j + 1)) ^ (-2 : ℝ) = (σ (j + 1) / σ j) ^ (2 : ℕ) := by
        rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, ← inv_pow, inv_div]
      refine le_trans ?_ hprop
      by_cases hcmp : (2 : ℝ) ≤ rj
      · rw [min_eq_left hcmp]
        have hσ_next_vol : 1 / 2 ≤ σ (j + 1) * volume.real B := by
          calc (1 / 2 : ℝ)
              ≤ σ N * volume.real B := hcase.le
            _ ≤ σ (j + 1) * volume.real B :=
                mul_le_mul_of_nonneg_right (hσ_anti_le hj_le_N) hB0.le
        have hbranch1 : (1 / 32 : ℝ) ≤ (1 / 8 : ℝ) * volume.real B * n2 * 2 := by
          calc (1 / 32 : ℝ)
              = (1 / 16 : ℝ) * (1 / 2 : ℝ) := by norm_num
            _ ≤ (1 / 16 : ℝ) * (σ (j + 1) * volume.real B) :=
                mul_le_mul_of_nonneg_left hσ_next_vol (by norm_num)
            _ = ((1 / 4 : ℝ) * volume.real B) * ((1 / 4 : ℝ) * σ (j + 1)) := by ring
            _ ≤ ((1 / 4 : ℝ) * volume.real B) * n2 :=
                mul_le_mul_of_nonneg_left (hnorm2_ge j) (by positivity)
            _ = (1 / 8 : ℝ) * volume.real B * n2 * 2 := by ring
        have hrpow_le_one : (σ j / σ (j + 1)) ^ (-2 : ℝ) ≤ 1 := by
          rw [hrpow_eq, sq]
          have hle1 : σ (j + 1) / σ j ≤ 1 := (div_le_one (hσ_pos j)).mpr (hσ_anti j)
          have hnn : 0 ≤ σ (j + 1) / σ j := by positivity
          calc (σ (j + 1) / σ j) * (σ (j + 1) / σ j)
              ≤ 1 * 1 := mul_le_mul hle1 hle1 hnn zero_le_one
            _ = 1 := mul_one 1
        linarith
      · push_neg at hcmp
        rw [min_eq_right hcmp.le]
        have hsimp : (1 / 8 : ℝ) * volume.real B * n2 * rj = (1 / 32 : ℝ) * (n2 / n1) ^ 2 := by
          dsimp [rj, mj]
          field_simp [hB0.ne', hn2_pos.ne', hn1_pos.ne']
          try ring
        rw [hsimp, hrpow_eq]
        have hquo : (1 / 4 : ℝ) * (σ (j + 1) / σ j) ≤ n2 / n1 := by
          have h1 : (1 / 4 : ℝ) * σ (j + 1) ≤ n2 := hnorm2_ge j
          have h2 : n1 ≤ σ j := hnorm1_le j
          rw [show (1 / 4 : ℝ) * (σ (j + 1) / σ j) = ((1 / 4 : ℝ) * σ (j + 1)) / σ j by ring,
            div_le_div_iff₀ (hσ_pos j) hn1_pos]
          exact mul_le_mul h1 h2 hn1_pos.le hn2_pos.le
        have hnn : 0 ≤ (1 / 4 : ℝ) * (σ (j + 1) / σ j) := by positivity
        have hsq : ((1 / 4 : ℝ) * (σ (j + 1) / σ j)) ^ 2 ≤ (n2 / n1) ^ 2 := by
          rw [sq, sq]
          exact mul_le_mul hquo hquo hnn (hnn.trans hquo)
        calc (1 / 512 : ℝ) * (σ (j + 1) / σ j) ^ (2 : ℕ)
            = (1 / 32 : ℝ) * (((1 / 4 : ℝ) * (σ (j + 1) / σ j)) ^ 2) := by ring
          _ ≤ (1 / 32 : ℝ) * (n2 / n1) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by norm_num)
    have hamgm := am_gm_ratio_sum hσ_pos hN_pos (by norm_num : (0 : ℝ) < 2)
    have hsum_I_ge :
        (1 / 512 : ℝ) * ((N : ℝ) * (σ N / σ 0) ^ ((2 : ℝ) / (N : ℝ))) ≤
          ∑ j ∈ Finset.range N, I j := by
      calc (1 / 512 : ℝ) * ((N : ℝ) * (σ N / σ 0) ^ ((2 : ℝ) / (N : ℝ)))
          ≤ (1 / 512 : ℝ) * ∑ j ∈ Finset.range N, (σ j / σ (j + 1)) ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left hamgm (by norm_num)
        _ = ∑ j ∈ Finset.range N, (1 / 512 : ℝ) * (σ j / σ (j + 1)) ^ (-2 : ℝ) :=
            Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.range N, I j := Finset.sum_le_sum hI_ge
    have hσ0_le : σ 0 ≤ 3 * M := by
      have h0 := (lemma_2_1_lat hAne 0).2
      change σ 0 ≤ 1 + (2 : ℝ) ^ (1 - ((0 : ℕ) : ℤ)) * M at h0
      norm_num at h0
      linarith
    have hratio_low : X ^ (-2 : ℝ) ≤ σ N / σ 0 := by
      have h1 : 1 / (6 * X) ≤ σ N / σ 0 := by
        rw [div_le_div_iff₀ (by positivity) (hσ_pos 0)]
        calc 1 * σ 0
            ≤ 3 * M := by linarith
          _ = 6 * (M * (1 / 2 : ℝ)) := by ring
          _ ≤ 6 * (M * (σ N * volume.real B)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hcase.le hM_pos.le) (by norm_num)
          _ = σ N * (6 * X) := by dsimp [X]; ring
      have h2 : X ^ (-2 : ℝ) ≤ 1 / (6 * X) := by
        rw [Real.rpow_neg hX_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
        refine inv_anti₀ (by positivity) ?_
        calc 6 * X ≤ X * X := mul_le_mul_of_nonneg_right (by linarith) hX_pos.le
          _ = X ^ (2 : ℕ) := (sq X).symm
      exact h2.trans h1
    have hrpow_256 : (1 / 256 : ℝ) ≤ (σ N / σ 0) ^ ((2 : ℝ) / (N : ℝ)) := by
      have hXneg2_pos : 0 < X ^ (-2 : ℝ) := Real.rpow_pos_of_pos hX_pos _
      have hXneg2_le1 : X ^ (-2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg hX_pos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
        refine inv_le_one_of_one_le₀ ?_
        calc (1 : ℝ) ≤ 16 * 16 := by norm_num
          _ ≤ X * X := mul_le_mul hX16 hX16 (by norm_num) hX_pos.le
          _ = X ^ (2 : ℕ) := (sq X).symm
      have hexp_le : (2 : ℝ) / (N : ℝ) ≤ 4 / Real.logb 2 X := by
        rw [div_le_div_iff₀ hN_real_pos hlog_pos]
        linarith
      calc (1 / 256 : ℝ)
          = (2 : ℝ) ^ (-8 : ℝ) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
              show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
        _ = (2 : ℝ) ^ (Real.logb 2 X * ((-2 : ℝ) * (4 / Real.logb 2 X))) := by
            congr 1
            field_simp [hlog_pos.ne']
            try ring
        _ = (X ^ (-2 : ℝ)) ^ (4 / Real.logb 2 X) := by
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hX_pos,
              Real.rpow_mul hX_pos.le]
        _ ≤ (X ^ (-2 : ℝ)) ^ ((2 : ℝ) / (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hXneg2_pos hXneg2_le1 hexp_le
        _ ≤ (σ N / σ 0) ^ ((2 : ℝ) / (N : ℝ)) :=
            Real.rpow_le_rpow hXneg2_pos.le hratio_low (by positivity)
    have hV_low : ((1 : ℝ) / (256 * 512 * 48)) * Real.logb 2 X ≤ V_lat A B := by
      have hprod : (Real.logb 2 X / 2) * (1 / 256 : ℝ) ≤
          (N : ℝ) * (σ N / σ 0) ^ ((2 : ℝ) / (N : ℝ)) :=
        mul_le_mul hN_ge hrpow_256 (by norm_num) hN_real_pos.le
      linarith
    calc ((1 : ℝ) / (256 * 512 * 48)) * Real.log (2 + X)
        ≤ ((1 : ℝ) / (256 * 512 * 48)) * Real.logb 2 X :=
          mul_le_mul_of_nonneg_left hlog_le (by norm_num)
      _ ≤ V_lat A B := hV_low

private lemma theorem_1_5_a_half {d : ℕ} (A : Finset (Zd d)) (B : Set (Td d))
    (hAne : A.Nonempty) (hBm : MeasurableSet B)
    (hB0 : 0 < volume.real B) (hBhalf : volume.real B ≤ 1 / 2) :
    let c : ℝ := (1 : ℝ) / (256 * 512 * 48)
    (1 ≤ X_lat A B → c * Real.log (2 + X_lat A B) ≤ V_lat A B) ∧
    (X_lat A B ≤ 1 → (1 / 32 : ℝ) * X_lat A B ≤ V_lat A B) := by
  intro c
  have hX_eq : X_lat A B = (A.card : ℝ) * volume.real B := by
    unfold X_lat
    rw [min_eq_left (by linarith)]
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hAne)
  have hX_pos : 0 < X_lat A B := by rw [hX_eq]; exact mul_pos hA_pos hB0
  have hsingle : min (X_lat A B / 4) (1 / 32) ≤ V_lat A B := by
    rw [hX_eq]
    exact single_scale_V_lat_ge hAne hBm hB0 hBhalf
  refine ⟨fun hX1 => ?_, fun hXle1 => ?_⟩
  · by_cases hX16 : 16 ≤ X_lat A B
    · rw [hX_eq] at hX16 ⊢
      exact multiscale_V_lat_ge hAne hBm hB0 hBhalf hX16
    · push_neg at hX16
      have hmin : min (X_lat A B / 4) (1 / 32) = 1 / 32 :=
        min_eq_right (by linarith)
      have hlog_ub : Real.log (2 + X_lat A B) ≤ 17 := by
        have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + X_lat A B)
        linarith
      have hc_le : c * Real.log (2 + X_lat A B) ≤ 1 / 32 := by
        dsimp [c]
        linarith
      exact hc_le.trans ((le_of_eq hmin.symm).trans hsingle)
  · have hle : (1 / 32 : ℝ) * X_lat A B ≤ min (X_lat A B / 4) (1 / 32) :=
      le_min (by linarith) (by linarith)
    exact hle.trans hsingle

theorem theorem_1_5_a_proof :
    ∃ c : ℝ, 0 < c ∧
      ∀ (d : ℕ) (_hd : 1 ≤ d) (A : Finset (Zd d)) (B : Set (Td d)),
        A.Nonempty →
        MeasurableSet B → 0 < volume.real B → volume.real B < 1 →
        (1 ≤ X_lat A B → c * Real.log (2 + X_lat A B) ≤ V_lat A B) ∧
        (X_lat A B ≤ 1 → (1 / 32 : ℝ) * X_lat A B ≤ V_lat A B) := by
  refine ⟨(1 : ℝ) / (256 * 512 * 48), by norm_num, ?_⟩
  intro d _hd A B hAne hBm hB0 hB1
  by_cases hBhalf : volume.real B ≤ 1 / 2
  · exact theorem_1_5_a_half A B hAne hBm hB0 hBhalf
  · push_neg at hBhalf
    have hBc_vol : volume.real Bᶜ = 1 - volume.real B := by
      rw [measureReal_compl hBm]
      simp
    have hBc0 : 0 < volume.real Bᶜ := by linarith
    have hBchalf : volume.real Bᶜ ≤ 1 / 2 := by linarith
    have hX_compl : X_lat A Bᶜ = X_lat A B := by
      unfold X_lat
      rw [hBc_vol, show 1 - (1 - volume.real B) = volume.real B by ring, min_comm]
    have hV_compl : V_lat A Bᶜ = V_lat A B := V_lat_compl A hBm
    have hres := theorem_1_5_a_half A Bᶜ hAne hBm.compl hBc0 hBchalf
    simpa only [hX_compl, hV_compl] using hres

end FreeFermionEntanglement.Proofs.LatticeCore
