-- This file was changed from its original, see THIRD_PARTY.md.
/-
Adapted from google-deepmind/formal-papers (Apache License 2.0),
PaperLib/MeasureTheory/Group/TorusSumset.lean.
Modified: vendored into FreeFermionEntanglement.External for Lean 4.35.0.
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.UrysohnsLemma

/-!
# Macbeath–Kemperman Torus Sumset Inequality

This module establishes the Macbeath–Kemperman sumset measure inequality for nonempty open subsets
of the finite-dimensional torus `Fin d → UnitAddCircle` equipped with its normalized product Haar
probability measure `volume`, together with iterated sumset lower bounds and concrete equality and
disconnectedness witnesses.

## Main declarations

- `MeasureTheory.iterAddSet`, `MeasureTheory.iterAddSet_def`,
  `MeasureTheory.iterAddSet_zero`, `MeasureTheory.iterAddSet_succ`,
  `MeasureTheory.iterAddSet_one`, `MeasureTheory.iterAddSet_mono`,
  `MeasureTheory.iterAddSet_add`, `MeasureTheory.iterAddSet_nonempty`,
  `MeasureTheory.isOpen_iterAddSet`: iterated pointwise sumsets of a set in an additive monoid
  and group openness preservation.
- `MeasureTheory.measure_real_add_ge_min_of_isOpen_torus`,
  `MeasureTheory.measure_add_ge_min_of_isOpen_torus`: **Macbeath–Kemperman torus sumset
  inequality** in `ℝ` and `ℝ≥0∞`, proving `min 1 (volume A + volume B) ≤ volume (A + B)` for
  nonempty open sets `A, B ⊆ Fin d → UnitAddCircle`.
- `MeasureTheory.measure_real_iterAddSet_ge_min_of_isOpen_torus`,
  `MeasureTheory.measure_iterAddSet_ge_min_of_isOpen_torus`: iterated sumset lower bounds
  `min 1 (k * volume A) ≤ volume (iterAddSet k A)` for `1 ≤ k` and nonempty open `A`.
- `MeasureTheory.unitThird_torus_one_sumset_eq`,
  `MeasureTheory.exists_eq_min_add_of_isOpen_torus_one`,
  `MeasureTheory.disconnected_zmod_prod_unitAddCircle_sumset_lt`: concrete equality witness on
  `Fin 1 → UnitAddCircle` and sharpness counterexample on the disconnected compact abelian group
  `ZMod 2 × UnitAddCircle`.

## References

* Mumtaz Hussain, Benjamin Ward, *Weighted twisted inhomogeneous Diophantine approximation*,
  arXiv:2307.13210 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal Pointwise Real

namespace MeasureTheory

/-! ### 1. Iterated pointwise sumsets -/

section IterAddSet

/-- Iterated `k`-fold pointwise sumset of `A : Set α` in an additive monoid, starting from
`iterAddSet 0 A = {0}` and `iterAddSet (k + 1) A = iterAddSet k A + A`. -/
def iterAddSet {α : Type*} [AddMonoid α] : ℕ → Set α → Set α
  | 0, _ => {0}
  | k + 1, A => iterAddSet k A + A

/-- Definitional characterization of `MeasureTheory.iterAddSet` at `0` and `k + 1`. -/
theorem iterAddSet_def {α : Type*} [AddMonoid α] (k : ℕ) (A : Set α) :
    iterAddSet k A = match k with | 0 => {0} | m + 1 => iterAddSet m A + A := by
  cases k <;> rfl

/-- Zero-fold iterated sumset equals `{0}`. -/
@[simp, grind =]
theorem iterAddSet_zero {α : Type*} [AddMonoid α] (A : Set α) :
    iterAddSet 0 A = ({0} : Set α) := rfl

/-- Inductive step for iterated pointwise sumsets. -/
@[simp, grind =]
theorem iterAddSet_succ {α : Type*} [AddMonoid α] (k : ℕ) (A : Set α) :
    iterAddSet (k + 1) A = iterAddSet k A + A := rfl

/-- One-fold iterated sumset equals `A`. -/
@[grind =]
theorem iterAddSet_one {α : Type*} [AddMonoid α] (A : Set α) :
    iterAddSet 1 A = A := by
  simp

/-- Monotonicity of iterated pointwise sumsets under inclusion. -/
theorem iterAddSet_mono {α : Type*} [AddMonoid α] {A B : Set α} (hAB : A ⊆ B) :
    ∀ k : ℕ, iterAddSet k A ⊆ iterAddSet k B
  | 0 => Subset.rfl
  | k + 1 => Set.add_subset_add (iterAddSet_mono hAB k) hAB

/-- Additivity of iterated pointwise sumsets with respect to the step count. -/
theorem iterAddSet_add {α : Type*} [AddMonoid α] (A : Set α) (m : ℕ) :
    ∀ n : ℕ, iterAddSet (m + n) A = iterAddSet m A + iterAddSet n A
  | 0 => by simp
  | n + 1 => by
    rw [← add_assoc, iterAddSet_succ, iterAddSet_add A m n, iterAddSet_succ, add_assoc]

/-- Any iterated sumset of a nonempty set is nonempty. -/
theorem iterAddSet_nonempty {α : Type*} [AddMonoid α] {A : Set α} (hA : A.Nonempty) :
    ∀ k : ℕ, (iterAddSet k A).Nonempty
  | 0 => Set.singleton_nonempty 0
  | k + 1 => (iterAddSet_nonempty hA k).add hA

/-- For `1 ≤ k`, the `k`-fold iterated sumset of an open set in an additive topological group is
open. -/
theorem isOpen_iterAddSet {α : Type*} [AddGroup α] [TopologicalSpace α] [ContinuousAdd α]
    {k : ℕ} (hk : 1 ≤ k) {A : Set α} (hA : IsOpen A) : IsOpen (iterAddSet k A) := by
  cases k with
  | zero => exact (Nat.not_succ_le_zero 0 hk).elim
  | succ m =>
    rw [iterAddSet_succ]
    exact hA.add_left

end IterAddSet

/-! ### 2. Private helpers for torus approximation and character sums -/

section TorusHelpers

private lemma unitAddCircle_integral_fourier_ne_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ t : UnitAddCircle, fourier k t = 0 := by
  have hhalf : ∀ t : UnitAddCircle,
      fourier k (t + ((1 / 2 / k : ℝ) : UnitAddCircle)) = -fourier k t :=
    fun t ↦ fourier_add_half_inv_index hk zero_lt_one t
  exact integral_eq_zero_of_add_right_eq_neg hhalf

private lemma integral_mFourier_eq_ite {d : ℕ} (n : Fin d → ℤ) :
    ∫ x : Fin d → UnitAddCircle, UnitAddTorus.mFourier n x =
      if n = 0 then (1 : ℂ) else 0 := by
  have hprod :
      ∫ x : Fin d → UnitAddCircle, UnitAddTorus.mFourier n x =
        ∏ j : Fin d, ∫ t : UnitAddCircle, fourier (n j) t := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    exact MeasureTheory.integral_fintype_prod_volume_eq_prod
      (fun j (t : UnitAddCircle) ↦ fourier (n j) t)
  rw [hprod]
  split_ifs with hn
  · subst hn
    have h1 : ∫ _ : UnitAddCircle, (1 : ℂ) = 1 := by
      rw [integral_const, Measure.real, UnitAddCircle.measure_univ, ENNReal.toReal_one, one_smul]
    simp only [Pi.zero_apply, fourier_zero]
    exact Finset.prod_eq_one fun _ _ ↦ h1
  · have hne : ∃ j : Fin d, n j ≠ 0 := by
      by_contra h
      push Not at h
      exact hn (funext h)
    obtain ⟨j, hj⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ j) (unitAddCircle_integral_fourier_ne_zero hj)

private lemma mFourier_map_add {d : ℕ} (n : Fin d → ℤ) (x y : Fin d → UnitAddCircle) :
    UnitAddTorus.mFourier n (x + y) =
      UnitAddTorus.mFourier n x * UnitAddTorus.mFourier n y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply,
    zsmul_add, AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private lemma exists_cutoff_near_isOpen {d : ℕ} {A : Set (Fin d → UnitAddCircle)}
    (hA : IsOpen A) (hAne : A.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C(Fin d → UnitAddCircle, ℝ),
      (∀ x, g x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x, x ∉ A → g x = 0) ∧
      volume.real A - ε < ∫ x, g x := by
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  have hA_pos : 0 < volume A := hA.measure_pos volume hAne
  have hA_ne_top : volume A ≠ ⊤ := measure_ne_top volume A
  let r : ℝ≥0∞ := ENNReal.ofReal (volume.real A - ε)
  have hr : r < volume A := by
    by_cases hle : volume.real A - ε ≤ 0
    · dsimp [r]
      rw [ENNReal.ofReal_of_nonpos hle]
      exact hA_pos
    · push Not at hle
      dsimp [r]
      rw [← ENNReal.ofReal_toReal hA_ne_top]
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hA_pos.ne' hA_ne_top)).mpr
        (sub_lt_self _ hε)
  obtain ⟨K, hKA, hK, hrK⟩ := hA.measurableSet.exists_lt_isCompact hr
  have hK_lt_real : volume.real A - ε < volume.real K := by
    have hrK' : r.toReal < volume.real K :=
      ENNReal.toReal_strict_mono (measure_ne_top volume K) hrK
    have hle_r : volume.real A - ε ≤ r.toReal := by
      by_cases hnonneg : 0 ≤ volume.real A - ε
      · rw [ENNReal.toReal_ofReal hnonneg]
      · push Not at hnonneg
        exact hnonneg.le.trans ENNReal.toReal_nonneg
    exact hle_r.trans_lt hrK'
  obtain ⟨g, hg0, hg1, hg_icc⟩ :=
    exists_continuous_zero_one_of_isClosed hA.isClosed_compl hK.isClosed
      (disjoint_compl_left_iff_subset.mpr hKA)
  have hg_int : Integrable (fun x ↦ g x) volume :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hK_int : Integrable (K.indicator (1 : (Fin d → UnitAddCircle) → ℝ)) volume :=
    (integrable_const (1 : ℝ)).indicator hK.measurableSet
  have hle_int : volume.real K ≤ ∫ x, g x := by
    calc volume.real K
        = ∫ x, K.indicator (1 : (Fin d → UnitAddCircle) → ℝ) x := by
          rw [integral_indicator_one hK.measurableSet]
      _ ≤ ∫ x, g x := by
          refine integral_mono hK_int hg_int fun x ↦ ?_
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, hg1 hx, Pi.one_apply]
          · rw [Set.indicator_of_notMem hx]
            exact (hg_icc x).1
  refine ⟨g, hg_icc, fun x hx ↦ hg0 hx, hK_lt_real.trans_le hle_int⟩

private lemma exists_trigPoly_near_continuous {d : ℕ} (g : C(Fin d → UnitAddCircle, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
      ∀ x : Fin d → UnitAddCircle,
        ‖(g x : ℂ) - ∑ n ∈ S, c n * UnitAddTorus.mFourier n x‖ < ε := by
  let G : C(Fin d → UnitAddCircle, ℂ) :=
    ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  have hmem : G ∈ (Submodule.span ℂ
      (Set.range (UnitAddTorus.mFourier (d := Fin d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hmem
  obtain ⟨P, hP_span, hPG⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_span
  refine ⟨c.support, fun n ↦ c n, fun x ↦ ?_⟩
  have hdiff : ‖(G - c.sum fun n a ↦ a • UnitAddTorus.mFourier n) x‖ < ε := by
    refine (ContinuousMap.norm_coe_le_norm _ x).trans_lt ?_
    simpa [dist_eq_norm, norm_sub_rev] using hPG
  simpa [G, Finsupp.sum, sum_apply, sub_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hdiff

private lemma geom_sum_mul_two_mul_add_one (N k : ℕ) :
    (∑ i ∈ Finset.range k, (2 * N + 1) ^ i) * (2 * N) + 1 = (2 * N + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm ((2 * N + 1) ^ k * (2 * N)) 1,
      ← add_assoc, ih]
    ring

private lemma int_sum_base_ne_zero_and_natAbs_le {d N : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0)
    (hbd : ∀ j, (n j).natAbs ≤ N) :
    let B₀ : ℕ := 2 * N + 1
    let a : ℤ := ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)
    a ≠ 0 ∧ a.natAbs ≤ N * ∑ j : Fin d, B₀ ^ (j : ℕ) := by
  intro B₀ a
  let J : Finset (Fin d) := Finset.univ.filter fun j ↦ n j ≠ 0
  have hJne : J.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hn
    ext j
    by_contra hnj
    have : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
    rw [h] at this
    exact Finset.notMem_empty j this
  let j₀ : Fin d := J.max' hJne
  have hj₀_mem : j₀ ∈ J := Finset.max'_mem J hJne
  have hj₀_ne : n j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hgt_zero : ∀ j : Fin d, j₀ < j → n j = 0 := by
    intro j hj
    by_contra hnj
    have hmem : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩
    exact (Finset.le_max' J j hmem).not_gt hj
  have ha_split :
      a = n j₀ * (B₀ ^ (j₀ : ℕ) : ℤ) +
        ∑ j ∈ Finset.univ.filter (· < j₀), n j * (B₀ ^ (j : ℕ) : ℤ) := by
    have hsub :
        a = ∑ j ∈ Finset.univ.filter (· ≤ j₀), n j * (B₀ ^ (j : ℕ) : ℤ) := by
      dsimp [a]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjnot ↦ ?_
      have hlt : j₀ < j := by
        by_contra hle
        exact hjnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hle⟩)
      simp [hgt_zero j hlt]
    rw [hsub]
    have hfilter_eq :
        Finset.univ.filter (· ≤ j₀) = insert j₀ (Finset.univ.filter (· < j₀)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hfilter_eq, Finset.sum_insert]
    simp
  have htail_lt :
      |∑ j ∈ Finset.univ.filter (· < j₀), n j * (B₀ ^ (j : ℕ) : ℤ)| <
        |n j₀ * (B₀ ^ (j₀ : ℕ) : ℤ)| := by
    have h1 :
        |∑ j ∈ Finset.univ.filter (· < j₀), n j * (B₀ ^ (j : ℕ) : ℤ)| ≤
          ∑ j ∈ Finset.univ.filter (· < j₀), |n j| * (B₀ ^ (j : ℕ) : ℤ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
    have h2 :
        ∑ j ∈ Finset.univ.filter (· < j₀), |n j| * (B₀ ^ (j : ℕ) : ℤ) ≤
          ∑ j ∈ Finset.univ.filter (· < j₀), (N : ℤ) * (B₀ ^ (j : ℕ) : ℤ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Int.natCast_nonneg _) _)
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr (hbd j)
    have h3 :
        ∑ j ∈ Finset.univ.filter (· < j₀), (N : ℤ) * (B₀ ^ (j : ℕ) : ℤ) ≤
          (N : ℤ) * ∑ i ∈ Finset.range (j₀ : ℕ), (B₀ ^ i : ℤ) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg N)
      have hinj :
          ∑ j ∈ Finset.univ.filter (· < j₀), (B₀ ^ (j : ℕ) : ℤ) =
            ∑ i ∈ (Finset.univ.filter (· < j₀)).image Fin.val, (B₀ ^ i : ℤ) := by
        symm
        exact Finset.sum_image fun j₁ _ j₂ _ h ↦ Fin.ext h
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ Int.natCast_nonneg _
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_range]
      exact (Finset.mem_filter.mp hj).2
    have h4_nat : N * ∑ i ∈ Finset.range (j₀ : ℕ), B₀ ^ i < B₀ ^ (j₀ : ℕ) := by
      have hgeom := geom_sum_mul_two_mul_add_one N (j₀ : ℕ)
      change (∑ i ∈ Finset.range (j₀ : ℕ), B₀ ^ i) * (2 * N) + 1 = B₀ ^ (j₀ : ℕ) at hgeom
      have hle2 :
          N * ∑ i ∈ Finset.range (j₀ : ℕ), B₀ ^ i ≤
            (∑ i ∈ Finset.range (j₀ : ℕ), B₀ ^ i) * (2 * N) := by
        rw [mul_comm (∑ _ ∈ _, _) (2 * N), mul_assoc]
        exact Nat.le_mul_of_pos_left _ zero_lt_two
      omega
    have h4 :
        (N : ℤ) * ∑ i ∈ Finset.range (j₀ : ℕ), (B₀ ^ i : ℤ) < (B₀ ^ (j₀ : ℕ) : ℤ) := by
      exact_mod_cast h4_nat
    have h5 : (B₀ ^ (j₀ : ℕ) : ℤ) ≤ |n j₀ * (B₀ ^ (j₀ : ℕ) : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
      have h1_le : (1 : ℤ) ≤ |n j₀| := Int.one_le_abs hj₀_ne
      simpa using mul_le_mul_of_nonneg_right h1_le (pow_nonneg (Int.natCast_nonneg B₀) (j₀ : ℕ))
    exact (h1.trans (h2.trans h3)).trans_lt (h4.trans_le h5)
  refine ⟨fun ha0 ↦ ?_, ?_⟩
  · have h_eq :
        n j₀ * (B₀ ^ (j₀ : ℕ) : ℤ) =
          -(∑ j ∈ Finset.univ.filter (· < j₀), n j * (B₀ ^ (j : ℕ) : ℤ)) := by
      linarith
    have habs :
        |n j₀ * (B₀ ^ (j₀ : ℕ) : ℤ)| =
          |∑ j ∈ Finset.univ.filter (· < j₀), n j * (B₀ ^ (j : ℕ) : ℤ)| := by
      rw [h_eq, abs_neg]
    exact htail_lt.ne' habs
  · have h_abs : |a| ≤ ((N * ∑ j : Fin d, B₀ ^ (j : ℕ) : ℕ) : ℤ) := by
      calc |a|
          ≤ ∑ j : Fin d, |n j * (B₀ ^ (j : ℕ) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin d, |n j| * (B₀ ^ (j : ℕ) : ℤ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg (Int.natCast_nonneg _) _)]
        _ ≤ ∑ j : Fin d, (N : ℤ) * (B₀ ^ (j : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Int.natCast_nonneg _) _)
            rw [← Int.natCast_natAbs]
            exact Int.ofNat_le.mpr (hbd j)
        _ = ((N * ∑ j : Fin d, B₀ ^ (j : ℕ) : ℕ) : ℤ) := by
            rw [← Finset.mul_sum]
            push_cast
            rfl
    rw [← Int.natCast_natAbs] at h_abs
    exact Int.ofNat_le.mp h_abs

private def torusZModHom (d B₀ p : ℕ) [NeZero p] : ZMod p →+ (Fin d → UnitAddCircle) :=
  AddMonoidHom.pi fun j ↦
    ZMod.toAddCircle.comp (AddMonoidHom.mulLeft ((B₀ ^ (j : ℕ) : ℕ) : ZMod p))

private lemma sum_mFourier_torusZModHom {d B₀ p : ℕ} [NeZero p] (hp : p.Prime)
    (n : Fin d → ℤ) (x₀ : Fin d → UnitAddCircle)
    (hdvd : n = 0 ∨ ¬ ((p : ℤ) ∣ ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ))) :
    ∑ m : ZMod p, UnitAddTorus.mFourier n (x₀ + torusZModHom d B₀ p m) =
      if n = 0 then (p : ℂ) else 0 := by
  have hsplit :
      ∑ m : ZMod p, UnitAddTorus.mFourier n (x₀ + torusZModHom d B₀ p m) =
        UnitAddTorus.mFourier n x₀ *
          ∑ m : ZMod p, UnitAddTorus.mFourier n (torusZModHom d B₀ p m) := by
    simp_rw [mFourier_map_add]
    rw [← Finset.mul_sum]
  rw [hsplit]
  let a : ℤ := ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)
  let ζ : ℂ := Complex.exp (2 * π * Complex.I * (a : ℂ) / (p : ℂ))
  have hm_eq : ∀ k : ℕ, UnitAddTorus.mFourier n (torusZModHom d B₀ p (k : ZMod p)) = ζ ^ k := by
    intro k
    have hcoord : ∀ j : Fin d,
        fourier (n j) (torusZModHom d B₀ p (k : ZMod p) j) =
          Complex.exp (2 * π * Complex.I * (n j : ℂ) * ((B₀ ^ (j : ℕ) : ℕ) : ℂ) * (k : ℂ) /
            (p : ℂ)) := by
      intro j
      simp only [torusZModHom, AddMonoidHom.pi_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.coe_mulLeft, ← Nat.cast_mul]
      rw [ZMod.toAddCircle_natCast, fourier_coe_apply]
      congr 1
      push_cast
      ring
    dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
    simp_rw [hcoord]
    rw [← Complex.exp_sum]
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [a]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hsum_range :
      ∑ m : ZMod p, UnitAddTorus.mFourier n (torusZModHom d B₀ p m) =
        ∑ k ∈ Finset.range p, ζ ^ k := by
    have hbij :
        ∑ m : ZMod p, UnitAddTorus.mFourier n (torusZModHom d B₀ p m) =
          ∑ k ∈ Finset.range p,
            UnitAddTorus.mFourier n (torusZModHom d B₀ p (k : ZMod p)) := by
      refine Finset.sum_bij (fun m _ ↦ m.val) (fun m _ ↦ Finset.mem_range.mpr (ZMod.val_lt m))
        (fun m₁ _ m₂ _ h ↦ (ZMod.val_injective p) h)
        (fun k hk ↦ ⟨(k : ZMod p), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun m _ ↦ by rw [ZMod.natCast_zmod_val])
    rw [hbij]
    exact Finset.sum_congr rfl fun k _ ↦ hm_eq k
  rw [hsum_range]
  rcases hdvd with rfl | hndvd
  · have ha0 : a = 0 := by simp [a]
    have hζ1 : ζ = 1 := by simp [ζ, ha0]
    have hm0 : UnitAddTorus.mFourier (0 : Fin d → ℤ) x₀ = 1 := by
      rw [UnitAddTorus.mFourier_zero]; rfl
    simp [hζ1, hm0]
  · have hne0 : n ≠ 0 := by
      rintro rfl
      apply hndvd
      simp
    rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim]
    have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hζ_pow : ζ ^ p = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * π * Complex.I * (a : ℂ) / (p : ℂ)) =
          (a : ℂ) * (2 * π * Complex.I) := by
        field_simp [hp_c]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I a
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hζ1
      have h2pi : (2 : ℂ) * π * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (a : ℂ) / (p : ℂ) = (k : ℂ) := by
        have h1 : (2 * π * Complex.I) * ((a : ℂ) / (p : ℂ)) = (2 * π * Complex.I) * (k : ℂ) := by
          calc (2 * π * Complex.I) * ((a : ℂ) / (p : ℂ))
              = 2 * π * Complex.I * (a : ℂ) / (p : ℂ) := by ring
            _ = (k : ℂ) * (2 * π * Complex.I) := hk
            _ = (2 * π * Complex.I) * (k : ℂ) := by ring
        exact mul_left_cancel₀ h2pi h1
      have ha_eq : (a : ℂ) = (p : ℂ) * (k : ℂ) := by
        rw [(div_eq_iff hp_c).mp hdiv, mul_comm]
      have ha_int : a = (p : ℤ) * k := by exact_mod_cast ha_eq
      exact hndvd ⟨k, ha_int⟩
    have hgeom : (∑ k ∈ Finset.range p, ζ ^ k) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζ_pow, sub_self]
    have hsum0 : ∑ k ∈ Finset.range p, ζ ^ k = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hsum0, mul_zero]

private lemma trigPoly_avg_eq_integral {d B₀ p : ℕ} [NeZero p] (hp : p.Prime)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hdiv : ∀ n ∈ S, n = 0 ∨ ¬ ((p : ℤ) ∣ ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)))
    (x₀ : Fin d → UnitAddCircle) :
    (1 / (p : ℂ)) *
        ∑ m : ZMod p, ∑ n ∈ S, c n * UnitAddTorus.mFourier n (x₀ + torusZModHom d B₀ p m) =
      ∫ x : Fin d → UnitAddCircle, ∑ n ∈ S, c n * UnitAddTorus.mFourier n x := by
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hint_term : ∀ n : Fin d → ℤ,
      Integrable (fun x : Fin d → UnitAddCircle ↦ c n * UnitAddTorus.mFourier n x) volume := by
    intro n
    exact (continuous_const.mul (UnitAddTorus.mFourier n).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc (1 / (p : ℂ)) *
        ∑ m : ZMod p, ∑ n ∈ S, c n * UnitAddTorus.mFourier n (x₀ + torusZModHom d B₀ p m)
      = ∑ n ∈ S, c n * ((1 / (p : ℂ)) *
          ∑ m : ZMod p, UnitAddTorus.mFourier n (x₀ + torusZModHom d B₀ p m)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.mul_sum]
        ring
    _ = ∑ n ∈ S, c n * (if n = 0 then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [sum_mFourier_torusZModHom hp n x₀ (hdiv n hn)]
        split_ifs
        · simp [hp_c]
        · simp
    _ = ∑ n ∈ S, c n * ∫ x : Fin d → UnitAddCircle, UnitAddTorus.mFourier n x := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_mFourier_eq_ite]
    _ = ∫ x : Fin d → UnitAddCircle, ∑ n ∈ S, c n * UnitAddTorus.mFourier n x := by
        rw [integral_finsetSum S fun n _ ↦ hint_term n]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [integral_const_mul]

private lemma sum_indicator_torusZModHom_gt {d B₀ p : ℕ} [NeZero p] (hp : p.Prime)
    {A : Set (Fin d → UnitAddCircle)} {g : C(Fin d → UnitAddCircle, ℝ)}
    (hg_icc : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) (hg0 : ∀ x, x ∉ A → g x = 0)
    {ε : ℝ} (hg_int : volume.real A - ε < ∫ x, g x)
    (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ)
    (hP : ∀ x : Fin d → UnitAddCircle,
      ‖(g x : ℂ) - ∑ n ∈ S, c n * UnitAddTorus.mFourier n x‖ < ε)
    (hdiv : ∀ n ∈ S, n = 0 ∨ ¬ ((p : ℤ) ∣ ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)))
    (x₀ : Fin d → UnitAddCircle) :
    volume.real A - 3 * ε <
      (∑ m : ZMod p, A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + torusZModHom d B₀ p m)) / p := by
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let P : (Fin d → UnitAddCircle) → ℂ := fun x ↦ ∑ n ∈ S, c n * UnitAddTorus.mFourier n x
  have hP_cont : Continuous P := continuous_finsetSum S fun n _ ↦
    continuous_const.mul (UnitAddTorus.mFourier n).continuous
  have hgC_int : Integrable (fun x : Fin d → UnitAddCircle ↦ (g x : ℂ)) volume :=
    (Complex.continuous_ofReal.comp g.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hP_int : Integrable P volume :=
    hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have havg_P := trigPoly_avg_eq_integral hp S c hdiv x₀
  have hterm1 :
      ‖(1 / (p : ℂ)) * ∑ m : ZMod p, (g (x₀ + torusZModHom d B₀ p m) : ℂ) -
          (1 / (p : ℂ)) * ∑ m : ZMod p, P (x₀ + torusZModHom d B₀ p m)‖ < ε := by
    calc ‖(1 / (p : ℂ)) * ∑ m : ZMod p, (g (x₀ + torusZModHom d B₀ p m) : ℂ) -
            (1 / (p : ℂ)) * ∑ m : ZMod p, P (x₀ + torusZModHom d B₀ p m)‖
        = ‖(1 / (p : ℂ)) * ∑ m : ZMod p,
            ((g (x₀ + torusZModHom d B₀ p m) : ℂ) - P (x₀ + torusZModHom d B₀ p m))‖ := by
          congr 1
          rw [← mul_sub, ← Finset.sum_sub_distrib]
      _ = (1 / (p : ℝ)) * ‖∑ m : ZMod p,
            ((g (x₀ + torusZModHom d B₀ p m) : ℂ) - P (x₀ + torusZModHom d B₀ p m))‖ := by
          rw [norm_mul, one_div, norm_inv, Complex.norm_natCast, one_div]
      _ ≤ (1 / (p : ℝ)) * ∑ m : ZMod p,
            ‖(g (x₀ + torusZModHom d B₀ p m) : ℂ) - P (x₀ + torusZModHom d B₀ p m)‖ := by
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ < (1 / (p : ℝ)) * ∑ _m : ZMod p, ε := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun m _ ↦ hP _
      _ = ε := by
          simp [ZMod.card, hp_pos.ne']
  have hterm2 :
      ‖(∫ x : Fin d → UnitAddCircle, P x) - ∫ x : Fin d → UnitAddCircle, (g x : ℂ)‖ ≤ ε := by
    calc ‖(∫ x, P x) - ∫ x, (g x : ℂ)‖
        = ‖∫ x, (P x - (g x : ℂ))‖ := by rw [← integral_sub hP_int hgC_int]
      _ ≤ ∫ x, ‖P x - (g x : ℂ)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Fin d → UnitAddCircle, ε := by
          refine integral_mono (hP_int.sub hgC_int).norm (integrable_const ε) fun x ↦ ?_
          rw [norm_sub_rev]
          exact (hP x).le
      _ = ε := by
          rw [MeasureTheory.integral_const (μ := (volume : Measure (Fin d → UnitAddCircle))),
            probReal_univ, one_smul]
  have hdiff_real :
      |(1 / (p : ℝ)) * ∑ m : ZMod p, g (x₀ + torusZModHom d B₀ p m) - ∫ x, g x| < 2 * ε := by
    have hcast :
        (((1 / (p : ℝ)) * ∑ m : ZMod p, g (x₀ + torusZModHom d B₀ p m) - ∫ x, g x : ℝ) : ℂ) =
          ((1 / (p : ℂ)) * ∑ m : ZMod p, (g (x₀ + torusZModHom d B₀ p m) : ℂ) -
            (1 / (p : ℂ)) * ∑ m : ZMod p, P (x₀ + torusZModHom d B₀ p m)) +
          ((∫ x, P x) - ∫ x, (g x : ℂ)) := by
      have hg_real : (∫ x : Fin d → UnitAddCircle, (g x : ℂ)) = ((∫ x, g x : ℝ) : ℂ) := by
        have hcomp := Complex.ofRealCLM.integral_comp_comm
          (g.continuous.integrable_of_hasCompactSupport (μ := volume)
            (HasCompactSupport.of_compactSpace _))
        simpa [Function.comp_def] using hcomp
      rw [hg_real, havg_P]
      push_cast
      ring
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hcast]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hterm1 hterm2) |>.trans_eq (by ring)
  have havg_g_gt :
      volume.real A - 3 * ε < (1 / (p : ℝ)) * ∑ m : ZMod p, g (x₀ + torusZModHom d B₀ p m) := by
    have h1 := (abs_lt.mp hdiff_real).1
    linarith
  have hsum_le_ind :
      ∑ m : ZMod p, g (x₀ + torusZModHom d B₀ p m) ≤
        ∑ m : ZMod p, A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + torusZModHom d B₀ p m) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    by_cases hm : x₀ + torusZModHom d B₀ p m ∈ A
    · rw [Set.indicator_of_mem hm]
      exact (hg_icc _).2
    · rw [Set.indicator_of_notMem hm, hg0 _ hm]
  calc volume.real A - 3 * ε
      < (1 / (p : ℝ)) * ∑ m : ZMod p, g (x₀ + torusZModHom d B₀ p m) := havg_g_gt
    _ ≤ (1 / (p : ℝ)) *
          ∑ m : ZMod p, A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + torusZModHom d B₀ p m) :=
        mul_le_mul_of_nonneg_left hsum_le_ind (by positivity)
    _ = (∑ m : ZMod p, A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + torusZModHom d B₀ p m)) / p := by
        rw [one_div, div_eq_inv_mul]

end TorusHelpers

/-! ### 3. Macbeath–Kemperman torus sumset inequality -/

section MainTheorem

/-- **Macbeath–Kemperman torus sumset inequality** (real-valued version): for any dimension `d : ℕ`
and any two nonempty open subsets `A, B ⊆ Fin d → UnitAddCircle`, the normalized product Haar
probability measure `volume` satisfies
`min 1 (volume.real A + volume.real B) ≤ volume.real (A + B)`. -/
theorem measure_real_add_ge_min_of_isOpen_torus {d : ℕ} {A B : Set (Fin d → UnitAddCircle)}
    (hA : IsOpen A) (hAne : A.Nonempty) (hB : IsOpen B) (hBne : B.Nonempty) :
    min 1 (volume.real A + volume.real B) ≤ volume.real (A + B) := by
  classical
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    have hAB_univ : A + B = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      have hx : x = a + b := Subsingleton.elim _ _
      exact hx ▸ Set.add_mem_add ha hb
    rw [hAB_univ, probReal_univ]
    exact min_le_left _ _
  have hA_pos : 0 < volume.real A :=
    ENNReal.toReal_pos (hA.measure_pos volume hAne).ne' (measure_ne_top volume A)
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos (hB.measure_pos volume hBne).ne' (measure_ne_top volume B)
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / 8) (min (volume.real A / 4) (volume.real B / 4))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hεA : 3 * ε < volume.real A := by
    have : ε ≤ volume.real A / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hεB : 3 * ε < volume.real B := by
    have : ε ≤ volume.real B / 4 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hε_delta : 6 * ε < δ := by
    have : ε ≤ δ / 8 := min_le_left _ _
    linarith
  obtain ⟨gA, hgA_icc, hgA0, hgA_int⟩ := exists_cutoff_near_isOpen hA hAne hε
  obtain ⟨gB, hgB_icc, hgB0, hgB_int⟩ := exists_cutoff_near_isOpen hB hBne hε
  obtain ⟨SA, cA, hPA⟩ := exists_trigPoly_near_continuous gA hε
  obtain ⟨SB, cB, hPB⟩ := exists_trigPoly_near_continuous gB hε
  let S : Finset (Fin d → ℤ) := SA ∪ SB
  let N : ℕ := S.sup fun n ↦ (Finset.univ : Finset (Fin d)).sup fun j ↦ (n j).natAbs
  let B₀ : ℕ := 2 * N + 1
  have hS_bd : ∀ n ∈ S, ∀ j : Fin d, (n j).natAbs ≤ N := fun n hn j ↦
    (Finset.le_sup (f := fun j : Fin d ↦ (n j).natAbs) (Finset.mem_univ j)).trans
      (Finset.le_sup (f := fun n ↦ (Finset.univ : Finset (Fin d)).sup fun j ↦ (n j).natAbs) hn)
  obtain ⟨Kδ, hKδ⟩ := exists_nat_gt (1 / (δ - 6 * ε))
  let M : ℕ := N * ∑ j : Fin d, B₀ ^ (j : ℕ)
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max (M + 1) (max Kδ 2))
  have hp_ne : NeZero p := ⟨hp.ne_zero⟩
  have hp_gt_M : M < p := (lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_left _ _)).trans_le hp_ge
  have hp_gt_K : (Kδ : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast ((le_max_left Kδ 2).trans (le_max_right _ _)).trans hp_ge
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_inv_le : (1 : ℝ) / p ≤ δ - 6 * ε := by
    have hp_gt_inv : 1 / (δ - 6 * ε) < (p : ℝ) := hKδ.trans_le hp_gt_K
    rw [one_div_lt (by linarith : 0 < δ - 6 * ε) hp_pos] at hp_gt_inv
    exact hp_gt_inv.le
  have hdiv_all : ∀ n ∈ S, n = 0 ∨ ¬ ((p : ℤ) ∣ ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)) := by
    intro n hn
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    · right
      obtain ⟨hne0, hnat⟩ := int_sum_base_ne_zero_and_natAbs_le hn0 (hS_bd n hn)
      intro hdvd
      have h_le : p ≤ (∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)).natAbs :=
        Nat.le_of_dvd (Int.natAbs_pos.mpr hne0) (Int.natCast_dvd.mp hdvd)
      exact absurd (h_le.trans_lt (hnat.trans_lt hp_gt_M)) (lt_irrefl _)
  have hdivA : ∀ n ∈ SA, n = 0 ∨ ¬ ((p : ℤ) ∣ ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)) :=
    fun n hn ↦ hdiv_all n (Finset.mem_union_left SB hn)
  have hdivB : ∀ n ∈ SB, n = 0 ∨ ¬ ((p : ℤ) ∣ ∑ j : Fin d, n j * (B₀ ^ (j : ℕ) : ℤ)) :=
    fun n hn ↦ hdiv_all n (Finset.mem_union_right SA hn)
  let φ : ZMod p →+ (Fin d → UnitAddCircle) := torusZModHom d B₀ p
  let SB_set : Finset (ZMod p) := Finset.univ.filter fun m : ZMod p ↦ φ m ∈ B
  have hSB_dens : volume.real B - 3 * ε < (SB_set.card : ℝ) / p := by
    have h0 := sum_indicator_torusZModHom_gt hp hgB_icc hgB0 hgB_int SB cB hPB hdivB 0
    have hsum_card :
        ∑ m : ZMod p, B.indicator (fun _ ↦ (1 : ℝ)) (0 + φ m) = (SB_set.card : ℝ) := by
      simp [SB_set, φ, Set.indicator_apply]
    rwa [hsum_card] at h0
  have hSB_ne : SB_set.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h_empty
    rw [h_empty, Finset.card_empty, Nat.cast_zero, zero_div] at hSB_dens
    linarith
  have hpointwise : ∀ x₀ : Fin d → UnitAddCircle,
      min 1 (volume.real A + volume.real B - 6 * ε - 1 / (p : ℝ)) ≤
        ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p := by
    intro x₀
    let SA_set : Finset (ZMod p) := Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A
    have hSA_dens : volume.real A - 3 * ε < (SA_set.card : ℝ) / p := by
      have h0 := sum_indicator_torusZModHom_gt hp hgA_icc hgA0 hgA_int SA cA hPA hdivA x₀
      have hsum_card :
          ∑ m : ZMod p, A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + φ m) = (SA_set.card : ℝ) := by
        simp [SA_set, φ, Set.indicator_apply]
      rwa [hsum_card] at h0
    have hSA_ne : SA_set.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h_empty
      rw [h_empty, Finset.card_empty, Nat.cast_zero, zero_div] at hSA_dens
      linarith
    have hCD : min p (SA_set.card + SB_set.card - 1) ≤ (SA_set + SB_set).card :=
      ZMod.cauchy_davenport hp hSA_ne hSB_ne
    have hsum_sub :
        SA_set + SB_set ⊆ Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B := by
      intro m hm
      rw [Finset.mem_add] at hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := hm
      rw [Finset.mem_filter] at hm₁ hm₂ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hadd : x₀ + φ (m₁ + m₂) = (x₀ + φ m₁) + φ m₂ := by
        rw [map_add, add_assoc]
      rw [hadd]
      exact Set.add_mem_add hm₁.2 hm₂.2
    have hcard_le :
        min p (SA_set.card + SB_set.card - 1) ≤
          (Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card :=
      hCD.trans (Finset.card_le_card hsum_sub)
    have hcard_real :
        min (p : ℝ) ((SA_set.card : ℝ) + (SB_set.card : ℝ) - 1) ≤
          ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) := by
      have h1_le : 1 ≤ SA_set.card + SB_set.card :=
        Nat.le_add_right_of_le (Finset.card_pos.mpr hSA_ne)
      have hcast :
          ((min p (SA_set.card + SB_set.card - 1) : ℕ) : ℝ) =
            min (p : ℝ) ((SA_set.card : ℝ) + (SB_set.card : ℝ) - 1) := by
        rw [Nat.cast_min, Nat.cast_sub h1_le, Nat.cast_add, Nat.cast_one]
      rw [← hcast]
      exact Nat.cast_le.mpr hcard_le
    have hdiv_real :
        min 1 ((SA_set.card : ℝ) / p + (SB_set.card : ℝ) / p - 1 / p) ≤
          ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p := by
      have hmin_div :
          min (p : ℝ) ((SA_set.card : ℝ) + (SB_set.card : ℝ) - 1) / p =
            min 1 ((SA_set.card : ℝ) / p + (SB_set.card : ℝ) / p - 1 / p) := by
        rw [← min_div_div_right hp_pos.le, div_self hp_pos.ne', sub_div, add_div]
      rw [← hmin_div]
      exact div_le_div_of_nonneg_right hcard_real hp_pos.le
    refine le_trans ?_ hdiv_real
    exact min_le_min le_rfl (by linarith)
  have hAB_open : IsOpen (A + B) := hB.add_left
  let c₀ : ℝ := min 1 (volume.real A + volume.real B - 6 * ε - 1 / (p : ℝ))
  have hint_ind : ∀ m : ZMod p,
      Integrable (fun x₀ : Fin d → UnitAddCircle ↦
        (A + B).indicator (1 : (Fin d → UnitAddCircle) → ℝ) (x₀ + φ m)) volume := by
    intro m
    have hind : Integrable ((A + B).indicator (1 : (Fin d → UnitAddCircle) → ℝ)) volume :=
      (integrable_const (1 : ℝ)).indicator hAB_open.measurableSet
    exact hind.comp_add_right (φ m)
  have havg_eq :
      (fun x₀ : Fin d → UnitAddCircle ↦
        ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p) =
        fun x₀ ↦ (1 / (p : ℝ)) *
          ∑ m : ZMod p, (A + B).indicator (1 : (Fin d → UnitAddCircle) → ℝ) (x₀ + φ m) := by
    ext x₀
    rw [one_div, inv_mul_eq_div]
    congr 1
    simp [Set.indicator_apply]
  have hint_avg :
      Integrable (fun x₀ : Fin d → UnitAddCircle ↦
        ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p) volume := by
    rw [havg_eq]
    exact (integrable_finsetSum Finset.univ fun m _ ↦ hint_ind m).const_mul _
  have hint_const_le :
      c₀ ≤ ∫ x₀ : Fin d → UnitAddCircle,
        ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p := by
    calc c₀
        = ∫ _ : Fin d → UnitAddCircle, c₀ := by simp [probReal_univ]
      _ ≤ ∫ x₀ : Fin d → UnitAddCircle,
            ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p :=
          integral_mono (integrable_const c₀) hint_avg hpointwise
  have hint_eval :
      ∫ x₀ : Fin d → UnitAddCircle,
        ((Finset.univ.filter fun m : ZMod p ↦ x₀ + φ m ∈ A + B).card : ℝ) / p =
          volume.real (A + B) := by
    rw [havg_eq, integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_ind m]
    have hshift : ∀ m : ZMod p,
        ∫ x₀ : Fin d → UnitAddCircle,
          (A + B).indicator (1 : (Fin d → UnitAddCircle) → ℝ) (x₀ + φ m) =
            volume.real (A + B) := by
      intro m
      rw [integral_add_right_eq_self ((A + B).indicator (1 : (Fin d → UnitAddCircle) → ℝ)) (φ m),
        integral_indicator_one hAB_open.measurableSet]
    simp [hshift, ZMod.card, hp_pos.ne']
  have hc₀_le : c₀ ≤ volume.real (A + B) := hint_const_le.trans_eq hint_eval
  have hmin_delta :
      min 1 (volume.real A + volume.real B) ≤ c₀ + δ := by
    have h6 : 6 * ε + 1 / (p : ℝ) ≤ δ := by linarith
    have h1 : min 1 (volume.real A + volume.real B) ≤ 1 + δ :=
      (min_le_left _ _).trans (by linarith)
    have h2 : min 1 (volume.real A + volume.real B) ≤
        (volume.real A + volume.real B - 6 * ε - 1 / (p : ℝ)) + δ :=
      (min_le_right _ _).trans (by linarith)
    rw [show c₀ + δ = min (1 + δ) ((volume.real A + volume.real B - 6 * ε - 1 / (p : ℝ)) + δ) from
      (min_add_add_right _ _ _).symm]
    exact le_min h1 h2
  exact hmin_delta.trans (by gcongr)

/-- **Macbeath–Kemperman torus sumset inequality** (`ℝ≥0∞` version): for any dimension `d : ℕ` and
any two nonempty open subsets `A, B ⊆ Fin d → UnitAddCircle`, the normalized product Haar
probability measure `volume` satisfies `min 1 (volume A + volume B) ≤ volume (A + B)`. -/
theorem measure_add_ge_min_of_isOpen_torus {d : ℕ} {A B : Set (Fin d → UnitAddCircle)}
    (hA : IsOpen A) (hAne : A.Nonempty) (hB : IsOpen B) (hBne : B.Nonempty) :
    min 1 (volume A + volume B) ≤ volume (A + B) := by
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  have hreal := measure_real_add_ge_min_of_isOpen_torus hA hAne hB hBne
  have hcast_lhs :
      min (1 : ℝ≥0∞) (volume A + volume B) =
        ENNReal.ofReal (min 1 (volume.real A + volume.real B)) := by
    rw [measureReal_def, measureReal_def, ENNReal.ofReal_min, ENNReal.ofReal_one,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top volume A),
      ENNReal.ofReal_toReal (measure_ne_top volume B)]
  rw [hcast_lhs, ← ENNReal.ofReal_toReal (measure_ne_top volume (A + B)), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Iterated Macbeath–Kemperman torus sumset inequality (real-valued version): for `1 ≤ k` and any
nonempty open subset `A ⊆ Fin d → UnitAddCircle`,
`min 1 ((k : ℝ) * volume.real A) ≤ volume.real (iterAddSet k A)`. -/
theorem measure_real_iterAddSet_ge_min_of_isOpen_torus {d k : ℕ} (hk : 1 ≤ k)
    {A : Set (Fin d → UnitAddCircle)} (hA : IsOpen A) (hAne : A.Nonempty) :
    min 1 ((k : ℝ) * volume.real A) ≤ volume.real (iterAddSet k A) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [iterAddSet_one, Nat.cast_one, one_mul]
    exact min_le_right _ _
  | succ k hk ih =>
    have hk_open : IsOpen (iterAddSet k A) := isOpen_iterAddSet hk hA
    have hk_ne : (iterAddSet k A).Nonempty := iterAddSet_nonempty hAne k
    have hstep := measure_real_add_ge_min_of_isOpen_torus hk_open hk_ne hA hAne
    rw [iterAddSet_succ]
    refine le_trans ?_ hstep
    have h1 : min 1 (((k + 1 : ℕ) : ℝ) * volume.real A) ≤ 1 := min_le_left _ _
    have h2 : min 1 (((k + 1 : ℕ) : ℝ) * volume.real A) ≤
        volume.real (iterAddSet k A) + volume.real A := by
      by_cases hcap : 1 ≤ (k : ℝ) * volume.real A
      · have h1_le : 1 ≤ volume.real (iterAddSet k A) := by
          rwa [min_eq_left hcap] at ih
        exact (min_le_left _ _).trans (by linarith [measureReal_nonneg (μ := volume) (s := A)])
      · push Not at hcap
        have hk_le : (k : ℝ) * volume.real A ≤ volume.real (iterAddSet k A) := by
          rwa [min_eq_right hcap.le] at ih
        have hsum : ((k + 1 : ℕ) : ℝ) * volume.real A =
            (k : ℝ) * volume.real A + volume.real A := by
          push_cast
          ring
        refine (min_le_right _ _).trans ?_
        rw [hsum]
        gcongr
    exact le_min h1 h2

/-- Iterated Macbeath–Kemperman torus sumset inequality (`ℝ≥0∞` version): for `1 ≤ k` and any
nonempty open subset `A ⊆ Fin d → UnitAddCircle`,
`min 1 ((k : ℝ≥0∞) * volume A) ≤ volume (iterAddSet k A)`. -/
theorem measure_iterAddSet_ge_min_of_isOpen_torus {d k : ℕ} (hk : 1 ≤ k)
    {A : Set (Fin d → UnitAddCircle)} (hA : IsOpen A) (hAne : A.Nonempty) :
    min 1 ((k : ℝ≥0∞) * volume A) ≤ volume (iterAddSet k A) := by
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hprob : IsProbabilityMeasure (volume : Measure (Fin d → UnitAddCircle)) := inferInstance
  have hreal := measure_real_iterAddSet_ge_min_of_isOpen_torus hk hA hAne
  have hcast_lhs :
      min (1 : ℝ≥0∞) ((k : ℝ≥0∞) * volume A) =
        ENNReal.ofReal (min 1 ((k : ℝ) * volume.real A)) := by
    rw [measureReal_def, ENNReal.ofReal_min, ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal (measure_ne_top volume A)]
  rw [hcast_lhs, ← ENNReal.ofReal_toReal (measure_ne_top volume (iterAddSet k A)),
    ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal hreal

end MainTheorem

/-! ### 4. Concrete equality and disconnectedness witnesses -/

section Witnesses

private lemma unitAddCircle_coe_Ioo_isOpen {a b : ℝ} :
    IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo a b) :=
  QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap _ isOpen_Ioo

private lemma unitAddCircle_volume_coe_Ioo {r : ℝ} (hr1 : r ≤ 1) :
    volume (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 r) = ENNReal.ofReal r := by
  have hmp := UnitAddCircle.measurePreserving_mk 0
  have hopen : IsOpen (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 r) :=
    unitAddCircle_coe_Ioo_isOpen
  have hpre :
      (((↑) : ℝ → UnitAddCircle) ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Ioo 0 r)) ∩ Set.Ioc 0 1 =
        Set.Ioo 0 r := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Set.mem_Ioo, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨y, ⟨hy0, hyr⟩, hyx⟩, hx0, hx1⟩
      rcases lt_or_eq_of_le hx1 with hx_lt | rfl
      · have hxIco : x ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hx0.le, by linarith⟩
        have hyIco : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy0.le, by linarith⟩
        have hxy : y = x := (AddCircle.coe_eq_coe_iff_of_mem_Ico hyIco hxIco).mp hyx
        subst hxy
        exact ⟨hy0, hyr⟩
      · have h0x : ((0 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
          simpa using (AddCircle.coe_add_period (1 : ℝ) 0).symm
        have hy0_circle : (y : UnitAddCircle) = (0 : UnitAddCircle) := hyx.trans h0x.symm
        have hyIco : y ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨hy0.le, by linarith⟩
        have h0Ico : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
        have hy0_eq : y = 0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico hyIco h0Ico).mp hy0_circle
        linarith
    · rintro ⟨hx0, hxr⟩
      exact ⟨⟨x, ⟨hx0, hxr⟩, rfl⟩, hx0, hxr.le.trans hr1⟩
  have hmeas := hmp.measure_preimage hopen.measurableSet.nullMeasurableSet
  rw [Measure.restrict_apply (hopen.measurableSet.preimage AddCircle.measurable_mk'),
    zero_add, hpre] at hmeas
  rw [← hmeas, Real.volume_Ioo, sub_zero]

/-- Concrete positive equality witness on `Fin 1 → UnitAddCircle`: for the open interval image
`A = (fun x (_ : Fin 1) ↦ (x : UnitAddCircle)) '' Set.Ioo 0 (1 / 3)`, we have
`volume.real A = 1 / 3` and
`volume.real (A + A) = 2 / 3 = min 1 (volume.real A + volume.real A)`. -/
theorem unitThird_torus_one_sumset_eq :
    let A : Set (Fin 1 → UnitAddCircle) :=
      (fun (x : ℝ) (_ : Fin 1) ↦ (x : UnitAddCircle)) '' Set.Ioo (0 : ℝ) (1 / 3)
    IsOpen A ∧ A.Nonempty ∧
      volume.real A = 1 / 3 ∧
      volume.real (A + A) = 2 / 3 ∧
      volume.real (A + A) = min 1 (volume.real A + volume.real A) := by
  intro A
  let e : (Fin 1 → UnitAddCircle) ≃ₜ UnitAddCircle := Homeomorph.funUnique (Fin 1) UnitAddCircle
  have hmp : MeasurePreserving (fun f : Fin 1 → UnitAddCircle ↦ f 0) volume volume :=
    volume_preserving_funUnique (Fin 1) UnitAddCircle
  have hA_pre : A = e ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (1 / 3)) := by
    ext f
    simp only [A, e, Set.mem_preimage, Set.mem_image, Homeomorph.funUnique_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hfx⟩
      refine ⟨x, hx, ?_⟩
      ext i
      rw [Fin.eq_zero i]
      exact hfx
  have hA_open : IsOpen A := by
    rw [hA_pre]
    exact unitAddCircle_coe_Ioo_isOpen.preimage e.continuous
  have hA_ne : A.Nonempty :=
    ⟨fun _ ↦ ((1 / 6 : ℝ) : UnitAddCircle), (1 / 6 : ℝ), by norm_num, rfl⟩
  have hAA_eq : A + A =
      (fun (x : ℝ) (_ : Fin 1) ↦ (x : UnitAddCircle)) '' Set.Ioo (0 : ℝ) (2 / 3) := by
    ext f
    simp only [A, Set.mem_add, Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨x + y, ⟨by linarith, by linarith⟩, ?_⟩
      ext i
      simp
    · rintro ⟨z, ⟨hz0, hz23⟩, rfl⟩
      refine ⟨_, ⟨z / 2, ⟨by linarith, by linarith⟩, rfl⟩,
        _, ⟨z / 2, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      ext i
      change (((z / 2 : ℝ) : UnitAddCircle) + ((z / 2 : ℝ) : UnitAddCircle)) = (z : UnitAddCircle)
      rw [← AddCircle.coe_add]
      congr 1
      ring
  have hAA_pre : A + A = e ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (2 / 3)) := by
    rw [hAA_eq]
    ext f
    simp only [e, Set.mem_preimage, Set.mem_image, Homeomorph.funUnique_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hfx⟩
      refine ⟨x, hx, ?_⟩
      ext i
      rw [Fin.eq_zero i]
      exact hfx
  have hvol_A : volume.real A = 1 / 3 := by
    rw [hA_pre, Measure.real]
    have hmeas : volume (e ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (1 / 3))) =
        volume (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (1 / 3)) :=
      hmp.measure_preimage unitAddCircle_coe_Ioo_isOpen.measurableSet.nullMeasurableSet
    rw [hmeas, unitAddCircle_volume_coe_Ioo (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  have hvol_AA : volume.real (A + A) = 2 / 3 := by
    rw [hAA_pre, Measure.real]
    have hmeas : volume (e ⁻¹' (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (2 / 3))) =
        volume (((↑) : ℝ → UnitAddCircle) '' Set.Ioo (0 : ℝ) (2 / 3)) :=
      hmp.measure_preimage unitAddCircle_coe_Ioo_isOpen.measurableSet.nullMeasurableSet
    rw [hmeas, unitAddCircle_volume_coe_Ioo (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨hA_open, hA_ne, hvol_A, hvol_AA, ?_⟩
  rw [hvol_A, hvol_AA]
  norm_num

/-- Existential formulation of the positive equality witness on `Fin 1 → UnitAddCircle`. -/
theorem exists_eq_min_add_of_isOpen_torus_one :
    ∃ A : Set (Fin 1 → UnitAddCircle),
      IsOpen A ∧ A.Nonempty ∧
      volume.real A = 1 / 3 ∧
      volume.real (A + A) = min 1 (volume.real A + volume.real A) := by
  have h := unitThird_torus_one_sumset_eq
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩

section DisconnectedWitness

/-- Local Haar probability `MeasureSpace` instance on `ZMod 2`, used to form the product Haar
probability measure `volume` on `ZMod 2 × UnitAddCircle`. -/
local instance instMeasureSpaceZModTwo : MeasureSpace (ZMod 2) :=
  ⟨Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ZMod 2))⟩

/-- Local Haar measure instance on `ZMod 2`. -/
local instance instIsAddHaarMeasureZModTwo : Measure.IsAddHaarMeasure (volume : Measure (ZMod 2)) :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- Local probability measure instance on `ZMod 2`. -/
local instance instIsProbabilityMeasureZModTwo : IsProbabilityMeasure (volume : Measure (ZMod 2)) :=
  ⟨Measure.addHaarMeasure_self⟩

private lemma zmodTwo_addHaar_singleton_zero :
    (Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ZMod 2))) {0} =
      (1 / 2 : ENNReal) := by
  let μ : Measure (ZMod 2) :=
    Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts (ZMod 2))
  have h01 : μ ({0} : Set (ZMod 2)) = μ ({1} : Set (ZMod 2)) := by
    have hpre := MeasureTheory.measure_preimage_add μ (1 : ZMod 2) ({1} : Set (ZMod 2))
    have hset : ((fun y : ZMod 2 ↦ 1 + y) ⁻¹' {1}) = ({0} : Set (ZMod 2)) := by
      ext y
      fin_cases y
      · change (1 + 0 : ZMod 2) = 1 ↔ (0 : ZMod 2) = 0; simp
      · change (1 + 1 : ZMod 2) = 1 ↔ (1 : ZMod 2) = 0; decide
    simp only [hset] at hpre
    exact hpre
  have huniv : ({0} : Set (ZMod 2)) ∪ {1} = Set.univ := by
    ext a
    fin_cases a
    · change (0 : ZMod 2) = 0 ∨ (0 : ZMod 2) = 1 ↔ True; simp
    · change (1 : ZMod 2) = 0 ∨ (1 : ZMod 2) = 1 ↔ True; simp
  have hdisj : Disjoint ({0} : Set (ZMod 2)) {1} := by simp
  have hsum : μ ({0} : Set (ZMod 2)) + μ ({1} : Set (ZMod 2)) = 1 := by
    rw [← measure_union hdisj (MeasurableSet.singleton _), huniv]
    exact Measure.addHaarMeasure_self
  have h2 : (2 : ENNReal) * μ ({0} : Set (ZMod 2)) = 1 := by
    rw [two_mul]
    nth_rw 2 [h01]
    exact hsum
  calc μ ({0} : Set (ZMod 2))
      = (2 : ENNReal)⁻¹ * ((2 : ENNReal) * μ ({0} : Set (ZMod 2))) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 1 / 2 := by rw [h2, mul_one, one_div]

/-- Disconnectedness sharpness witness on `ZMod 2 × UnitAddCircle`: equipping `ZMod 2` with its
normalized Haar probability measure and `ZMod 2 × UnitAddCircle` with the product Haar probability
measure `volume`, the nonempty open subgroup `A = {(0 : ZMod 2)} ×ˢ Set.univ` has
`volume.real A = 1 / 2` and `volume.real (A + A) = 1 / 2 < min 1 (volume.real A + volume.real A)`,
showing that connectedness of the torus is essential. -/
theorem disconnected_zmod_prod_unitAddCircle_sumset_lt :
    let A : Set (ZMod 2 × UnitAddCircle) := {(0 : ZMod 2)} ×ˢ Set.univ
    IsOpen A ∧ A.Nonempty ∧
      Measure.IsAddHaarMeasure (volume : Measure (ZMod 2 × UnitAddCircle)) ∧
      IsProbabilityMeasure (volume : Measure (ZMod 2 × UnitAddCircle)) ∧
      volume.real A = 1 / 2 ∧
      volume.real (A + A) = 1 / 2 ∧
      volume.real (A + A) < min 1 (volume.real A + volume.real A) := by
  intro A
  have hprobU : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨UnitAddCircle.measure_univ⟩
  have hadd_inv : (volume : Measure (ZMod 2 × UnitAddCircle)).IsAddLeftInvariant :=
    Measure.prod.instIsAddLeftInvariant
  have hhaarProd : Measure.IsAddHaarMeasure (volume : Measure (ZMod 2 × UnitAddCircle)) :=
    { toIsAddLeftInvariant := hadd_inv
      toIsOpenPosMeasure := inferInstance
      toIsFiniteMeasureOnCompacts := inferInstance }
  have hprobProd : IsProbabilityMeasure (volume : Measure (ZMod 2 × UnitAddCircle)) :=
    inferInstance
  have hAA : A + A = A := by
    ext ⟨x, y⟩
    simp only [A, Set.mem_add, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨a₁, _⟩, rfl, ⟨a₂, _⟩, rfl, hx, _⟩
      simpa using hx.symm
    · intro hx
      refine ⟨(0, y), rfl, (0, 0), rfl, ?_, ?_⟩ <;> simp [hx]
  have hvolA_enn : volume A = (1 / 2 : ENNReal) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, measure_univ, mul_one]
    exact zmodTwo_addHaar_singleton_zero
  have hvolA : volume.real A = 1 / 2 := by
    rw [Measure.real, hvolA_enn, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  refine ⟨(isOpen_discrete _).prod isOpen_univ, ⟨(0, 0), by simp [A]⟩, hhaarProd, hprobProd,
    hvolA, ?_, ?_⟩
  · rw [hAA, hvolA]
  · rw [hAA, hvolA]
    norm_num

end DisconnectedWitness

end Witnesses

end MeasureTheory
