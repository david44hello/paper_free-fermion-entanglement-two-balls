/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.Proofs.Theorem11
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.InfinitePi

/-!
# Proofs of Equation (1.2), Corollary 1.2 (`ad:cor:fermions`), and Corollary 1.3 (`ad:cor:clt`)
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.EntropyAndCLT

open MeasureTheory Set Filter Finset
open FreeFermionEntanglement.Proofs.Theorem11
open scoped ENNReal Topology

/-! ### 1. Pointwise entropy inequalities (eq. (1.2)) -/

private lemma renyiHInf_ge_var {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * (1 - t) ≤ renyiHInf t := by
  have hnot : ¬ (t ≤ 0 ∨ 1 ≤ t) := by push Not; exact ⟨ht0, ht1⟩
  unfold renyiHInf
  simp only [hnot, ↓reduceIte]
  have hm_pos : 0 < max t (1 - t) := lt_of_lt_of_le ht0 (le_max_left _ _)
  have hlog := Real.log_le_sub_one_of_pos hm_pos
  have h1 : 1 - max t (1 - t) ≤ -Real.log (max t (1 - t)) := by linarith
  have h2 : t * (1 - t) ≤ 1 - max t (1 - t) := by
    cases le_total t (1 - t) with
    | inl hle =>
      rw [max_eq_right hle]
      nlinarith
    | inr hle =>
      rw [max_eq_left hle]
      nlinarith
  linarith

private lemma renyiHInf_le_renyiH {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {α : ℝ} (_hα : 0 < α) :
    renyiHInf t ≤ renyiH α t := by
  have hnot : ¬ (t ≤ 0 ∨ 1 ≤ t) := by push Not; exact ⟨ht0, ht1⟩
  unfold renyiHInf renyiH
  simp only [hnot, ↓reduceIte]
  set m := max t (1 - t)
  have hm_pos : 0 < m := lt_of_lt_of_le ht0 (le_max_left _ _)
  have ht_le_m : t ≤ m := le_max_left _ _
  have h1t_le_m : 1 - t ≤ m := le_max_right _ _
  by_cases hα1 : α = 1
  · simp only [hα1, ↓reduceIte]
    have hlt : Real.log t ≤ Real.log m := Real.log_le_log ht0 ht_le_m
    have hl1t : Real.log (1 - t) ≤ Real.log m := Real.log_le_log (by linarith) h1t_le_m
    nlinarith
  · simp only [hα1, ↓reduceIte]
    have hsum_pos : 0 < t ^ α + (1 - t) ^ α := by
      have : 0 < t ^ α := Real.rpow_pos_of_pos ht0 α
      have : 0 < (1 - t) ^ α := Real.rpow_pos_of_pos (by linarith) α
      linarith
    rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
    · -- 0 < α < 1
      have ht_ge : t * m ^ (α - 1) ≤ t ^ α := by
        have hpow : m ^ (α - 1) ≤ t ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos ht0 ht_le_m (by linarith)
        calc t * m ^ (α - 1) ≤ t * t ^ (α - 1) :=
              mul_le_mul_of_nonneg_left hpow (le_of_lt ht0)
          _ = t ^ ((1 : ℝ) + (α - 1)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one t]
              rw [← Real.rpow_add ht0]
          _ = t ^ α := by congr 1; ring
      have h1t_ge : (1 - t) * m ^ (α - 1) ≤ (1 - t) ^ α := by
        have hpow : m ^ (α - 1) ≤ (1 - t) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h1t_le_m (by linarith)
        calc (1 - t) * m ^ (α - 1) ≤ (1 - t) * (1 - t) ^ (α - 1) :=
              mul_le_mul_of_nonneg_left hpow (by linarith)
          _ = (1 - t) ^ ((1 : ℝ) + (α - 1)) := by
              conv_lhs => arg 1; rw [← Real.rpow_one (1 - t)]
              rw [← Real.rpow_add (by linarith)]
          _ = (1 - t) ^ α := by congr 1; ring
      have hsum_ge : m ^ (α - 1) ≤ t ^ α + (1 - t) ^ α := by linarith
      have hlog : (α - 1) * Real.log m ≤ Real.log (t ^ α + (1 - t) ^ α) := by
        rw [← Real.log_rpow hm_pos]
        exact Real.log_le_log (Real.rpow_pos_of_pos hm_pos _) hsum_ge
      rw [le_div_iff₀ (by linarith : 0 < 1 - α)]
      nlinarith
    · -- α > 1
      have ht_le : t ^ α ≤ t * m ^ (α - 1) := by
        have hpow : t ^ (α - 1) ≤ m ^ (α - 1) :=
          Real.rpow_le_rpow (le_of_lt ht0) ht_le_m (by linarith)
        calc t ^ α = t ^ ((1 : ℝ) + (α - 1)) := by congr 1; ring
          _ = t * t ^ (α - 1) := by rw [Real.rpow_add ht0, Real.rpow_one]
          _ ≤ t * m ^ (α - 1) := mul_le_mul_of_nonneg_left hpow (le_of_lt ht0)
      have h1t_le : (1 - t) ^ α ≤ (1 - t) * m ^ (α - 1) := by
        have hpow : (1 - t) ^ (α - 1) ≤ m ^ (α - 1) :=
          Real.rpow_le_rpow (by linarith) h1t_le_m (by linarith)
        calc (1 - t) ^ α = (1 - t) ^ ((1 : ℝ) + (α - 1)) := by congr 1; ring
          _ = (1 - t) * (1 - t) ^ (α - 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
          _ ≤ (1 - t) * m ^ (α - 1) := mul_le_mul_of_nonneg_left hpow (by linarith)
      have hsum_le : t ^ α + (1 - t) ^ α ≤ m ^ (α - 1) := by linarith
      have hlog : Real.log (t ^ α + (1 - t) ^ α) ≤ (α - 1) * Real.log m := by
        rw [← Real.log_rpow hm_pos]
        exact Real.log_le_log hsum_pos hsum_le
      rw [le_div_iff_of_neg (by linarith : 1 - α < 0)]
      nlinarith

private lemma renyiH_one_ge_four_log2_aux {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x)) / x ^ 2 ≤ 2 * Real.log 2 := by
  let N : ℝ → ℝ := fun u => -(2 - u) * Real.log (1 - u) - (2 + u) * Real.log (1 + u)
  let N' : ℝ → ℝ := fun u => Real.log (1 - u) - Real.log (1 + u) + 2 * u / (1 - u ^ 2)
  let H : ℝ → ℝ := fun u => ((1 - u) * Real.log (1 - u) + (1 + u) * Real.log (1 + u)) / u ^ 2
  have hN'_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt N' (4 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have h1pu : 1 + u ≠ 0 := by linarith [hu.1]
    have h1u2 : 1 - u ^ 2 ≠ 0 := by
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]; exact mul_ne_zero h1u h1pu
    have hd1 : HasDerivAt (fun v => Real.log (1 - v)) (-1 / (1 - u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).log h1u
      simpa using h
    have hd2 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + u)) u := by
      have h := ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)).log h1pu
      simpa using h
    have hd3 : HasDerivAt (fun v => 2 * v / (1 - v ^ 2))
        ((2 * (1 - u ^ 2) - 2 * u * (-2 * u)) / (1 - u ^ 2) ^ 2) u := by
      have hnum : HasDerivAt (fun v => 2 * v) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun v : ℝ => 1 - v ^ 2) (-2 * u) u := by
        have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        simpa using hsq.const_sub (1 : ℝ)
      exact hnum.div hden h1u2
    have htot := (hd1.sub hd2).add hd3
    convert htot using 1
    field_simp [h1u, h1pu, h1u2]
    ring
  have hN'_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ N' u := by
    have hmono : MonotoneOn N' (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro u hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        exact (hN'_deriv u hu').continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        exact (hN'_deriv u hu').differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        rw [(hN'_deriv u hu').deriv]
        positivity
    intro u hu
    have h0 : N' 0 = 0 := by simp [N']
    rw [← h0]
    exact hmono ⟨le_rfl, zero_lt_one⟩ hu hu.1
  have hN_deriv : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt N (N' u) u := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have h1pu : 1 + u ≠ 0 := by linarith [hu.1]
    have h1u2 : 1 - u ^ 2 ≠ 0 := by
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]; exact mul_ne_zero h1u h1pu
    have hd1 : HasDerivAt (fun v : ℝ => -(2 - v)) 1 u := by
      have h : HasDerivAt (fun v : ℝ => v - 2) 1 u := (hasDerivAt_id u).sub_const 2
      exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => by ring)
    have hd2 : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-1 / (1 - u)) u := by
      simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).log h1u
    have hd3 : HasDerivAt (fun v : ℝ => 2 + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add (2 : ℝ)
    have hd4 : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log h1pu
    have htot := (hd1.mul hd2).sub (hd3.mul hd4)
    convert htot using 1
    dsimp [N']
    field_simp [h1u, h1pu, h1u2]
    ring
  have hN_nonneg : ∀ u ∈ Set.Ico (0 : ℝ) 1, 0 ≤ N u := by
    have hmono : MonotoneOn N (Set.Ico 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      · intro u hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        exact (hN_deriv u hu').continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        exact (hN_deriv u hu').differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ico] at hu
        have hu' : u ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
        rw [(hN_deriv u hu').deriv]
        exact hN'_nonneg u ⟨le_of_lt hu.1, hu.2⟩
    intro u hu
    have h0 : N 0 = 0 := by simp [N]
    rw [← h0]
    exact hmono ⟨le_rfl, zero_lt_one⟩ hu hu.1
  have hH_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt H (N u / u ^ 3) u := by
    intro u hu
    have hu0 : u ≠ 0 := ne_of_gt hu.1
    have h1u : 1 - u ≠ 0 := by linarith [hu.2]
    have h1pu : 1 + u ≠ 0 := by linarith [hu.1]
    have hd1 : HasDerivAt (fun v : ℝ => (1 - v) * Real.log (1 - v)) (-Real.log (1 - u) - 1) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 - v) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun v : ℝ => Real.log (1 - v)) (-1 / (1 - u)) u := by
        simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).log h1u
      convert ha.mul hb using 1
      field_simp [h1u]; ring
    have hd2 : HasDerivAt (fun v : ℝ => (1 + v) * Real.log (1 + v)) (Real.log (1 + u) + 1) u := by
      have ha : HasDerivAt (fun v : ℝ => 1 + v) 1 u := by
        simpa using (hasDerivAt_id u).const_add (1 : ℝ)
      have hb : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
        simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log h1pu
      convert ha.mul hb using 1
      field_simp [h1pu]
    have hd_num := hd1.add hd2
    have hd_den : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    have htot := hd_num.div hd_den (pow_ne_zero 2 hu0)
    convert htot using 1
    dsimp [N]
    field_simp [hu0]
    ring
  have hH_mono : MonotoneOn H (Set.Ioo 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
    · intro u hu
      exact (hH_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      exact (hH_deriv u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ioo] at hu
      rw [(hH_deriv u hu).deriv]
      exact div_nonneg (hN_nonneg u ⟨le_of_lt hu.1, hu.2⟩) (pow_nonneg (le_of_lt hu.1) 3)
  have hH_tendsto : Tendsto H (𝓝[<] 1) (𝓝 (2 * Real.log 2)) := by
    have h1 : Tendsto (fun u : ℝ => (1 - u) * Real.log (1 - u)) (𝓝[<] 1) (𝓝 0) := by
      have hsub : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [sub_self] at hsub
      have hcont := Real.continuous_mul_log.continuousAt (x := (0 : ℝ))
      have hcomp := hcont.tendsto.comp hsub
      simpa [Function.comp_def] using hcomp
    have h2 : Tendsto (fun u : ℝ => (1 + u) * Real.log (1 + u)) (𝓝[<] 1) (𝓝 (2 * Real.log 2)) := by
      have hcont : ContinuousAt (fun u : ℝ => (1 + u) * Real.log (1 + u)) 1 :=
        (continuous_const.add continuous_id).continuousAt.mul
          ((continuous_const.add continuous_id).continuousAt.log (by norm_num))
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun u : ℝ => u ^ 2) (𝓝[<] 1) (𝓝 1) := by
      have hcont : ContinuousAt (fun u : ℝ => u ^ 2) 1 := (continuous_id.pow 2).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htot := (h1.add h2).div h3 (by norm_num)
    rw [zero_add, div_one] at htot
    exact htot
  have h_ev : ∀ᶠ u in 𝓝[<] 1, H x ≤ H u := by
    have hmem : Set.Ioo x 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT hx1
    filter_upwards [hmem] with u hu
    exact hH_mono ⟨hx0, hx1⟩ ⟨lt_trans hx0 hu.1, hu.2⟩ (le_of_lt hu.1)
  exact ge_of_tendsto hH_tendsto h_ev

private lemma renyiH_one_ge_four_log2 {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    4 * Real.log 2 * (t * (1 - t)) ≤ renyiH 1 t := by
  have hnot : ¬ (t ≤ 0 ∨ 1 ≤ t) := by push Not; exact ⟨ht0, ht1⟩
  unfold renyiH
  simp only [hnot, ↓reduceIte]
  by_cases hhalf : t = 1 / 2
  · subst hhalf
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring_nf; linarith
  · set x : ℝ := |1 - 2 * t|
    have hx0 : 0 < x := abs_pos.mpr (by intro h; apply hhalf; linarith)
    have hx1 : x < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hbound := renyiH_one_ge_four_log2_aux hx0 hx1
    have hmul : (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) ≤ 2 * Real.log 2 * x ^ 2 :=
      (div_le_iff₀ (sq_pos_of_pos hx0)).mp hbound
    have hx_sq : x ^ 2 = (1 - 2 * t) ^ 2 := sq_abs (1 - 2 * t)
    have hsym : (1 - x) * Real.log (1 - x) + (1 + x) * Real.log (1 + x) =
        2 * (t * Real.log t + (1 - t) * Real.log (1 - t) + Real.log 2) := by
      have hlog2t : Real.log (2 * t) = Real.log 2 + Real.log t :=
        Real.log_mul (by norm_num) (ne_of_gt ht0)
      have hlog21t : Real.log (2 * (1 - t)) = Real.log 2 + Real.log (1 - t) :=
        Real.log_mul (by norm_num) (by linarith)
      cases le_total (1 - 2 * t) 0 with
      | inl hle =>
        have hx_eq : x = 2 * t - 1 := by dsimp [x]; rw [abs_of_nonpos hle]; ring
        rw [hx_eq, show 1 - (2 * t - 1) = 2 * (1 - t) by ring,
          show 1 + (2 * t - 1) = 2 * t by ring, hlog21t, hlog2t]
        ring
      | inr hle =>
        have hx_eq : x = 1 - 2 * t := by dsimp [x]; rw [abs_of_nonneg hle]
        rw [hx_eq, show 1 - (1 - 2 * t) = 2 * t by ring,
          show 1 + (1 - 2 * t) = 2 * (1 - t) by ring, hlog2t, hlog21t]
        ring
    rw [hsym, hx_sq] at hmul
    nlinarith

private lemma renyiH_antitone {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hle : α₁ ≤ α₂) :
    renyiH α₂ t ≤ renyiH α₁ t := by
  have hnot : ¬ (t ≤ 0 ∨ 1 ≤ t) := by push Not; exact ⟨ht0, ht1⟩
  let a : ℝ := Real.log t
  let b : ℝ := Real.log (1 - t)
  let ψ : ℝ → ℝ := fun α => Real.log (Real.exp (α * a) + Real.exp (α * b))
  let ψ' : ℝ → ℝ := fun α =>
    (a * Real.exp (α * a) + b * Real.exp (α * b)) / (Real.exp (α * a) + Real.exp (α * b))
  have hden_pos : ∀ α : ℝ, 0 < Real.exp (α * a) + Real.exp (α * b) := fun α => by positivity
  have hψ_eq : ∀ α : ℝ, ψ α = Real.log (t ^ α + (1 - t) ^ α) := fun α => by
    dsimp [ψ, a, b]
    rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos (by linarith : 0 < 1 - t)]
    ring_nf
  have hψ_one : ψ 1 = 0 := by
    rw [hψ_eq 1, Real.rpow_one, Real.rpow_one, add_sub_cancel, Real.log_one]
  have hψ'_one : ψ' 1 = -renyiH 1 t := by
    unfold renyiH
    simp only [hnot, ↓reduceIte]
    dsimp [ψ', a, b]
    rw [one_mul, one_mul, Real.exp_log ht0, Real.exp_log (by linarith : 0 < 1 - t)]
    have : t + (1 - t) = 1 := by ring
    rw [this, div_one]; ring
  have hψ_deriv : ∀ α : ℝ, HasDerivAt ψ (ψ' α) α := by
    intro α
    have hd1 : HasDerivAt (fun u => Real.exp (u * a)) (Real.exp (α * a) * a) α := by
      have h := ((hasDerivAt_id α).mul_const a).exp
      simpa using h
    have hd2 : HasDerivAt (fun u => Real.exp (u * b)) (Real.exp (α * b) * b) α := by
      have h := ((hasDerivAt_id α).mul_const b).exp
      simpa using h
    have htot := (hd1.add hd2).log (ne_of_gt (hden_pos α))
    convert htot using 1
    dsimp [ψ']; ring
  have hψ'_deriv : ∀ α : ℝ,
      HasDerivAt ψ'
        (Real.exp (α * a) * Real.exp (α * b) * (a - b) ^ 2 /
          (Real.exp (α * a) + Real.exp (α * b)) ^ 2) α := by
    intro α
    have hd1 : HasDerivAt (fun u => Real.exp (u * a)) (Real.exp (α * a) * a) α := by
      simpa using ((hasDerivAt_id α).mul_const a).exp
    have hd2 : HasDerivAt (fun u => Real.exp (u * b)) (Real.exp (α * b) * b) α := by
      simpa using ((hasDerivAt_id α).mul_const b).exp
    have hnum := (hd1.const_mul a).add (hd2.const_mul b)
    have hden := hd1.add hd2
    have htot := hnum.div hden (ne_of_gt (hden_pos α))
    convert htot using 1
    simp only [Pi.add_apply]
    ring
  have hψ'_mono : Monotone ψ' := by
    apply monotone_of_deriv_nonneg
    · exact fun α => (hψ'_deriv α).differentiableAt
    · intro α; rw [(hψ'_deriv α).deriv]; positivity
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    apply MonotoneOn.convexOn_of_deriv convex_univ
    · exact (continuous_iff_continuousAt.mpr fun α => (hψ_deriv α).continuousAt).continuousOn
    · exact fun α _ => (hψ_deriv α).differentiableAt.differentiableWithinAt
    · intro x _ y _ hxy
      rw [(hψ_deriv x).deriv, (hψ_deriv y).deriv]
      exact hψ'_mono hxy
  have hrenyi_neg_slope : ∀ α : ℝ, α ≠ 1 → renyiH α t = -slope ψ 1 α := by
    intro α hα1
    unfold renyiH
    simp only [hnot, hα1, ↓reduceIte]
    rw [slope_def_field, hψ_one, sub_zero, hψ_eq α]
    have hne : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
    have hne' : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
    field_simp [hne, hne']
    ring
  have hslope_le_deriv : ∀ α : ℝ, α < 1 → slope ψ 1 α ≤ ψ' 1 := by
    intro α hα
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hα
      (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => hψ_deriv u)
    have hsl : slope ψ 1 α = ψ' c := by
      rw [slope_comm, slope_def_field, hceq]
    rw [hsl]
    exact hψ'_mono (le_of_lt hc.2)
  have hderiv_le_slope : ∀ α : ℝ, 1 < α → ψ' 1 ≤ slope ψ 1 α := by
    intro α hα
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope ψ ψ' hα
      (fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt)
      (fun u _ => hψ_deriv u)
    have hsl : slope ψ 1 α = ψ' c := by
      rw [slope_def_field, hceq]
    rw [hsl]
    exact hψ'_mono (le_of_lt hc.1)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · by_cases h1 : α₁ = 1
    · subst h1
      rw [hrenyi_neg_slope α₂ (ne_of_gt hlt)]
      have := hderiv_le_slope α₂ hlt
      linarith [hψ'_one]
    · by_cases h2 : α₂ = 1
      · subst h2
        rw [hrenyi_neg_slope α₁ (ne_of_lt hlt)]
        have := hslope_le_deriv α₁ hlt
        linarith [hψ'_one]
      · rw [hrenyi_neg_slope α₁ h1, hrenyi_neg_slope α₂ h2, slope_def_field, slope_def_field]
        have hsec := hψ_conv.secant_mono (Set.mem_univ 1) (Set.mem_univ α₁) (Set.mem_univ α₂)
          h1 h2 hle
        linarith

theorem entropy_pointwise_bounds_proof {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∀ α : ℝ, 0 < α → renyiHInf t ≤ renyiH α t) ∧
    (∀ α : ℝ, 0 < α → t * (1 - t) ≤ renyiH α t) ∧
    (t * (1 - t) ≤ renyiHInf t) ∧
    (4 * Real.log 2 * (t * (1 - t)) ≤ renyiH 1 t) ∧
    (∀ α₁ α₂ : ℝ, 0 < α₁ → α₁ ≤ α₂ → renyiH α₂ t ≤ renyiH α₁ t) := by
  by_cases hbd : t ≤ 0 ∨ 1 ≤ t
  · have ht01 : t = 0 ∨ t = 1 := by
      rcases hbd with h | h
      · left; linarith [ht.1]
      · right; linarith [ht.2]
    have hvar0 : t * (1 - t) = 0 := by rcases ht01 with rfl | rfl <;> ring
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro α _; simp [renyiHInf, renyiH, hbd]
    · intro α _; simp [renyiH, hbd, hvar0]
    · simp [renyiHInf, hbd, hvar0]
    · simp [renyiH, hbd, hvar0]
    · intro α₁ α₂ _ _; simp [renyiH, hbd]
  · push Not at hbd
    have h1 : ∀ α : ℝ, 0 < α → renyiHInf t ≤ renyiH α t :=
      fun α hα => renyiHInf_le_renyiH hbd.1 hbd.2 hα
    have h3 := renyiHInf_ge_var hbd.1 hbd.2
    refine ⟨h1, fun α hα => le_trans h3 (h1 α hα), h3,
      renyiH_one_ge_four_log2 hbd.1 hbd.2,
      fun α₁ α₂ hα₁ hle => renyiH_antitone hbd.1 hbd.2 hα₁ hle⟩

/-! ### 2. Corollary 1.2 (`ad:cor:fermions`) -/

theorem corollary_1_2_proof (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (A B : Set (Rd d)),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        MeasurableSet B → 0 < volume B → volume B ≠ ⊤ →
        1 ≤ X_cont A B →
        ∀ (sd : ContinuumSpectralData A B),
          c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B) ≤
            V_cont A B ∧
          (∀ α : ℝ, 0 < α →
            ENNReal.ofReal (V_cont A B) ≤ S_alpha_ennreal sd.lam α ∧
            ENNReal.ofReal
              (c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) ≤
              S_alpha_ennreal sd.lam α) ∧
          (ENNReal.ofReal (V_cont A B) ≤ S_inf_ennreal sd.lam ∧
            ENNReal.ofReal
              (c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) ≤
              S_inf_ennreal sd.lam) ∧
          ENNReal.ofReal (4 * Real.log 2 * V_cont A B) ≤ S_alpha_ennreal sd.lam 1 := by
  obtain ⟨c_d, hc_pos, hthm⟩ := theorem_1_1_proof d hd
  refine ⟨c_d, hc_pos, fun A B hAm hA0 hAtop hBm hB0 hBtop hX1 sd => ?_⟩
  have hV := (hthm A B hAm hA0 hAtop hBm hB0 hBtop).1 hX1
  have hvar_nn : ∀ k : ℕ, 0 ≤ sd.lam k * (1 - sd.lam k) := fun k =>
    mul_nonneg (sd.mem_Icc k).1 (sub_nonneg.mpr (sd.mem_Icc k).2)
  have hvar_summ : Summable (fun k : ℕ => sd.lam k * (1 - sd.lam k)) := by
    refine Summable.of_nonneg_of_le hvar_nn (fun k => ?_) sd.summable_lam
    have h1 := (sd.mem_Icc k).1
    have h2 := (sd.mem_Icc k).2
    nlinarith
  have hV_enn : ENNReal.ofReal (V_cont A B) =
      ∑' k : ℕ, ENNReal.ofReal (sd.lam k * (1 - sd.lam k)) := by
    rw [← sd.tsum_var, ENNReal.ofReal_tsum_of_nonneg hvar_nn hvar_summ]
  have hS_inf : ENNReal.ofReal (V_cont A B) ≤ S_inf_ennreal sd.lam := by
    rw [hV_enn]
    refine ENNReal.tsum_le_tsum fun k => ?_
    exact ENNReal.ofReal_le_ofReal (entropy_pointwise_bounds_proof (sd.mem_Icc k)).2.2.1
  have hS_alpha : ∀ α : ℝ, 0 < α → ENNReal.ofReal (V_cont A B) ≤ S_alpha_ennreal sd.lam α := by
    intro α hα
    rw [hV_enn]
    refine ENNReal.tsum_le_tsum fun k => ?_
    exact ENNReal.ofReal_le_ofReal ((entropy_pointwise_bounds_proof (sd.mem_Icc k)).2.1 α hα)
  have hS_one : ENNReal.ofReal (4 * Real.log 2 * V_cont A B) ≤ S_alpha_ennreal sd.lam 1 := by
    have h4log2_nn : 0 ≤ 4 * Real.log 2 := by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hmul_eq : ENNReal.ofReal (4 * Real.log 2 * V_cont A B) =
        ∑' k : ℕ, ENNReal.ofReal (4 * Real.log 2 * (sd.lam k * (1 - sd.lam k))) := by
      rw [← sd.tsum_var, ← tsum_mul_left,
        ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg h4log2_nn (hvar_nn k))
          (hvar_summ.mul_left _)]
    rw [hmul_eq]
    refine ENNReal.tsum_le_tsum fun k => ?_
    exact ENNReal.ofReal_le_ofReal (entropy_pointwise_bounds_proof (sd.mem_Icc k)).2.2.2.1
  refine ⟨hV, fun α hα => ⟨hS_alpha α hα, le_trans (ENNReal.ofReal_le_ofReal hV) (hS_alpha α hα)⟩,
    ⟨hS_inf, le_trans (ENNReal.ofReal_le_ofReal hV) hS_inf⟩, hS_one⟩

/-! ### 3. Corollary 1.3 (`ad:cor:clt`) -/

private lemma isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  constructor
  unfold bernoulliBoolMeasure
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2), add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_bernoulliBoolMeasure {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (g : Bool → ℝ) :
    ∫ b : Bool, g b ∂(bernoulliBoolMeasure p) = p * g true + (1 - p) * g false := by
  unfold bernoulliBoolMeasure
  have : IsFiniteMeasure (ENNReal.ofReal p • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • Measure.dirac false) := ⟨by simp⟩
  have h1 : Integrable g (ENNReal.ofReal p • Measure.dirac true) :=
    Integrable.of_finite
  have h2 : Integrable g (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    Integrable.of_finite
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hp.2)]

private lemma continuous_stdNormalCDF : Continuous stdNormalCDF := by
  have hμ : ProbabilityTheory.gaussianReal 0 1 =
      volume.withDensity (fun x => ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x)) := by
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0)]
    rfl
  have hpdf_int : Integrable (ProbabilityTheory.gaussianPDFReal 0 1) volume :=
    ProbabilityTheory.integrable_gaussianPDFReal 0 1
  have hpdf_nn : ∀ x, 0 ≤ ProbabilityTheory.gaussianPDFReal 0 1 x :=
    fun x => ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x
  have hcdf_eq : ∀ x : ℝ,
      stdNormalCDF x =
        (∫ t in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t) +
          ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
    intro x
    have h1 : stdNormalCDF x = ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
      unfold stdNormalCDF
      rw [Measure.real, hμ, withDensity_apply _ measurableSet_Iic,
        ← integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall hpdf_nn) hpdf_int.aestronglyMeasurable.restrict]
    rw [h1]
    have hsplit : (∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t) -
        (∫ t in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t) =
        ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
      rcases le_total 0 x with hle | hle
      · rw [intervalIntegral.integral_of_le hle]
        have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 x) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
        have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioc 0 x = Set.Iic x := Set.Iic_union_Ioc_eq_Iic hle
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hpdf_int.integrableOn
          hpdf_int.integrableOn]
        ring
      · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hle]
        have hdisj : Disjoint (Set.Iic x) (Set.Ioc x (0 : ℝ)) :=
          Set.disjoint_left.mpr fun t ht1 ht2 => not_lt.mpr ht1 ht2.1
        have hunion : Set.Iic x ∪ Set.Ioc x (0 : ℝ) = Set.Iic (0 : ℝ) :=
          Set.Iic_union_Ioc_eq_Iic hle
        rw [← hunion, setIntegral_union hdisj measurableSet_Ioc hpdf_int.integrableOn
          hpdf_int.integrableOn]
        ring
    linarith
  have hcont_prim : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t) :=
    intervalIntegral.continuous_primitive (fun a b => hpdf_int.intervalIntegrable) 0
  have heq : stdNormalCDF = fun x =>
      (∫ t in Set.Iic (0 : ℝ), ProbabilityTheory.gaussianPDFReal 0 1 t) +
        ∫ t in (0 : ℝ)..x, ProbabilityTheory.gaussianPDFReal 0 1 t := funext hcdf_eq
  rw [heq]
  exact continuous_const.add hcont_prim

theorem corollary_1_3_proof (d : ℕ) (hd : 1 ≤ d) (hBE : BerryEsseenBound6) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (A B : Set (Rd d)),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        MeasurableSet B → 0 < volume B → volume B ≠ ⊤ →
        1 ≤ X_cont A B →
        ∀ (sd : ContinuumSpectralData A B) (F_N : ℝ → ℝ),
          HKPVParticleLaw sd.lam F_N →
          0 < V_cont A B ∧
          (∀ x : ℝ,
            |F_N (X_cont A B + x * Real.sqrt (V_cont A B)) - stdNormalCDF x| ≤
              6 / Real.sqrt (V_cont A B)) ∧
          sSup (Set.range fun x : ℝ =>
            |F_N (X_cont A B + x * Real.sqrt (V_cont A B)) - stdNormalCDF x|) ≤
            6 / Real.sqrt (V_cont A B) ∧
          6 / Real.sqrt (V_cont A B) ≤
            C_d / Real.sqrt
              ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) := by
  obtain ⟨c_d, hc_pos, hthm⟩ := theorem_1_1_proof d hd
  refine ⟨6 / Real.sqrt c_d, by positivity, fun A B hAm hA0 hAtop hBm hB0 hBtop hX1 sd F_N hHKPV => ?_⟩
  have hV_lb := (hthm A B hAm hA0 hAtop hBm hB0 hBtop).1 hX1
  have hlog_pos : 0 < Real.log (2 + X_cont A B) := Real.log_pos (by linarith)
  have hXpow_pos : 0 < (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hV_pos : 0 < V_cont A B := lt_of_lt_of_le (by positivity) hV_lb
  have hvar_nn : ∀ k : ℕ, 0 ≤ sd.lam k * (1 - sd.lam k) := fun k =>
    mul_nonneg (sd.mem_Icc k).1 (sub_nonneg.mpr (sd.mem_Icc k).2)
  have hvar_summ : Summable (fun k : ℕ => sd.lam k * (1 - sd.lam k)) := by
    refine Summable.of_nonneg_of_le hvar_nn (fun k => ?_) sd.summable_lam
    have h1 := (sd.mem_Icc k).1
    have h2 := (sd.mem_Icc k).2
    nlinarith
  -- Partial sums μ_n → X and V_n → V
  let μ : ℕ → ℝ := fun n => ∑ i : Fin n, sd.lam i.1
  let V : ℕ → ℝ := fun n => ∑ i : Fin n, sd.lam i.1 * (1 - sd.lam i.1)
  have hμ_tendsto : Tendsto μ atTop (𝓝 (X_cont A B)) := by
    have h := sd.summable_lam.hasSum.tendsto_sum_nat
    rw [sd.tsum_lam] at h
    simpa [μ, Fin.sum_univ_eq_sum_range] using h
  have hV_tendsto : Tendsto V atTop (𝓝 (V_cont A B)) := by
    have h := hvar_summ.hasSum.tendsto_sum_nat
    rw [sd.tsum_var] at h
    have heq : V = fun n => ∑ k ∈ Finset.range n, sd.lam k * (1 - sd.lam k) := by
      ext n; dsimp [V]
      exact Fin.sum_univ_eq_sum_range (fun k => sd.lam k * (1 - sd.lam k)) n
    rwa [heq]
  have hpt : ∀ x : ℝ,
      |F_N (X_cont A B + x * Real.sqrt (V_cont A B)) - stdNormalCDF x| ≤
        6 / Real.sqrt (V_cont A B) := by
    intro x
    set t : ℝ := X_cont A B + x * Real.sqrt (V_cont A B)
    let x_seq : ℕ → ℝ := fun n => (t - μ n) / Real.sqrt (V n)
    have hsqrtV_tendsto : Tendsto (fun n => Real.sqrt (V n)) atTop (𝓝 (Real.sqrt (V_cont A B))) :=
      (Real.continuous_sqrt.tendsto _).comp hV_tendsto
    have hx_tendsto : Tendsto x_seq atTop (𝓝 x) := by
      have hnum : Tendsto (fun n => t - μ n) atTop (𝓝 (t - X_cont A B)) :=
        tendsto_const_nhds.sub hμ_tendsto
      have hdiv := hnum.div hsqrtV_tendsto (ne_of_gt (Real.sqrt_pos.mpr hV_pos))
      have heq : (t - X_cont A B) / Real.sqrt (V_cont A B) = x := by
        dsimp [t]
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hV_pos)]
        ring
      rwa [heq] at hdiv
    have hCDF_tendsto : Tendsto (fun n => stdNormalCDF (x_seq n)) atTop (𝓝 (stdNormalCDF x)) :=
      (continuous_stdNormalCDF.tendsto x).comp hx_tendsto
    have hFN_tendsto := hHKPV t
    have hlhs_tendsto : Tendsto
        (fun n => |(indepBernoulliMeasure n sd.lam).real
          {ω | ∑ i : Fin n, bernoulliRV i ω ≤ t} - stdNormalCDF (x_seq n)|)
        atTop (𝓝 |F_N t - stdNormalCDF x|) :=
      (hFN_tendsto.sub hCDF_tendsto).abs
    have hrhs_tendsto : Tendsto (fun n => 6 / Real.sqrt (V n)) atTop
        (𝓝 (6 / Real.sqrt (V_cont A B))) :=
      tendsto_const_nhds.div hsqrtV_tendsto (ne_of_gt (Real.sqrt_pos.mpr hV_pos))
    have hV_ev : ∀ᶠ n in atTop, 0 < V n := hV_tendsto.eventually (lt_mem_nhds hV_pos)
    have h_ev : ∀ᶠ n in atTop,
        |(indepBernoulliMeasure n sd.lam).real
          {ω | ∑ i : Fin n, bernoulliRV i ω ≤ t} - stdNormalCDF (x_seq n)| ≤
          6 / Real.sqrt (V n) := by
      filter_upwards [hV_ev] with n hVn_pos
      have : ∀ i : Fin n, IsProbabilityMeasure (bernoulliBoolMeasure (sd.lam i.1)) :=
        fun i => isProbabilityMeasure_bernoulliBoolMeasure (sd.mem_Icc i.1)
      have : IsProbabilityMeasure (indepBernoulliMeasure n sd.lam) := by
        unfold indepBernoulliMeasure; infer_instance
      let Y : Fin n → (Fin n → Bool) → ℝ := fun i ω => bernoulliRV i ω - sd.lam i.1
      have hY_meas : ∀ i : Fin n, Measurable (Y i) := fun _ => measurable_of_finite _
      have hY_indep : ProbabilityTheory.iIndepFun Y (indepBernoulliMeasure n sd.lam) := by
        have hcoord : ProbabilityTheory.iIndepFun (fun i (ω : Fin n → Bool) => ω i)
            (indepBernoulliMeasure n sd.lam) := by
          unfold indepBernoulliMeasure
          exact ProbabilityTheory.iIndepFun_pi fun i => aemeasurable_id
        exact hcoord.comp (fun i b => (if b then (1 : ℝ) else 0) - sd.lam i.1)
          (fun _ => measurable_of_finite _)
      have hmarg : ∀ (i : Fin n) (g : Bool → ℝ),
          ∫ ω, g (ω i) ∂(indepBernoulliMeasure n sd.lam) =
            sd.lam i.1 * g true + (1 - sd.lam i.1) * g false := by
        intro i g
        have hmp : MeasurePreserving (Function.eval i) (indepBernoulliMeasure n sd.lam)
            (bernoulliBoolMeasure (sd.lam i.1)) :=
          MeasureTheory.measurePreserving_eval (fun j : Fin n => bernoulliBoolMeasure (sd.lam j.1)) i
        have heq_int : ∫ ω, g (ω i) ∂(indepBernoulliMeasure n sd.lam) =
            ∫ b, g b ∂(bernoulliBoolMeasure (sd.lam i.1)) := by
          rw [← hmp.map_eq,
            integral_map (measurable_pi_apply i).aemeasurable (measurable_of_finite g).aestronglyMeasurable]
        rw [heq_int, integral_bernoulliBoolMeasure (sd.mem_Icc i.1) g]
      have hY_mean : ∀ i : Fin n, ∫ ω, Y i ω ∂(indepBernoulliMeasure n sd.lam) = 0 := by
        intro i
        have := hmarg i (fun b => (if b then (1 : ℝ) else 0) - sd.lam i.1)
        dsimp [Y, bernoulliRV]
        rw [this]; simp; ring
      have hY_var : ∀ i : Fin n,
          ∫ ω, (Y i ω) ^ 2 ∂(indepBernoulliMeasure n sd.lam) = sd.lam i.1 * (1 - sd.lam i.1) := by
        intro i
        have := hmarg i (fun b => ((if b then (1 : ℝ) else 0) - sd.lam i.1) ^ 2)
        dsimp [Y, bernoulliRV]
        rw [this]; simp; ring
      have hY_cube_le : ∀ i : Fin n,
          ∫ ω, |Y i ω| ^ 3 ∂(indepBernoulliMeasure n sd.lam) ≤ sd.lam i.1 * (1 - sd.lam i.1) := by
        intro i
        have := hmarg i (fun b => |(if b then (1 : ℝ) else 0) - sd.lam i.1| ^ 3)
        dsimp [Y, bernoulliRV]
        rw [this]
        have hp0 := (sd.mem_Icc i.1).1
        have hp1 := (sd.mem_Icc i.1).2
        simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg,
          abs_of_nonneg (sub_nonneg.mpr hp1), abs_of_nonneg hp0]
        have hfactor : sd.lam i.1 * (1 - sd.lam i.1) ^ 3 + (1 - sd.lam i.1) * (sd.lam i.1) ^ 3 =
            sd.lam i.1 * (1 - sd.lam i.1) * ((1 - sd.lam i.1) ^ 2 + (sd.lam i.1) ^ 2) := by ring
        have hsq : (1 - sd.lam i.1) ^ 2 + (sd.lam i.1) ^ 2 ≤ 1 := by nlinarith
        rw [hfactor]
        nlinarith [mul_nonneg hp0 (sub_nonneg.mpr hp1)]
      have hVn_eq : V n = ∑ i : Fin n, ∫ ω, (Y i ω) ^ 2 ∂(indepBernoulliMeasure n sd.lam) := by
        dsimp [V]
        exact Finset.sum_congr rfl fun i _ => (hY_var i).symm
      have hbe := hBE (indepBernoulliMeasure n sd.lam) n Y hY_meas hY_indep hY_mean
        (fun _ => Integrable.of_finite) (V n) hVn_eq hVn_pos (x_seq n)
      have hset_eq : {ω : Fin n → Bool | (∑ i : Fin n, Y i ω) / Real.sqrt (V n) ≤ x_seq n} =
          {ω : Fin n → Bool | ∑ i : Fin n, bernoulliRV i ω ≤ t} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Y, x_seq, Finset.sum_sub_distrib]
        rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hVn_pos)]
        dsimp [μ]; constructor <;> intro h <;> linarith
      rw [hset_eq] at hbe
      have hcube_sum : ∑ i : Fin n, ∫ ω, |Y i ω| ^ 3 ∂(indepBernoulliMeasure n sd.lam) ≤ V n :=
        Finset.sum_le_sum fun i _ => hY_cube_le i
      have hV_rpow : V n / (V n) ^ ((3 : ℝ) / 2) = 1 / Real.sqrt (V n) := by
        rw [Real.sqrt_eq_rpow]
        have h32 : (V n) ^ ((3 : ℝ) / 2) = V n * (V n) ^ ((1 : ℝ) / 2) := by
          conv_rhs => arg 1; rw [← Real.rpow_one (V n)]
          rw [← Real.rpow_add hVn_pos]; congr 1; norm_num
        rw [h32]
        field_simp [ne_of_gt hVn_pos, ne_of_gt (Real.rpow_pos_of_pos hVn_pos ((1 : ℝ) / 2))]
      calc |(indepBernoulliMeasure n sd.lam).real
            {ω | ∑ i : Fin n, bernoulliRV i ω ≤ t} - stdNormalCDF (x_seq n)|
          ≤ 6 * (∑ i : Fin n, ∫ ω, |Y i ω| ^ 3 ∂(indepBernoulliMeasure n sd.lam)) /
              (V n) ^ ((3 : ℝ) / 2) := hbe
        _ ≤ 6 * V n / (V n) ^ ((3 : ℝ) / 2) := by gcongr
        _ = 6 * (V n / (V n) ^ ((3 : ℝ) / 2)) := by ring
        _ = 6 / Real.sqrt (V n) := by rw [hV_rpow]; ring
    exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto h_ev
  refine ⟨hV_pos, hpt, ?_, ?_⟩
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro y ⟨x, rfl⟩
    exact hpt x
  · have hsqrt_lb : Real.sqrt c_d *
        Real.sqrt ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) ≤
        Real.sqrt (V_cont A B) := by
      rw [← Real.sqrt_mul (le_of_lt hc_pos), ← mul_assoc]
      exact Real.sqrt_le_sqrt hV_lb
    have hdenom_pos : 0 < Real.sqrt c_d *
        Real.sqrt ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) := by
      positivity
    calc 6 / Real.sqrt (V_cont A B)
        ≤ 6 / (Real.sqrt c_d *
            Real.sqrt ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B))) :=
          div_le_div_of_nonneg_left (by norm_num) hdenom_pos hsqrt_lb
      _ = (6 / Real.sqrt c_d) /
            Real.sqrt ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)) := by
          ring

end FreeFermionEntanglement.Proofs.EntropyAndCLT
