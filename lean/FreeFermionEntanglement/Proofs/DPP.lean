/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.Proofs.ContinuumFourier
public import FreeFermionEntanglement.Proofs.Theorem11
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proof of Corollary 1.4 (`ad:cor:dpp`) — Determinantal Point Processes (UNCONDITIONAL)
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.DPP

open MeasureTheory Set
open FreeFermionEntanglement.Proofs.ContinuumFourier
open FreeFermionEntanglement.Proofs.Theorem11
open scoped RealInnerProductSpace ENNReal

/-- Elementary bound: for `d ≥ 1` and `X ≥ 1`, `X^{1 - 1/d} log(2 + X) ≤ (2 + d) * X`. -/
private lemma rpow_log_le_linear {d : ℕ} (hd : 1 ≤ d) {X : ℝ} (hX : 1 ≤ X) :
    X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X) ≤ (2 + (d : ℝ)) * X := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXpos : 0 < X := by linarith
  have hX1d_ge1 : 1 ≤ X ^ ((1 : ℝ) / (d : ℝ)) := Real.one_le_rpow hX (by positivity)
  have hlogX : Real.log X ≤ (d : ℝ) * X ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 : Real.log (X ^ ((1 : ℝ) / (d : ℝ))) ≤ X ^ ((1 : ℝ) / (d : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hX1d_ge1)
      linarith
    rw [Real.log_rpow hXpos] at h1
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hd_pos)
    have hmul : (d : ℝ) * ((1 : ℝ) / (d : ℝ) * Real.log X) = Real.log X := by
      field_simp [ne_of_gt hd_pos]
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hlog2X : Real.log (2 + X) ≤ (2 + (d : ℝ)) * X ^ ((1 : ℝ) / (d : ℝ)) := by
    have h1 : Real.log (2 + X) ≤ Real.log (3 * X) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt hXpos)] at h1
    nlinarith
  have hpow_mul : X ^ (1 - (1 : ℝ) / (d : ℝ)) * X ^ ((1 : ℝ) / (d : ℝ)) = X := by
    rw [← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
  calc X ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X)
      ≤ X ^ (1 - (1 : ℝ) / (d : ℝ)) * ((2 + (d : ℝ)) * X ^ ((1 : ℝ) / (d : ℝ))) := by gcongr
    _ = (2 + (d : ℝ)) * (X ^ (1 - (1 : ℝ) / (d : ℝ)) * X ^ ((1 : ℝ) / (d : ℝ))) := by ring
    _ = (2 + (d : ℝ)) * X := by rw [hpow_mul]

/-- Layer-cake representation of a number `u ∈ [0, 1]` on `Ioo (0 : ℝ) 1`. -/
private lemma layer_cake_real {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ∫ t in Set.Ioo (0 : ℝ) 1, (if t < u then (1 : ℝ) else 0) = u := by
  have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio u = Set.Ioo 0 u := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
    constructor
    · rintro ⟨⟨h0, _⟩, htu⟩; exact ⟨h0, htu⟩
    · rintro ⟨h0, htu⟩; exact ⟨⟨h0, lt_of_lt_of_le htu hu1⟩, htu⟩
  have hfunc : (fun t : ℝ => if t < u then (1 : ℝ) else 0) =
      Set.indicator (Set.Iio u) (fun _ => (1 : ℝ)) := by
    ext t; simp [Set.indicator]
  rw [hfunc, setIntegral_indicator measurableSet_Iio,
    hset, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

/-- Cauchy–Schwarz in `ℝ≥0∞` on `Ioo (0 : ℝ) 1`:
`‖∫ t in Ioo 0 1, f t‖² ≤ ∫⁻ t in Ioo 0 1, ofReal (‖f t‖²)`. -/
private lemma norm_integral_Ioo_sq_le_lintegral {f : ℝ → ℂ}
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1)) :
    ENNReal.ofReal (‖∫ t in Set.Ioo (0 : ℝ) 1, f t‖ ^ 2) ≤
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖f t‖ ^ 2) := by
  by_cases htop : ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖f t‖ ^ 2) = ⊤
  · rw [htop]; exact le_top
  · have hmeas : AEStronglyMeasurable (fun t => ‖f t‖ ^ 2) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      hf.aestronglyMeasurable.norm.pow 2
    have hsq_int : IntegrableOn (fun t => ‖f t‖ ^ 2) (Set.Ioo (0 : ℝ) 1) := by
      refine ⟨hmeas, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact lt_top_iff_ne_top.mpr htop
    have hvol : volume.real (Set.Ioo (0 : ℝ) 1) = 1 := by
      rw [Measure.real, Real.volume_Ioo]; norm_num
    have hvol_fin : volume (Set.Ioo (0 : ℝ) 1) ≠ ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    set c : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖
    have hdiff_nn : 0 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (‖f t‖ - c) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    have h_expand : ∫ t in Set.Ioo (0 : ℝ) 1, (‖f t‖ - c) ^ 2 =
        (∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖ ^ 2) - c ^ 2 := by
      have h1 : (fun t : ℝ => (‖f t‖ - c) ^ 2) =
          fun t => ‖f t‖ ^ 2 - 2 * c * ‖f t‖ + c ^ 2 := by ext t; ring
      rw [h1]
      have hconst : IntegrableOn (fun _ : ℝ => c ^ 2) (Set.Ioo (0 : ℝ) 1) :=
        integrableOn_const (hs := hvol_fin)
      have hlin : IntegrableOn (fun t : ℝ => 2 * c * ‖f t‖) (Set.Ioo (0 : ℝ) 1) :=
        hf.norm.const_mul (2 * c)
      have hsub : IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2 - 2 * c * ‖f t‖) (Set.Ioo (0 : ℝ) 1) :=
        hsq_int.sub hlin
      rw [integral_add hsub hconst, integral_sub hsq_int hlin,
        integral_const_mul, setIntegral_const, smul_eq_mul, hvol]
      dsimp [c]; ring
    have hcs : c ^ 2 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖ ^ 2 := by linarith
    have hnorm : ‖∫ t in Set.Ioo (0 : ℝ) 1, f t‖ ≤ c := norm_integral_le_integral_norm _
    have hsq_le : ‖∫ t in Set.Ioo (0 : ℝ) 1, f t‖ ^ 2 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, ‖f t‖ ^ 2 :=
      le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hcs
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hsq_le

/-- Identity `X_cont A B - V_cont A B = (2π)^{-2d} ∫_A ∫_A |𝟏̂_B(y - x)|² dx dy`. -/
private lemma TrT2_cont_eq {d : ℕ} {A B : Set (Rd d)}
    (hAm : MeasurableSet A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hBtop : volume B ≠ ⊤) :
    ((2 * Real.pi) ^ (2 * d))⁻¹ * ∫ y in A, ∫ x in A, ‖hatInd_cont B (y - x)‖ ^ 2 =
      X_cont A B - V_cont A B := by
  have hpl := plancherel_ind_cont hBm hBtop
  have h2pi_d : 0 < (2 * Real.pi) ^ d := by positivity
  have h2pi_2d : 0 < (2 * Real.pi) ^ (2 * d) := by positivity
  have hinner : ∀ y : Rd d,
      (∫ x in A, ‖hatInd_cont B (y - x)‖ ^ 2) + (∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2) =
        (2 * Real.pi) ^ d * volume.real B := by
    intro y
    have hshift : Integrable (fun x : Rd d => ‖hatInd_cont B (y - x)‖ ^ 2) volume :=
      hpl.1.comp_sub_left y
    rw [integral_add_compl hAm hshift, integral_sub_left_eq_self (fun h => ‖hatInd_cont B h‖ ^ 2) volume y,
      hpl.2]
  have h_le : ∀ y : Rd d, ∫ x in A, ‖hatInd_cont B (y - x)‖ ^ 2 ≤ (2 * Real.pi) ^ d * volume.real B := by
    intro y
    have hnn : 0 ≤ ∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith [hinner y]
  have h_le_c : ∀ y : Rd d, ∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2 ≤ (2 * Real.pi) ^ d * volume.real B := by
    intro y
    have hnn : 0 ≤ ∫ x in A, ‖hatInd_cont B (y - x)‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith [hinner y]
  have hmeas_hat : Measurable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2) := by
    have hcont : Continuous (hatInd_cont B) := by
      unfold hatInd_cont
      refine continuous_of_dominated
        (bound := fun _ : Rd d => (1 : ℝ))
        (fun h => by
          have : Continuous (fun p : Rd d => Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))) :=
            Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_id.inner continuous_const))).neg)
          exact this.aestronglyMeasurable)
        (fun h => Filter.Eventually.of_forall fun p => by
          rw [show -(Complex.I * (inner ℝ p h : ℂ)) = ((-inner ℝ p h : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I])
        (integrableOn_const (hs := hBtop))
        (Filter.Eventually.of_forall fun p =>
          Complex.continuous_exp.comp
            ((continuous_const.mul (Complex.continuous_ofReal.comp
              (continuous_const.inner continuous_id))).neg))
    exact (hcont.norm.pow 2).measurable
  have hIntA : IntegrableOn (fun y : Rd d => ∫ x in A, ‖hatInd_cont B (y - x)‖ ^ 2) A := by
    refine (integrableOn_const (C := (2 * Real.pi) ^ d * volume.real B) (hs := hAtop)).mono' ?_ ?_
    · exact (hmeas_hat.comp measurable_sub).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact h_le y
  have hIntAc : IntegrableOn (fun y : Rd d => ∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2) A := by
    refine (integrableOn_const (C := (2 * Real.pi) ^ d * volume.real B) (hs := hAtop)).mono' ?_ ?_
    · exact (hmeas_hat.comp measurable_sub).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
      exact h_le_c y
  have hsum : (∫ y in A, ∫ x in A, ‖hatInd_cont B (y - x)‖ ^ 2) +
      (∫ y in A, ∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2) =
      volume.real A * ((2 * Real.pi) ^ d * volume.real B) := by
    rw [← integral_add hIntA hIntAc]
    simp_rw [hinner]
    rw [setIntegral_const, smul_eq_mul]
  unfold X_cont V_cont
  have hmul : ((2 * Real.pi) ^ (2 * d))⁻¹ * (volume.real A * ((2 * Real.pi) ^ d * volume.real B)) =
      (volume.real A * volume.real B) / (2 * Real.pi) ^ d := by
    rw [mul_comm 2 d, pow_mul, sq]
    field_simp [ne_of_gt h2pi_d]
  have hsum' := congrArg (((2 * Real.pi) ^ (2 * d))⁻¹ * ·) hsum
  rw [mul_add, hmul] at hsum'
  linarith

theorem corollary_1_4_proof (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d' : ℝ, 0 < c_d' ∧
      ∀ (A : Set (Rd d)) (b : Rd d → ℝ),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        Measurable b → (∀ p : Rd d, b p ∈ Set.Icc (0 : ℝ) 1) →
        Integrable b → 0 < ∫ p : Rd d, b p →
        1 ≤ X_dpp A b →
        c_d' * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b) ≤
          V_dpp A b := by
  obtain ⟨c_d, hc_pos, hthm⟩ := theorem_1_1_proof d hd
  let c_d' : ℝ := min (1 / (4 * (2 + (d : ℝ)))) (min (c_d / 8) (1 / 512))
  have hc'_pos : 0 < c_d' := by
    dsimp [c_d']
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  refine ⟨c_d', hc'_pos, fun A b hAm hA0 hAtop hbm hb01 hb_int hb_pos hX1 => ?_⟩
  have hAr : 0 < volume.real A := ENNReal.toReal_pos (ne_of_gt hA0) hAtop
  have h2pi_d : 0 < (2 * Real.pi) ^ d := by positivity
  have h2pi_2d : 0 < (2 * Real.pi) ^ (2 * d) := by positivity
  have hb_sq_int : Integrable (fun p : Rd d => (b p) ^ 2) := by
    refine hb_int.mono' (hbm.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [(hb01 p).1, (hb01 p).2]
  have hb_memLp2 : MemLp b 2 volume :=
    (memLp_two_iff_integrable_sq hbm.aestronglyMeasurable).mpr hb_sq_int
  -- Actually prove MemLp b 2 volume directly from Integrable b and 0 ≤ b ≤ 1
  have hsplit_set : MeasurableSet {p : Rd d | b p ≤ 1 / 2} :=
    measurableSet_le hbm measurable_const
  have hsplit_int : (∫ p in {p : Rd d | b p ≤ 1 / 2}, b p) +
      (∫ p in {p : Rd d | b p ≤ 1 / 2}ᶜ, b p) = ∫ p : Rd d, b p :=
    integral_add_compl hsplit_set hb_int
  by_cases hcase2 : (1 / 2 : ℝ) * (∫ p : Rd d, b p) ≤ ∫ p in {p : Rd d | b p ≤ 1 / 2}, b p
  · -- Second case: ∫_{b ≤ 1/2} b ≥ (1/2) ∫ b
    have hpl := plancherel_cont hb_int hb_memLp2
    have hTrT2_le : TrT2_dpp A b ≤ (volume.real A * ∫ p : Rd d, (b p) ^ 2) / (2 * Real.pi) ^ d := by
      unfold TrT2_dpp
      have hinner_le : ∀ y : Rd d,
          ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2 ≤ (2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2 := by
        intro y
        have hshift : Integrable (fun x : Rd d => ‖hatFn_cont b (y - x)‖ ^ 2) volume :=
          hpl.1.comp_sub_left y
        calc ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2
            ≤ ∫ x : Rd d, ‖hatFn_cont b (y - x)‖ ^ 2 :=
              setIntegral_le_integral hshift (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          _ = ∫ h : Rd d, ‖hatFn_cont b h‖ ^ 2 :=
              integral_sub_left_eq_self (fun h => ‖hatFn_cont b h‖ ^ 2) volume y
          _ = (2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2 := hpl.2
      have hcont_hat : Continuous (hatFn_cont b) := by
        unfold hatFn_cont
        refine continuous_of_dominated (bound := fun p => |b p|)
          (fun h => by
            have h1 : Continuous (fun p : Rd d => Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))) :=
              Complex.continuous_exp.comp
                ((continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_id.inner continuous_const))).neg)
            exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hbm.aestronglyMeasurable).mul
              h1.aestronglyMeasurable)
          (fun h => Filter.Eventually.of_forall fun p => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show -(Complex.I * (inner ℝ p h : ℂ)) = ((-inner ℝ p h : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
          hb_int.abs
          (Filter.Eventually.of_forall fun p =>
            continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id))).neg)))
      have hIntY : IntegrableOn (fun y : Rd d => ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2) A := by
        refine (integrableOn_const (C := (2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2) (hs := hAtop)).mono' ?_ ?_
        · exact ((hcont_hat.norm.pow 2).measurable.comp measurable_sub).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          exact hinner_le y
      have hint_le : ∫ y in A, ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2 ≤
          volume.real A * ((2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2) := by
        calc ∫ y in A, ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2
            ≤ ∫ _y in A, ((2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2) :=
              setIntegral_mono_on hIntY (integrableOn_const (hs := hAtop)) hAm fun y _ => hinner_le y
          _ = volume.real A * ((2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2) := by
              rw [setIntegral_const, smul_eq_mul]
      calc ((2 * Real.pi) ^ (2 * d))⁻¹ * ∫ y in A, ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2
          ≤ ((2 * Real.pi) ^ (2 * d))⁻¹ * (volume.real A * ((2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = (volume.real A * ∫ p : Rd d, (b p) ^ 2) / (2 * Real.pi) ^ d := by
            rw [mul_comm 2 d, pow_mul, sq]; field_simp [ne_of_gt h2pi_d]
    have hb_sq_int : Integrable (fun p : Rd d => (b p) ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using hb_memLp2.integrable_sq
    have hdiff_ge : (1 / 4 : ℝ) * (∫ p : Rd d, b p) ≤ ∫ p : Rd d, (b p - (b p) ^ 2) := by
      have h1 : (1 / 2 : ℝ) * (∫ p in {p : Rd d | b p ≤ 1 / 2}, b p) ≤
          ∫ p in {p : Rd d | b p ≤ 1 / 2}, (b p - (b p) ^ 2) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hb_int.const_mul (1 / 2)).integrableOn
          (hb_int.sub hb_sq_int).integrableOn hsplit_set fun p hp => ?_
        have hbp0 := (hb01 p).1
        have hbp_le : b p ≤ 1 / 2 := hp
        nlinarith
      have h2 : ∫ p in {p : Rd d | b p ≤ 1 / 2}, (b p - (b p) ^ 2) ≤
          ∫ p : Rd d, (b p - (b p) ^ 2) := by
        refine setIntegral_le_integral (hb_int.sub hb_sq_int) (Filter.Eventually.of_forall fun p => ?_)
        change 0 ≤ b p - (b p) ^ 2
        have h0 := (hb01 p).1
        have h1 := (hb01 p).2
        nlinarith
      calc (1 / 4 : ℝ) * (∫ p : Rd d, b p)
          = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * (∫ p : Rd d, b p)) := by ring
        _ ≤ (1 / 2 : ℝ) * (∫ p in {p : Rd d | b p ≤ 1 / 2}, b p) :=
            mul_le_mul_of_nonneg_left hcase2 (by norm_num)
        _ ≤ ∫ p in {p : Rd d | b p ≤ 1 / 2}, (b p - (b p) ^ 2) := h1
        _ ≤ ∫ p : Rd d, (b p - (b p) ^ 2) := h2
    have hV_ge_quarter : (1 / 4 : ℝ) * X_dpp A b ≤ V_dpp A b := by
      rw [integral_sub hb_int hb_sq_int] at hdiff_ge
      have h1 : (volume.real A * ((1 / 4 : ℝ) * ∫ p : Rd d, b p)) / (2 * Real.pi) ^ d ≤
          (volume.real A * ((∫ p : Rd d, b p) - ∫ p : Rd d, (b p) ^ 2)) / (2 * Real.pi) ^ d := by
        gcongr
      calc (1 / 4 : ℝ) * X_dpp A b
          = (volume.real A * ((1 / 4 : ℝ) * ∫ p : Rd d, b p)) / (2 * Real.pi) ^ d := by
            unfold X_dpp; ring
        _ ≤ (volume.real A * ((∫ p : Rd d, b p) - ∫ p : Rd d, (b p) ^ 2)) / (2 * Real.pi) ^ d := h1
        _ = X_dpp A b - (volume.real A * ∫ p : Rd d, (b p) ^ 2) / (2 * Real.pi) ^ d := by
            unfold X_dpp; ring
        _ ≤ X_dpp A b - TrT2_dpp A b := by linarith [hTrT2_le]
        _ = V_dpp A b := rfl
    have hlin := rpow_log_le_linear hd hX1
    have hc'_le : c_d' ≤ 1 / (4 * (2 + (d : ℝ))) := min_le_left _ _
    have h2d_pos : (0 : ℝ) < 2 + (d : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (2 + X_dpp A b) := Real.log_nonneg (by linarith)
    calc c_d' * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b)
        ≤ (1 / (4 * (2 + (d : ℝ)))) * ((X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b)) := by
          rw [mul_assoc]; gcongr
      _ ≤ (1 / (4 * (2 + (d : ℝ)))) * ((2 + (d : ℝ)) * X_dpp A b) := by gcongr
      _ = (1 / 4 : ℝ) * X_dpp A b := by field_simp [ne_of_gt h2d_pos]
      _ ≤ V_dpp A b := hV_ge_quarter
  · -- First case: ∫_{b > 1/2} b > (1/2) ∫ b
    push Not at hcase2
    have hcase1 : (1 / 2 : ℝ) * (∫ p : Rd d, b p) ≤ ∫ p in {p : Rd d | 1 / 2 < b p}, b p := by
      have heq : {p : Rd d | b p ≤ 1 / 2}ᶜ = {p : Rd d | 1 / 2 < b p} := by
        ext p; simp [not_le]
      rw [← heq]; linarith
    let B : ℝ → Set (Rd d) := fun t => {p : Rd d | t < b p}
    have hB_meas : ∀ t : ℝ, MeasurableSet (B t) := fun t => measurableSet_lt measurable_const hbm
    have hB_fin : ∀ t : ℝ, 0 < t → volume (B t) ≠ ⊤ := by
      intro t ht
      have hmarkov : ENNReal.ofReal t * volume (B t) ≤ ∫⁻ p : Rd d, ENNReal.ofReal (b p) := by
        calc ENNReal.ofReal t * volume (B t)
            = ∫⁻ _p in B t, ENNReal.ofReal t := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ p in B t, ENNReal.ofReal (b p) :=
              setLIntegral_mono' (hB_meas t) fun p hp => ENNReal.ofReal_le_ofReal (le_of_lt hp)
          _ ≤ ∫⁻ p : Rd d, ENNReal.ofReal (b p) := setLIntegral_le_lintegral _ _
      have hlt_top : ∫⁻ p : Rd d, ENNReal.ofReal (b p) < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hb_int (Filter.Eventually.of_forall fun p => (hb01 p).1)]
        exact ENNReal.ofReal_lt_top
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hmarkov
      exact not_top_lt (lt_of_le_of_lt hmarkov hlt_top)
    -- Layer-cake: ∫ t in Ioo 0 1, volume.real (B t) = ∫ b
    have hvol_B_int : IntegrableOn (fun t : ℝ => volume.real (B t)) (Set.Ioo (0 : ℝ) 1) ∧
        ∫ t in Set.Ioo (0 : ℝ) 1, volume.real (B t) = ∫ p : Rd d, b p := by
      let G : ℝ → Rd d → ℝ := fun t p => if t < b p then (1 : ℝ) else 0
      have hjoint_meas : Measurable (Function.uncurry G) :=
        Measurable.ite (measurableSet_lt measurable_fst (hbm.comp measurable_snd))
          measurable_const measurable_const
      have hjoint_int : Integrable (Function.uncurry G)
          ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
        rw [integrable_prod_iff' hjoint_meas.aestronglyMeasurable]
        constructor
        · refine Filter.Eventually.of_forall fun p => ?_
          refine (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
            (hjoint_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
          filter_upwards with t
          dsimp [Function.uncurry, G]; split_ifs <;> norm_num
        · refine hb_int.congr (Filter.Eventually.of_forall fun p => ?_)
          change b p = ∫ t in Set.Ioo (0 : ℝ) 1, ‖if t < b p then (1 : ℝ) else 0‖
          have h1 : ∫ t in Set.Ioo (0 : ℝ) 1, ‖if t < b p then (1 : ℝ) else 0‖ =
              ∫ t in Set.Ioo (0 : ℝ) 1, (if t < b p then (1 : ℝ) else 0) := by
            congr 1; ext t; split_ifs <;> norm_num
          rw [h1, layer_cake_real (hb01 p).1 (hb01 p).2]
      have hswap := integral_integral_swap hjoint_int
      have hlhs : ∫ t in Set.Ioo (0 : ℝ) 1, ∫ p : Rd d, G t p =
          ∫ t in Set.Ioo (0 : ℝ) 1, volume.real (B t) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hfunc : (fun p : Rd d => G t p) =
            Set.indicator (B t) (fun _ => (1 : ℝ)) := by ext p; simp [G, B, Set.indicator]
        rw [hfunc, integral_indicator_const (1 : ℝ) (hB_meas t), smul_eq_mul, mul_one]
      have hrhs : ∫ p : Rd d, ∫ t in Set.Ioo (0 : ℝ) 1, G t p =
          ∫ p : Rd d, b p := by
        congr 1; ext p; exact layer_cake_real (hb01 p).1 (hb01 p).2
      refine ⟨?_, by linarith⟩
      have h : IntegrableOn (fun t : ℝ => ∫ p : Rd d, G t p) (Set.Ioo (0 : ℝ) 1) :=
        hjoint_int.integral_prod_left
      refine h.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      have hfunc : (fun p : Rd d => G t p) =
          Set.indicator (B t) (fun _ => (1 : ℝ)) := by ext p; simp [G, B, Set.indicator]
      rw [hfunc, integral_indicator_const (1 : ℝ) (hB_meas t), smul_eq_mul, mul_one]
    -- Layer-cake for hatFn_cont b h = ∫ t in Ioo 0 1, hatInd_cont (B t) h
    have hhat_lc : ∀ h : Rd d,
        IntegrableOn (fun t : ℝ => hatInd_cont (B t) h) (Set.Ioo (0 : ℝ) 1) ∧
        hatFn_cont b h = ∫ t in Set.Ioo (0 : ℝ) 1, hatInd_cont (B t) h := by
      intro h
      let F : ℝ → Rd d → ℂ := fun t p =>
        if t < b p then Complex.exp (-(Complex.I * (inner ℝ p h : ℂ))) else 0
      have hexp_meas : Measurable (fun p : Rd d => Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))) :=
        (Complex.continuous_exp.comp
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_id.inner continuous_const))).neg)).measurable
      have hF_meas : Measurable (Function.uncurry F) :=
        Measurable.ite (measurableSet_lt measurable_fst (hbm.comp measurable_snd))
          (hexp_meas.comp measurable_snd) measurable_const
      have hnorm_F : ∀ (t : ℝ) (p : Rd d), ‖F t p‖ = if t < b p then (1 : ℝ) else 0 := by
        intro t p; dsimp [F]; split_ifs
        · rw [show -(Complex.I * (inner ℝ p h : ℂ)) = ((-inner ℝ p h : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        · simp
      have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod volume) := by
        rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]
        constructor
        · refine Filter.Eventually.of_forall fun p => ?_
          refine (integrableOn_const (C := (1 : ℝ)) (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).mono'
            (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
          filter_upwards with t
          change ‖F t p‖ ≤ 1
          rw [hnorm_F]; split_ifs <;> norm_num
        · refine hb_int.congr (Filter.Eventually.of_forall fun p => ?_)
          change b p = ∫ t in Set.Ioo (0 : ℝ) 1, ‖F t p‖
          simp_rw [hnorm_F]
          exact (layer_cake_real (hb01 p).1 (hb01 p).2).symm
      have hswap := integral_integral_swap hF_int
      have hinner_t : ∀ t : ℝ, ∫ p : Rd d, F t p = hatInd_cont (B t) h := by
        intro t
        have hfunc : (fun p : Rd d => F t p) =
            Set.indicator (B t) (fun p => Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))) := by
          ext p; simp [F, B, Set.indicator]
        rw [hfunc, integral_indicator (hB_meas t)]
        rfl
      have hinner_p : ∀ p : Rd d, ∫ t in Set.Ioo (0 : ℝ) 1, F t p =
          (b p : ℂ) * Complex.exp (-(Complex.I * (inner ℝ p h : ℂ))) := by
        intro p
        have hfunc : (fun t : ℝ => F t p) =
            fun t => Set.indicator (Set.Iio (b p)) (fun _ => (1 : ℂ)) t *
              Complex.exp (-(Complex.I * (inner ℝ p h : ℂ))) := by
          ext t; dsimp [F]; by_cases hlt : t < b p <;> simp [hlt]
        have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Iio (b p) = Set.Ioo 0 (b p) := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio]
          exact ⟨fun ⟨⟨h0, _⟩, htu⟩ => ⟨h0, htu⟩,
            fun ⟨h0, htu⟩ => ⟨⟨h0, lt_of_lt_of_le htu (hb01 p).2⟩, htu⟩⟩
        rw [hfunc, integral_mul_const, setIntegral_indicator measurableSet_Iio, hset,
          setIntegral_const, Complex.real_smul, mul_one, Measure.real, Real.volume_Ioo,
          sub_zero, ENNReal.toReal_ofReal (hb01 p).1]
      refine ⟨?_, ?_⟩
      · have h : IntegrableOn (fun t : ℝ => ∫ p : Rd d, F t p) (Set.Ioo (0 : ℝ) 1) :=
          hF_int.integral_prod_left
        exact h.congr (Filter.Eventually.of_forall fun t => hinner_t t)
      · unfold hatFn_cont
        simp_rw [← hinner_p, ← hinner_t]
        exact hswap.symm
    -- Pointwise Cauchy-Schwarz in ℝ≥0∞
    have hcs_pt : ∀ h : Rd d,
        ENNReal.ofReal (‖hatFn_cont b h‖ ^ 2) ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (‖hatInd_cont (B t) h‖ ^ 2) := by
      intro h
      rw [(hhat_lc h).2]
      exact norm_integral_Ioo_sq_le_lintegral (hhat_lc h).1
    -- Lower bound on V_cont A (B t) for t ∈ Ioo 0 (1/2)
    set M : ℝ := min (c_d / 4) (1 / 256) *
      (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b)
    have hM_nn : 0 ≤ M := by
      dsimp [M]
      have hlog : 0 ≤ Real.log (2 + X_dpp A b) := Real.log_nonneg (by linarith)
      have hpow : 0 ≤ (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) := by positivity
      have hm : 0 ≤ min (c_d / 4) (1 / 256) := le_min (by linarith) (by norm_num)
      positivity
    have hV_Bt_lb : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), M ≤ V_cont A (B t) := by
      intro t ht
      have hBhalf_sub : B (1 / 2) ⊆ B t := fun p hp => lt_trans ht.2 hp
      have hvol_half : (1 / 2 : ℝ) * (∫ p : Rd d, b p) ≤ volume.real (B (1 / 2)) := by
        calc (1 / 2 : ℝ) * (∫ p : Rd d, b p)
            ≤ ∫ p in B (1 / 2), b p := hcase1
          _ ≤ ∫ _p in B (1 / 2), (1 : ℝ) :=
              setIntegral_mono_on hb_int.integrableOn
                (integrableOn_const (hs := hB_fin (1 / 2) (by norm_num)))
                (hB_meas (1 / 2)) fun p _ => (hb01 p).2
          _ = volume.real (B (1 / 2)) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      have hvol_t_ge : (1 / 2 : ℝ) * (∫ p : Rd d, b p) ≤ volume.real (B t) :=
        le_trans hvol_half (ENNReal.toReal_mono (hB_fin t ht.1) (measure_mono hBhalf_sub))
      have hBt_pos : 0 < volume (B t) := by
        by_contra h0
        push Not at h0
        have hvol0 : volume (B t) = 0 := nonpos_iff_eq_zero.mp h0
        have : volume.real (B t) = 0 := by simp [Measure.real, hvol0]
        linarith
      have hXt_ge : X_dpp A b / 2 ≤ X_cont A (B t) := by
        unfold X_dpp X_cont
        have h1 : volume.real A * ((1 / 2 : ℝ) * ∫ p : Rd d, b p) ≤
            volume.real A * volume.real (B t) := mul_le_mul_of_nonneg_left hvol_t_ge (le_of_lt hAr)
        have h2 := div_le_div_of_nonneg_right h1 (le_of_lt h2pi_d)
        linarith [show volume.real A * ((1 / 2 : ℝ) * ∫ p : Rd d, b p) / (2 * Real.pi) ^ d =
            (volume.real A * ∫ p : Rd d, b p) / (2 * Real.pi) ^ d / 2 by ring]
      have hth := hthm A (B t) hAm hA0 hAtop (hB_meas t) hBt_pos (hB_fin t ht.1)
      by_cases hXt1 : 1 ≤ X_cont A (B t)
      · have hV1 := hth.1 hXt1
        have hlog_half : Real.log (2 + X_dpp A b) / 2 ≤ Real.log (2 + X_dpp A b / 2) := by
          have hsq : 2 + X_dpp A b ≤ (2 + X_dpp A b / 2) ^ 2 := by nlinarith
          have h1 := Real.log_le_log (by linarith) hsq
          rw [Real.log_pow] at h1
          linarith
        have hlog_mono : Real.log (2 + X_dpp A b / 2) ≤ Real.log (2 + X_cont A (B t)) :=
          Real.log_le_log (by linarith) (by linarith)
        have hpow_half : (1 / 2 : ℝ) * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
            (X_dpp A b / 2) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
          have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
          have hexp_le : 1 - (1 : ℝ) / (d : ℝ) ≤ 1 := by
            linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity]
          have hhalf_pow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
            calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (1 / 2 : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
          rw [show X_dpp A b / 2 = (1 / 2 : ℝ) * X_dpp A b by ring,
            Real.mul_rpow (by norm_num) (by linarith)]
          gcongr
        have hpow_mono : (X_dpp A b / 2) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
            (X_cont A (B t)) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
          have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
          have hexp_nn : 0 ≤ 1 - (1 : ℝ) / (d : ℝ) :=
            sub_nonneg.mpr (div_le_one_of_le₀ hd_ge (by positivity))
          exact Real.rpow_le_rpow (by linarith) hXt_ge hexp_nn
        have hlog_nn : 0 ≤ Real.log (2 + X_dpp A b) := Real.log_nonneg (by linarith)
        calc M ≤ (c_d / 4) * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b) := by
              dsimp [M]; gcongr; exact min_le_left _ _
          _ = c_d * ((1 / 2 : ℝ) * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ))) *
                (Real.log (2 + X_dpp A b) / 2) := by ring
          _ ≤ c_d * (X_cont A (B t)) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A (B t)) := by
              have h1 := le_trans hpow_half hpow_mono
              have h2 := le_trans hlog_half hlog_mono
              gcongr
          _ ≤ V_cont A (B t) := hV1
      · push Not at hXt1
        have hV2 := hth.2.1 (le_of_lt hXt1)
        have hX_lt2 : X_dpp A b < 2 := by linarith
        have hpow_le : (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ X_dpp A b := by
          calc (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ (X_dpp A b) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hX1
                  (by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity])
            _ = X_dpp A b := Real.rpow_one _
        have hlog_le : Real.log (2 + X_dpp A b) ≤ 4 := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + X_dpp A b)
          linarith
        have hlog_nn : 0 ≤ Real.log (2 + X_dpp A b) := Real.log_nonneg (by linarith)
        calc M ≤ (1 / 256 : ℝ) * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b) := by
              dsimp [M]; gcongr; exact min_le_right _ _
          _ ≤ (1 / 256 : ℝ) * X_dpp A b * 4 := by gcongr
          _ = (1 / 64 : ℝ) * X_dpp A b := by ring
          _ ≤ (1 / 32 : ℝ) * X_cont A (B t) := by linarith
          _ ≤ V_cont A (B t) := hV2
    -- Tonelli in ℝ≥0∞ to bound TrT2_dpp A b ≤ X_dpp A b - M / 2
    have hA_fin_m : IsFiniteMeasure (volume.restrict A) := ⟨by simp [hAtop.lt_top]⟩
    have hIoo_fin_m : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    have hhat_joint_meas : Measurable (fun q : ℝ × Rd d => ‖hatInd_cont (B q.1) q.2‖ ^ 2) := by
      -- q ↦ ∫ p, (if q.1 < b p then exp(-i⟨p, q.2⟩) else 0) is measurable by stronglyMeasurable_integral_prod_right
      have hG : Measurable (fun r : (ℝ × Rd d) × Rd d =>
          if r.1.1 < b r.2 then Complex.exp (-(Complex.I * (inner ℝ r.2 r.1.2 : ℂ))) else 0) :=
        Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) (hbm.comp measurable_snd))
          (Complex.continuous_exp.measurable.comp
            ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp
              (Continuous.measurable (continuous_snd.inner (continuous_snd.comp continuous_fst))))).neg))
          measurable_const
      have hhat_m : Measurable (fun q : ℝ × Rd d => hatInd_cont (B q.1) q.2) := by
        have heq : (fun q : ℝ × Rd d => hatInd_cont (B q.1) q.2) =
            fun q => ∫ p : Rd d, if q.1 < b p then Complex.exp (-(Complex.I * (inner ℝ p q.2 : ℂ))) else 0 := by
          ext q
          unfold hatInd_cont
          rw [← integral_indicator (hB_meas q.1)]
          rfl
        rw [heq]
        exact hG.stronglyMeasurable.integral_prod_right'.measurable
      exact (hhat_m.norm.pow_const 2)
    have htonelli :
        ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatFn_cont b (y - x)‖ ^ 2) ≤
          ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) := by
      calc ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatFn_cont b (y - x)‖ ^ 2)
          ≤ ∫⁻ y in A, ∫⁻ x in A, ∫⁻ t in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) :=
            lintegral_mono fun y => lintegral_mono fun x => hcs_pt (y - x)
        _ = ∫⁻ y in A, ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ x in A,
              ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) := by
            congr 1; ext y
            exact lintegral_lintegral_swap
              ((ENNReal.measurable_ofReal.comp (hhat_joint_meas.comp
                (measurable_snd.prodMk (measurable_const.sub measurable_fst)))).aemeasurable)
        _ = ∫⁻ t in Set.Ioo (0 : ℝ) 1, ∫⁻ y in A, ∫⁻ x in A,
              ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) := by
            refine lintegral_lintegral_swap ?_
            have h3 : Measurable (fun r : (Rd d × ℝ) × Rd d =>
                ENNReal.ofReal (‖hatInd_cont (B r.1.2) (r.1.1 - r.2)‖ ^ 2)) :=
              ENNReal.measurable_ofReal.comp (hhat_joint_meas.comp
                ((measurable_snd.comp measurable_fst).prodMk
                  ((measurable_fst.comp measurable_fst).sub measurable_snd)))
            exact (Measurable.lintegral_prod_right' h3).aemeasurable
    -- For each t ∈ Ioo 0 1, relate the inner double lintegral to X_cont A (B t) - V_cont A (B t)
    have hinner_t_eq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) =
          ENNReal.ofReal ((2 * Real.pi) ^ (2 * d) * (X_cont A (B t) - V_cont A (B t))) := by
      intro t ht
      have hpl := plancherel_ind_cont (hB_meas t) (hB_fin t ht.1)
      have h1 : ∀ y : Rd d,
          ∫⁻ x in A, ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) =
            ENNReal.ofReal (∫ x in A, ‖hatInd_cont (B t) (y - x)‖ ^ 2) := by
        intro y
        exact (ofReal_integral_eq_lintegral_ofReal (hpl.1.comp_sub_left y).integrableOn
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
      simp_rw [h1]
      have hIntY : IntegrableOn (fun y : Rd d => ∫ x in A, ‖hatInd_cont (B t) (y - x)‖ ^ 2) A := by
        have hle : ∀ y : Rd d, ∫ x in A, ‖hatInd_cont (B t) (y - x)‖ ^ 2 ≤
            (2 * Real.pi) ^ d * volume.real (B t) := by
          intro y
          calc ∫ x in A, ‖hatInd_cont (B t) (y - x)‖ ^ 2
              ≤ ∫ x : Rd d, ‖hatInd_cont (B t) (y - x)‖ ^ 2 :=
                setIntegral_le_integral (hpl.1.comp_sub_left y)
                  (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            _ = (2 * Real.pi) ^ d * volume.real (B t) := by
                rw [integral_sub_left_eq_self (fun h => ‖hatInd_cont (B t) h‖ ^ 2) volume y, hpl.2]
        refine (integrableOn_const (C := (2 * Real.pi) ^ d * volume.real (B t)) (hs := hAtop)).mono' ?_ ?_
        · exact ((hhat_joint_meas.comp (measurable_const.prodMk measurable_sub)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          exact hle y
      rw [← ofReal_integral_eq_lintegral_ofReal hIntY
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
      congr 1
      have htr := TrT2_cont_eq hAm hAtop (hB_meas t) (hB_fin t ht.1)
      have hmul := congrArg ((2 * Real.pi) ^ (2 * d) * ·) htr
      rw [mul_inv_cancel_left₀ (ne_of_gt h2pi_2d)] at hmul
      exact hmul
    -- Upper bound RHS of Tonelli by ENNReal.ofReal ((2π)^(2d) * (X_dpp A b - M / 2))
    have hV_Bt_nn : ∀ t : ℝ, 0 ≤ V_cont A (B t) := fun t => by
      unfold V_cont
      exact mul_nonneg (by positivity) (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
    have hTrT2_lint :
        ENNReal.ofReal ((2 * Real.pi) ^ (2 * d) * TrT2_dpp A b) =
          ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatFn_cont b (y - x)‖ ^ 2) := by
      have hpl := plancherel_cont hb_int hb_memLp2
      have h1 : ∀ y : Rd d,
          ∫⁻ x in A, ENNReal.ofReal (‖hatFn_cont b (y - x)‖ ^ 2) =
            ENNReal.ofReal (∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2) := fun y =>
        (ofReal_integral_eq_lintegral_ofReal (hpl.1.comp_sub_left y).integrableOn
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
      simp_rw [h1]
      have hcont_hat : Continuous (hatFn_cont b) := by
        unfold hatFn_cont
        refine continuous_of_dominated (bound := fun p => |b p|)
          (fun h => by
            have h1 : Continuous (fun p : Rd d => Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))) :=
              Complex.continuous_exp.comp
                ((continuous_const.mul (Complex.continuous_ofReal.comp
                  (continuous_id.inner continuous_const))).neg)
            exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hbm.aestronglyMeasurable).mul
              h1.aestronglyMeasurable)
          (fun h => Filter.Eventually.of_forall fun p => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              show -(Complex.I * (inner ℝ p h : ℂ)) = ((-inner ℝ p h : ℝ) : ℂ) * Complex.I by
                push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one])
          hb_int.abs
          (Filter.Eventually.of_forall fun p =>
            continuous_const.mul (Complex.continuous_exp.comp
              ((continuous_const.mul (Complex.continuous_ofReal.comp
                (continuous_const.inner continuous_id))).neg)))
      have hIntY : IntegrableOn (fun y : Rd d => ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2) A := by
        refine (integrableOn_const (C := (2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2) (hs := hAtop)).mono' ?_ ?_
        · exact ((hcont_hat.norm.pow 2).measurable.comp measurable_sub).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          calc ∫ x in A, ‖hatFn_cont b (y - x)‖ ^ 2
              ≤ ∫ x : Rd d, ‖hatFn_cont b (y - x)‖ ^ 2 :=
                setIntegral_le_integral (hpl.1.comp_sub_left y)
                  (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            _ = (2 * Real.pi) ^ d * ∫ p : Rd d, (b p) ^ 2 := by
                rw [integral_sub_left_eq_self (fun h => ‖hatFn_cont b h‖ ^ 2) volume y, hpl.2]
      rw [← ofReal_integral_eq_lintegral_ofReal hIntY
        (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)]
      congr 1
      unfold TrT2_dpp
      rw [mul_inv_cancel_left₀ (ne_of_gt h2pi_2d)]
    have hX_Bt_int : IntegrableOn (fun t : ℝ => X_cont A (B t)) (Set.Ioo (0 : ℝ) 1) := by
      have : (fun t : ℝ => X_cont A (B t)) = fun t => (volume.real A / (2 * Real.pi) ^ d) * volume.real (B t) := by
        ext t; unfold X_cont; ring
      rw [this]
      exact hvol_B_int.1.const_mul _
    have hX_Bt_sum : ∫ t in Set.Ioo (0 : ℝ) 1, X_cont A (B t) = X_dpp A b := by
      have : (fun t : ℝ => X_cont A (B t)) = fun t => (volume.real A / (2 * Real.pi) ^ d) * volume.real (B t) := by
        ext t; unfold X_cont; ring
      rw [this, integral_const_mul, hvol_B_int.2]
      unfold X_dpp; ring
    have hRHS_bound :
        (0 ≤ (2 * Real.pi) ^ (2 * d) * (X_dpp A b - M / 2)) ∧
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (2 * d) * (X_dpp A b - M / 2)) := by
      let g : ℝ → ℝ := fun t =>
        (2 * Real.pi) ^ (2 * d) * (X_cont A (B t) - if t < 1 / 2 then M else 0)
      have hle_pt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
          ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2) ≤
            ENNReal.ofReal (g t) := by
        intro t ht
        rw [hinner_t_eq t ht]
        apply ENNReal.ofReal_le_ofReal
        dsimp [g]
        split_ifs with hlt
        · have := hV_Bt_lb t ⟨ht.1, hlt⟩; gcongr
        · have := hV_Bt_nn t; gcongr
      have hg_nn : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g t := by
        intro t ht
        have htr_nn : 0 ≤ (2 * Real.pi) ^ (2 * d) * (X_cont A (B t) - V_cont A (B t)) := by
          rw [← TrT2_cont_eq hAm hAtop (hB_meas t) (hB_fin t ht.1),
            mul_inv_cancel_left₀ (ne_of_gt h2pi_2d)]
          exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
        have h1 : (2 * Real.pi) ^ (2 * d) * (X_cont A (B t) - V_cont A (B t)) ≤ g t := by
          dsimp [g]
          split_ifs with hlt
          · have := hV_Bt_lb t ⟨ht.1, hlt⟩; gcongr
          · have := hV_Bt_nn t; gcongr
        linarith
      have hstep_int : IntegrableOn (fun t : ℝ => if t < 1 / 2 then M else 0) (Set.Ioo (0 : ℝ) 1) := by
        have hfunc : (fun t : ℝ => if t < 1 / 2 then M else 0) =
            Set.indicator {t : ℝ | t < 1 / 2} (fun _ => M) := by ext t; simp [Set.indicator]
        rw [hfunc]
        exact (integrableOn_const (hs := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).indicator
          measurableSet_Iio
      have hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) :=
        (hX_Bt_int.sub hstep_int).const_mul _
      have hstep_val : ∫ t in Set.Ioo (0 : ℝ) 1, (if t < 1 / 2 then M else 0) = M / 2 := by
        have hfunc : (fun t : ℝ => if t < 1 / 2 then M else 0) =
            fun t => M * (if t < 1 / 2 then (1 : ℝ) else 0) := by ext t; split_ifs <;> ring
        rw [hfunc, integral_const_mul, layer_cake_real (by norm_num) (by norm_num)]
        ring
      have hg_val : ∫ t in Set.Ioo (0 : ℝ) 1, g t = (2 * Real.pi) ^ (2 * d) * (X_dpp A b - M / 2) := by
        dsimp [g]
        rw [integral_const_mul, integral_sub hX_Bt_int hstep_int, hX_Bt_sum, hstep_val]
      refine ⟨hg_val ▸ setIntegral_nonneg measurableSet_Ioo hg_nn, ?_⟩
      calc ∫⁻ t in Set.Ioo (0 : ℝ) 1,
            ∫⁻ y in A, ∫⁻ x in A, ENNReal.ofReal (‖hatInd_cont (B t) (y - x)‖ ^ 2)
          ≤ ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g t) :=
            setLIntegral_mono' measurableSet_Ioo hle_pt
        _ = ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) 1, g t) :=
            (ofReal_integral_eq_lintegral_ofReal hg_int
              ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hg_nn))).symm
        _ = ENNReal.ofReal ((2 * Real.pi) ^ (2 * d) * (X_dpp A b - M / 2)) := by rw [hg_val]
    have hmain_enn : ENNReal.ofReal ((2 * Real.pi) ^ (2 * d) * TrT2_dpp A b) ≤
        ENNReal.ofReal ((2 * Real.pi) ^ (2 * d) * (X_dpp A b - M / 2)) := by
      rw [hTrT2_lint]
      exact le_trans htonelli hRHS_bound.2
    have hmain_real : (2 * Real.pi) ^ (2 * d) * TrT2_dpp A b ≤
        (2 * Real.pi) ^ (2 * d) * (X_dpp A b - M / 2) :=
      (ENNReal.ofReal_le_ofReal_iff hRHS_bound.1).mp hmain_enn
    have hV_ge_M2 : M / 2 ≤ V_dpp A b := by
      have h1 := le_of_mul_le_mul_left hmain_real h2pi_2d
      unfold V_dpp; linarith
    have hc'_le : c_d' ≤ min (c_d / 4) (1 / 256) / 2 := by
      dsimp [c_d']
      calc min (1 / (4 * (2 + (d : ℝ)))) (min (c_d / 8) (1 / 512))
          ≤ min (c_d / 8) (1 / 512) := min_le_right _ _
        _ = min (c_d / 4) (1 / 256) / 2 := by
            rw [← min_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1 <;> ring
    have hlog_nn : 0 ≤ Real.log (2 + X_dpp A b) := Real.log_nonneg (by linarith)
    calc c_d' * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_dpp A b)
        ≤ (min (c_d / 4) (1 / 256) / 2) * (X_dpp A b) ^ (1 - (1 : ℝ) / (d : ℝ)) *
            Real.log (2 + X_dpp A b) := by gcongr
      _ = M / 2 := by dsimp [M]; ring
      _ ≤ V_dpp A b := hV_ge_M2

end FreeFermionEntanglement.Proofs.DPP
