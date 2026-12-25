/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic

/-!
# Proof of Theorem 1.6 (`ad:thm:sharp`) — Sharp Constant for Fixed Sets

Proves Steps 1–3 of Theorem 1.6 (volume comparison `|K_A| ≥ |A|`, projection-body
inequality `J(A, B) ≥ 2 d ω_{d-1} ω_d^{2/d - 1} (|A| |B|)^{1 - 1/d}`, exact equality
for two balls, and sharp Widom asymptotics for `𝒱(t A, B)` and `S_α(t A, B)`).
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.SharpConstant

open MeasureTheory Set Filter
open scoped Topology Pointwise

lemma omega_d_pos (d : ℕ) (hd : 1 ≤ d) : 0 < omega_d d := by
  dsimp [omega_d]
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity :
      (0 : ℝ) ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))]
  positivity

/-- Step 1 of Theorem 1.6: Wulff's inequality implies `|A| ≤ |K_A|`. -/
theorem vol_le_vol_K {d : ℕ} (hd : 2 ≤ d) {A : Set (Rd d)} (hA0 : 0 < volume.real A)
    (dom : SharpDomainData d A) :
    volume.real A ≤ volume.real dom.K := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < volume.real dom.K := dom.vol_K_pos
  have h1 : (d : ℝ) * (volume.real dom.K) ^ ((1 : ℝ) / (d : ℝ)) *
      (volume.real A) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ (d : ℝ) * volume.real dom.K := by
    rw [dom.vol_formula]
    exact dom.wulff_ineq
  have h2 : (volume.real dom.K) ^ ((1 : ℝ) / (d : ℝ)) *
      (volume.real A) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ volume.real dom.K := by
    nlinarith
  have hsplit : volume.real dom.K =
      (volume.real dom.K) ^ ((1 : ℝ) / (d : ℝ)) *
        (volume.real dom.K) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    rw [← Real.rpow_add hK_pos]
    simp
  have h2' : (volume.real dom.K) ^ ((1 : ℝ) / (d : ℝ)) *
      (volume.real A) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      (volume.real dom.K) ^ ((1 : ℝ) / (d : ℝ)) *
        (volume.real dom.K) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    linarith
  have hpow_le : (volume.real A) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      (volume.real dom.K) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
    le_of_mul_le_mul_left h2' (Real.rpow_pos_of_pos hK_pos _)
  have hexp : 0 < 1 - (1 : ℝ) / (d : ℝ) := by
    have : (1 : ℝ) / (d : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div hd_pos (by norm_num)]
      exact_mod_cast hd
    linarith
  exact (Real.rpow_le_rpow_iff (le_of_lt hA0) (le_of_lt hK_pos) hexp).mp hpow_le

/-- Proof of Theorem 1.6(a): sharp lower bound on `J(A, B)`. -/
theorem theorem_1_6_J_bound_proof (d : ℕ) (hd : 2 ≤ d)
    (A B : Set (Rd d))
    (hA0 : 0 < volume.real A) (hB0 : 0 < volume.real B)
    (domA : SharpDomainData d A) (domB : SharpDomainData d B)
    (hMink : MinkowskiMixedVolumeBound domA domB)
    (hPetty : PettyProjectionBound domB) :
    2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
      (volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      J_measures domA.μ domB.μ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hω1 : 0 < omega_d (d - 1) := omega_d_pos (d - 1) (by omega)
  have hωd : 0 < omega_d d := omega_d_pos d (by omega)
  have hKA : volume.real A ≤ volume.real domA.K := vol_le_vol_K hd hA0 domA
  have hKB : volume.real B ≤ volume.real domB.K := vol_le_vol_K hd hB0 domB
  have hJ_eq : J_measures domA.μ domB.μ =
      2 * ∫ u : Metric.sphere (0 : Rd d) 1, projSupportFun domB.μ u.1 ∂domA.μ := by
    dsimp [J_measures, projSupportFun]
    rw [integral_const_mul]
    ring
  have hP_lhs_pos : 0 < (omega_d (d - 1)) ^ d * (omega_d d) ^ ((2 : ℝ) - (d : ℝ)) *
      (volume.real domB.K) ^ (d - 1) := by
    have := domB.vol_K_pos
    positivity
  have hP_rpow :
      ((omega_d (d - 1)) ^ d * (omega_d d) ^ ((2 : ℝ) - (d : ℝ)) *
        (volume.real domB.K) ^ (d - 1)) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (volume.real (projBody domB.μ)) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hP_lhs_pos) hPetty (by positivity)
  have hP_simp :
      ((omega_d (d - 1)) ^ d * (omega_d d) ^ ((2 : ℝ) - (d : ℝ)) *
        (volume.real domB.K) ^ (d - 1)) ^ ((1 : ℝ) / (d : ℝ)) =
      omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
        (volume.real domB.K) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast (omega_d (d - 1)) d,
      ← Real.rpow_mul (le_of_lt hω1),
      ← Real.rpow_mul (le_of_lt hωd),
      ← Real.rpow_natCast (volume.real domB.K) (d - 1),
      ← Real.rpow_mul (le_of_lt domB.vol_K_pos)]
    have h1 : (d : ℝ) * ((1 : ℝ) / (d : ℝ)) = 1 := by field_simp [hd_ne]
    have h2 : ((2 : ℝ) - (d : ℝ)) * ((1 : ℝ) / (d : ℝ)) = (2 : ℝ) / (d : ℝ) - 1 := by
      field_simp [hd_ne]
    have h3 : ((d - 1 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) = 1 - (1 : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp [hd_ne]
    rw [h1, Real.rpow_one, h2, h3]
  have hexp_nn : 0 ≤ 1 - (1 : ℝ) / (d : ℝ) := by
    have : (1 : ℝ) / (d : ℝ) ≤ 1 := by
      rw [div_le_one hd_pos]; exact_mod_cast (by omega : 1 ≤ d)
    linarith
  have hAB_le : (volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      (volume.real domA.K) ^ (1 - (1 : ℝ) / (d : ℝ)) *
        (volume.real domB.K) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    rw [Real.mul_rpow (le_of_lt hA0) (le_of_lt hB0)]
    exact mul_le_mul
      (Real.rpow_le_rpow (le_of_lt hA0) hKA hexp_nn)
      (Real.rpow_le_rpow (le_of_lt hB0) hKB hexp_nn)
      (by positivity) (by positivity)
  rw [hJ_eq]
  calc 2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
        (volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ))
      ≤ 2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
        ((volume.real domA.K) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          (volume.real domB.K) ^ (1 - (1 : ℝ) / (d : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hAB_le (by positivity)
    _ = 2 * ((d : ℝ) * (volume.real domA.K) ^ (1 - (1 : ℝ) / (d : ℝ)) *
        (omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
          (volume.real domB.K) ^ (1 - (1 : ℝ) / (d : ℝ)))) := by ring
    _ ≤ 2 * ((d : ℝ) * (volume.real domA.K) ^ (1 - (1 : ℝ) / (d : ℝ)) *
        (volume.real (projBody domB.μ)) ^ ((1 : ℝ) / (d : ℝ))) := by
        rw [← hP_simp]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hP_rpow (by positivity)) (by norm_num)
    _ ≤ 2 * ∫ u : Metric.sphere (0 : Rd d) 1, projSupportFun domB.μ u.1 ∂domA.μ := by
        exact mul_le_mul_of_nonneg_left hMink (by norm_num)

/-- Volume scaling of Euclidean balls: `volume.real (ball 0 R) = R^d * omega_d d` for `d ≥ 1, R ≥ 0`. -/
lemma volume_real_ball_eq {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : Rd d) R) = R ^ d * omega_d d := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  dsimp [omega_d]
  rw [Measure.real, Measure.real, EuclideanSpace.volume_ball, EuclideanSpace.volume_ball,
    Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal (by positivity :
      (0 : ℝ) ≤ Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1))]
  ring

/-- Proof of Theorem 1.6(b): exact equality for two balls. -/
theorem theorem_1_6_ball_equality_proof (d : ℕ) (hd : 2 ≤ d)
    (R_A R_B : ℝ) (hRA : 0 < R_A) (hRB : 0 < R_B)
    (σ : Measure (Metric.sphere (0 : Rd d) 1)) [IsFiniteMeasure σ]
    (hσ_mass : σ.real Set.univ = (d : ℝ) * omega_d d)
    (hσ_proj : ∀ u : Metric.sphere (0 : Rd d) 1,
      ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ (u : Rd d) (v : Rd d)| ∂σ =
        2 * omega_d (d - 1)) :
    J_measures (ENNReal.ofReal (R_A ^ (d - 1)) • σ) (ENNReal.ofReal (R_B ^ (d - 1)) • σ) =
      2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
        (volume.real (Metric.ball (0 : Rd d) R_A) *
          volume.real (Metric.ball (0 : Rd d) R_B)) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hωd : 0 < omega_d d := omega_d_pos d (by omega)
  have hLHS :
      J_measures (ENNReal.ofReal (R_A ^ (d - 1)) • σ) (ENNReal.ofReal (R_B ^ (d - 1)) • σ) =
        R_A ^ (d - 1) * R_B ^ (d - 1) * (2 * omega_d (d - 1)) * ((d : ℝ) * omega_d d) := by
    dsimp [J_measures]
    simp_rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ R_B ^ (d - 1)),
      smul_eq_mul, hσ_proj]
    rw [integral_const, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ R_A ^ (d - 1)),
      smul_eq_mul, hσ_mass]
    ring
  rw [hLHS, volume_real_ball_eq (by omega) (le_of_lt hRA),
    volume_real_ball_eq (by omega) (le_of_lt hRB)]
  have hprod :
      (R_A ^ d * omega_d d * (R_B ^ d * omega_d d)) ^ (1 - (1 : ℝ) / (d : ℝ)) =
        R_A ^ (d - 1) * R_B ^ (d - 1) * (omega_d d) ^ (2 * (1 - (1 : ℝ) / (d : ℝ))) := by
    have hrew : R_A ^ d * omega_d d * (R_B ^ d * omega_d d) =
        (R_A ^ d * R_B ^ d) * (omega_d d) ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hrew, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast R_A d, ← Real.rpow_mul (le_of_lt hRA),
      ← Real.rpow_natCast R_B d, ← Real.rpow_mul (le_of_lt hRB),
      ← Real.rpow_mul (le_of_lt hωd)]
    have hexp : (d : ℝ) * (1 - (1 : ℝ) / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      field_simp [hd_ne]
    rw [hexp, Real.rpow_natCast, Real.rpow_natCast]
  rw [hprod]
  have hω_comb :
      (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) * (omega_d d) ^ (2 * (1 - (1 : ℝ) / (d : ℝ))) =
        omega_d d := by
    rw [← Real.rpow_add hωd]
    have h1 : (2 : ℝ) / (d : ℝ) - 1 + 2 * (1 - (1 : ℝ) / (d : ℝ)) = 1 := by ring
    rw [h1, Real.rpow_one]
  calc R_A ^ (d - 1) * R_B ^ (d - 1) * (2 * omega_d (d - 1)) * ((d : ℝ) * omega_d d)
      = 2 * (d : ℝ) * omega_d (d - 1) *
          ((omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) * (omega_d d) ^ (2 * (1 - (1 : ℝ) / (d : ℝ)))) *
          (R_A ^ (d - 1) * R_B ^ (d - 1)) := by rw [hω_comb]; ring
    _ = 2 * (d : ℝ) * omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) *
          (R_A ^ (d - 1) * R_B ^ (d - 1) * (omega_d d) ^ (2 * (1 - (1 : ℝ) / (d : ℝ)))) := by ring

/-- Scaling of `X_cont ((t • ·) '' A) B = t^d * X_cont A B` for `t > 0`. -/
lemma X_cont_smul {d : ℕ} (A B : Set (Rd d)) {t : ℝ} (ht : 0 < t) :
    X_cont ((fun x : Rd d => t • x) '' A) B = t ^ d * X_cont A B := by
  dsimp [X_cont]
  have hvol : volume.real (t • A) = t ^ d * volume.real A := by
    rw [Measure.real, Measure.real,
      Measure.addHaar_smul volume t A,
      finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ |t ^ d|),
      abs_of_pos (pow_pos ht d)]
  change volume.real (t • A) * volume.real B / (2 * Real.pi) ^ d = _
  rw [hvol]
  ring

/-- Proof of Theorem 1.6(c): sharp Widom asymptotics as `t → ∞`. -/
theorem theorem_1_6_widom_proof (d : ℕ) (hd : 2 ≤ d)
    (A B : Set (Rd d))
    (hA0 : 0 < volume.real A) (hB0 : 0 < volume.real B)
    (domA : SharpDomainData d A) (domB : SharpDomainData d B)
    (hMink : MinkowskiMixedVolumeBound domA domB)
    (hPetty : PettyProjectionBound domB)
    (S_alpha_t : ℝ → ℝ → ℝ)
    (hWidom : WidomAsymptoticData A B domA.μ domB.μ S_alpha_t) :
    (∀ ε : ℝ, 0 < ε →
      ∀ᶠ (t : ℝ) in Filter.atTop,
        (omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) / (2 * Real.pi ^ 2) - ε) *
          (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B) ≤
          V_cont ((fun x => t • x) '' A) B) ∧
    (∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ (t : ℝ) in Filter.atTop,
        ((1 + α) * Real.pi ^ 2 / (6 * α)) *
          (omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) / (2 * Real.pi ^ 2) - ε) *
          (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B) ≤
          S_alpha_t α t) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  have hX0 : 0 < X_cont A B := by dsimp [X_cont]; positivity
  have hJ := theorem_1_6_J_bound_proof d hd A B hA0 hB0 domA domB hMink hPetty
  let K_d : ℝ := omega_d (d - 1) * (omega_d d) ^ ((2 : ℝ) / (d : ℝ) - 1) / (2 * Real.pi ^ 2)
  have hratio_tendsto :
      Tendsto (fun t : ℝ =>
        ((X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B)) / (t ^ (d - 1) * Real.log t))
        atTop (nhds ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)))) := by
    have hlog_ratio :
        Tendsto (fun t : ℝ => (d : ℝ) + Real.log (X_cont A B) / Real.log t)
          atTop (nhds ((d : ℝ) + 0)) := by
      refine tendsto_const_nhds.add ?_
      exact tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    rw [add_zero] at hlog_ratio
    have hmul := hlog_ratio.mul_const ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)))
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    have hlogt_ne : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht)
    have htpow_ne : t ^ (d - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt ht0)
    rw [X_cont_smul A B ht0,
      Real.mul_rpow (by positivity) (le_of_lt hX0),
      ← Real.rpow_natCast t d, ← Real.rpow_mul (le_of_lt ht0),
      show (d : ℝ) * (1 - (1 : ℝ) / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; field_simp [hd_ne],
      Real.rpow_natCast,
      Real.log_mul (by positivity) (ne_of_gt hX0), Real.log_rpow ht0]
    field_simp [htpow_ne, hlogt_ne]
  have hL_pos : 0 < (d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) := by positivity
  have hconst_V :
      K_d * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))) ≤
        J_measures domA.μ domB.μ / (2 * Real.pi) ^ (d + 1) := by
    have hXpow : (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) =
        (volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ)) /
          (2 * Real.pi) ^ (d - 1) := by
      dsimp [X_cont]
      rw [Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_mul (by positivity),
        show (d : ℝ) * (1 - (1 : ℝ) / (d : ℝ)) = ((d - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; field_simp [hd_ne],
        Real.rpow_natCast]
    rw [hXpow]
    have hpi : (2 * Real.pi) ^ (d + 1) = (2 * Real.pi) ^ (d - 1) * (4 * Real.pi ^ 2) := by
      have : d + 1 = (d - 1) + 2 := by omega
      rw [this, pow_add]; ring
    rw [hpi]
    dsimp [K_d]
    have hmul_eq :
        omega_d (d - 1) * omega_d d ^ ((2 : ℝ) / (d : ℝ) - 1) / (2 * Real.pi ^ 2) *
          ((d : ℝ) * ((volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ)) /
            (2 * Real.pi) ^ (d - 1))) =
        (2 * (d : ℝ) * omega_d (d - 1) * omega_d d ^ ((2 : ℝ) / (d : ℝ) - 1) *
          (volume.real A * volume.real B) ^ (1 - (1 : ℝ) / (d : ℝ))) /
          ((2 * Real.pi) ^ (d - 1) * (4 * Real.pi ^ 2)) := by
      field_simp [Real.pi_ne_zero]
      ring
    rw [hmul_eq]
    exact div_le_div_of_nonneg_right hJ (by positivity)
  constructor
  · intro ε hε
    have hdiff_tendsto :
        Tendsto (fun t : ℝ =>
          V_cont ((fun x => t • x) '' A) B / (t ^ (d - 1) * Real.log t) -
            (K_d - ε) * (((X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
              Real.log (X_cont ((fun x => t • x) '' A) B)) / (t ^ (d - 1) * Real.log t)))
          atTop
          (nhds (J_measures domA.μ domB.μ / (2 * Real.pi) ^ (d + 1) -
            (K_d - ε) * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))))) :=
      hWidom.tendsto_V.sub (hratio_tendsto.const_mul (K_d - ε))
    have hlim_pos :
        0 < J_measures domA.μ domB.μ / (2 * Real.pi) ^ (d + 1) -
          (K_d - ε) * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))) := by
      have : ε * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))) > 0 := mul_pos hε hL_pos
      linarith
    filter_upwards [hdiff_tendsto.eventually (lt_mem_nhds hlim_pos),
      eventually_gt_atTop (1 : ℝ)] with t ht_diff ht1
    set D : ℝ := t ^ (d - 1) * Real.log t
    have hden_pos : 0 < D := mul_pos (pow_pos (by linarith) _) (Real.log_pos ht1)
    have hden_ne : D ≠ 0 := ne_of_gt hden_pos
    set E : ℝ := (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
      Real.log (X_cont ((fun x => t • x) '' A) B)
    have hle : (K_d - ε) * (E / D) ≤ V_cont ((fun x => t • x) '' A) B / D := by linarith
    calc (K_d - ε) * (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B)
        = ((K_d - ε) * (E / D)) * D := by dsimp [E]; field_simp [hden_ne]
      _ ≤ (V_cont ((fun x => t • x) '' A) B / D) * D :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
      _ = V_cont ((fun x => t • x) '' A) B := div_mul_cancel₀ _ hden_ne
  · intro α hα ε hε
    let cα : ℝ := (1 + α) * Real.pi ^ 2 / (6 * α)
    have hcα_pos : 0 < cα := by dsimp [cα]; positivity
    have hconst_S :
        cα * K_d * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))) ≤
          ((1 + α) / (24 * α * (2 * Real.pi) ^ (d - 1))) * J_measures domA.μ domB.μ := by
      have hfactor :
          ((1 + α) / (24 * α * (2 * Real.pi) ^ (d - 1))) * J_measures domA.μ domB.μ =
            cα * (J_measures domA.μ domB.μ / (2 * Real.pi) ^ (d + 1)) := by
        dsimp [cα]
        have hpi : (2 * Real.pi) ^ (d + 1) = (2 * Real.pi) ^ (d - 1) * (4 * Real.pi ^ 2) := by
          have : d + 1 = (d - 1) + 2 := by omega
          rw [this, pow_add]; ring
        rw [hpi]
        field_simp [Real.pi_ne_zero, ne_of_gt hα]
        ring
      rw [hfactor, mul_assoc]
      exact mul_le_mul_of_nonneg_left hconst_V (le_of_lt hcα_pos)
    have hdiff_tendsto :
        Tendsto (fun t : ℝ =>
          S_alpha_t α t / (t ^ (d - 1) * Real.log t) -
            (cα * (K_d - ε)) * (((X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
              Real.log (X_cont ((fun x => t • x) '' A) B)) / (t ^ (d - 1) * Real.log t)))
          atTop
          (nhds (((1 + α) / (24 * α * (2 * Real.pi) ^ (d - 1))) * J_measures domA.μ domB.μ -
            (cα * (K_d - ε)) * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))))) :=
      (hWidom.tendsto_S α hα).sub (hratio_tendsto.const_mul (cα * (K_d - ε)))
    have hlim_pos :
        0 < ((1 + α) / (24 * α * (2 * Real.pi) ^ (d - 1))) * J_measures domA.μ domB.μ -
          (cα * (K_d - ε)) * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))) := by
      have : cα * ε * ((d : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))) > 0 := by positivity
      linarith
    filter_upwards [hdiff_tendsto.eventually (lt_mem_nhds hlim_pos),
      eventually_gt_atTop (1 : ℝ)] with t ht_diff ht1
    set D : ℝ := t ^ (d - 1) * Real.log t
    have hden_pos : 0 < D := mul_pos (pow_pos (by linarith) _) (Real.log_pos ht1)
    have hden_ne : D ≠ 0 := ne_of_gt hden_pos
    set E : ℝ := (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
      Real.log (X_cont ((fun x => t • x) '' A) B)
    have hle : (cα * (K_d - ε)) * (E / D) ≤ S_alpha_t α t / D := by linarith
    calc cα * (K_d - ε) * (X_cont ((fun x => t • x) '' A) B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          Real.log (X_cont ((fun x => t • x) '' A) B)
        = ((cα * (K_d - ε)) * (E / D)) * D := by dsimp [E]; field_simp [hden_ne]
      _ ≤ (S_alpha_t α t / D) * D :=
          mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
      _ = S_alpha_t α t := div_mul_cancel₀ _ hden_ne

end FreeFermionEntanglement.Proofs.SharpConstant
