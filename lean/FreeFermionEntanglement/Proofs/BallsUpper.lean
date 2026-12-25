/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.Proofs.ContinuumFourier

/-!
# Section 7 (`ad:sec:balls`): Affine Invariance and Upper Bound for Two Balls
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.BallsUpper

open MeasureTheory Set
open FreeFermionEntanglement.Proofs.ContinuumFourier
open scoped RealInnerProductSpace ENNReal Pointwise

/-! ### 1. Affine invariance of `V_cont` -/

private lemma setIntegral_image_linearEquiv {d : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : Rd d ≃ₗ[ℝ] Rd d) (S : Set (Rd d)) (f : Rd d → G) :
    ∫ y in L '' S, f y = |LinearMap.det L.toLinearMap| • ∫ x in S, f (L x) := by
  let e : Rd d ≃ᵐ Rd d := L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := (LinearEquiv.isUnit_det' L).ne_zero
  have hpre : (e : Rd d → Rd d) ⁻¹' (L '' S) = S := Set.preimage_image_eq S L.injective
  have hmap : ∫ y in L '' S, f y ∂(Measure.map e (volume : Measure (Rd d))) =
      ∫ x in e ⁻¹' (L '' S), f (e x) :=
    setIntegral_map_equiv e f (L '' S)
  rw [hpre] at hmap
  change ∫ y in L '' S, f y ∂(Measure.map L.toLinearMap (volume : Measure (Rd d))) =
    ∫ x in S, f (L x) at hmap
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Rd d)) hdet,
    Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at hmap
  have hne : |LinearMap.det L.toLinearMap| ≠ 0 := (abs_pos.mpr hdet).ne'
  calc
    ∫ y in L '' S, f y =
        (|LinearMap.det L.toLinearMap| * |LinearMap.det L.toLinearMap|⁻¹) •
          ∫ y in L '' S, f y := by
      rw [mul_inv_cancel₀ hne, one_smul]
    _ = |LinearMap.det L.toLinearMap| •
          (|LinearMap.det L.toLinearMap|⁻¹ • ∫ y in L '' S, f y) := by
      rw [mul_smul]
    _ = |LinearMap.det L.toLinearMap| • ∫ x in S, f (L x) := by
      rw [hmap]

private noncomputable def adjointSymmEquiv {d : ℕ} (M : Rd d ≃ₗ[ℝ] Rd d) : Rd d ≃ₗ[ℝ] Rd d :=
  LinearEquiv.ofLinearMap
    (LinearMap.adjoint M.symm.toLinearMap)
    (LinearMap.adjoint M.toLinearMap)
    (by
      rw [← LinearMap.adjoint_comp]
      have h : M.toLinearMap.comp M.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h, LinearMap.adjoint_id])
    (by
      rw [← LinearMap.adjoint_comp]
      have h : M.symm.toLinearMap.comp M.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [h, LinearMap.adjoint_id])

private lemma det_adjoint {d : ℕ} (L : Rd d →ₗ[ℝ] Rd d) :
    LinearMap.det (LinearMap.adjoint L) = LinearMap.det L := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix b.toBasis]

private lemma hatInd_cont_adjointSymm {d : ℕ} (M : Rd d ≃ₗ[ℝ] Rd d)
    (B : Set (Rd d)) (h : Rd d) :
    hatInd_cont ((LinearMap.adjoint M.symm.toLinearMap) '' B) (M h) =
      (|LinearMap.det M.toLinearMap|⁻¹ : ℝ) • hatInd_cont B h := by
  let N : Rd d ≃ₗ[ℝ] Rd d := adjointSymmEquiv M
  have hNB : (LinearMap.adjoint M.symm.toLinearMap) '' B = N '' B := rfl
  rw [hNB]
  unfold hatInd_cont
  rw [setIntegral_image_linearEquiv N B]
  have hdetN : |LinearMap.det N.toLinearMap| = |LinearMap.det M.toLinearMap|⁻¹ := by
    change |LinearMap.det (LinearMap.adjoint M.symm.toLinearMap)| = _
    rw [det_adjoint, LinearEquiv.det_coe_symm, abs_inv]
  rw [hdetN]
  have hinner : ∀ p : Rd d, inner ℝ (N p) (M h) = inner ℝ p h := by
    intro p
    change inner ℝ (LinearMap.adjoint M.symm.toLinearMap p) (M h) = inner ℝ p h
    rw [LinearMap.adjoint_inner_left, LinearEquiv.coe_coe, M.symm_apply_apply]
  simp_rw [hinner]

theorem affine_invariance_V_proof {d : ℕ} (hd : 1 ≤ d) (M : Rd d ≃ₗ[ℝ] Rd d)
    (A B : Set (Rd d))
    (hAm : MeasurableSet A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hBtop : volume B ≠ ⊤) :
    V_cont (M '' A) ((LinearMap.adjoint M.symm.toLinearMap) '' B) = V_cont A B := by
  have _ : 1 ≤ d ∧ MeasurableSet A ∧ volume A ≠ ⊤ ∧ MeasurableSet B ∧ volume B ≠ ⊤ :=
    ⟨hd, hAm, hAtop, hBm, hBtop⟩
  have hdet : |LinearMap.det M.toLinearMap| ≠ 0 :=
    (abs_pos.mpr (LinearEquiv.isUnit_det' M).ne_zero).ne'
  unfold V_cont
  congr 1
  rw [← Set.image_compl_eq M.bijective]
  rw [setIntegral_image_linearEquiv M A]
  simp only [smul_eq_mul]
  have hinner_int : ∀ y : Rd d,
      (∫ x in M '' Aᶜ,
        ‖hatInd_cont ((LinearMap.adjoint M.symm.toLinearMap) '' B) (M y - x)‖ ^ 2) =
        |LinearMap.det M.toLinearMap|⁻¹ *
          ∫ x in Aᶜ, ‖hatInd_cont B (y - x)‖ ^ 2 := by
    intro y
    rw [setIntegral_image_linearEquiv M Aᶜ]
    simp only [smul_eq_mul]
    have hpt : ∀ x : Rd d,
        ‖hatInd_cont ((LinearMap.adjoint M.symm.toLinearMap) '' B) (M y - M x)‖ ^ 2 =
          |LinearMap.det M.toLinearMap|⁻¹ ^ 2 * ‖hatInd_cont B (y - x)‖ ^ 2 := by
      intro x
      rw [← map_sub M y x, hatInd_cont_adjointSymm M B (y - x), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (abs_nonneg _)), mul_pow]
    simp_rw [hpt, integral_const_mul]
    rw [sq, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hdet, one_mul]
  simp_rw [hinner_int, integral_const_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hdet, one_mul]

/-! ### 2. Unit-ball Fourier decay in dimension `d = 1` -/

private noncomputable def realLinearEquivRd1 : ℝ ≃ₗ[ℝ] Rd 1 where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 => x)
  invFun p := p 0
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, PiLp.toLp_apply]
  map_smul' c x := by
    ext i
    simp only [RingHom.id_apply, PiLp.smul_apply, PiLp.toLp_apply]
  left_inv _ := rfl
  right_inv p := by
    ext i
    rw [PiLp.toLp_apply, Fin.eq_zero i]

private lemma realLinearEquivRd1_apply (x : ℝ) (i : Fin 1) :
    realLinearEquivRd1 x i = x := rfl

private noncomputable def realEquivRd1 : ℝ ≃ₗᵢ[ℝ] Rd 1 :=
  LinearIsometryEquiv.mk realLinearEquivRd1 fun x => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, realLinearEquivRd1_apply,
      Real.sqrt_sq (norm_nonneg x)]

private lemma realEquivRd1_apply (x : ℝ) (i : Fin 1) : realEquivRd1 x i = x := rfl

private lemma hatInd_cont_unitBall_one (h : Rd 1) :
    hatInd_cont (Metric.ball (0 : Rd 1) 1) h =
      ∫ x in Set.Ioo (-1 : ℝ) 1,
        Complex.exp ((-(Complex.I * (h 0 : ℂ))) * (x : ℂ)) := by
  unfold hatInd_cont
  have hpre : realEquivRd1 ⁻¹' Metric.ball (0 : Rd 1) 1 = Set.Ioo (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_lt, Set.mem_Ioo]
  rw [← realEquivRd1.measurePreserving.setIntegral_preimage_emb
    realEquivRd1.toMeasurableEquiv.measurableEmbedding, hpre]
  congr 1
  ext x
  have hinner : inner ℝ (realEquivRd1 x) h = h 0 * x := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, realEquivRd1_apply, Real.inner_apply, mul_comm]
  have hexp : -(Complex.I * ((h 0 * x : ℝ) : ℂ)) = (-(Complex.I * (h 0 : ℂ))) * (x : ℂ) := by
    push_cast; ring
  rw [hinner, hexp]

theorem unitBallFourierDecay_one_proof :
    (∀ h : Rd 1,
      ‖hatInd_cont (Metric.ball (0 : Rd 1) 1) h‖ ^ 2 ≤
        4 * (max (1 : ℝ) ‖h‖) ^ (-((1 + 1 : ℕ) : ℝ))) ∧
    UnitBallFourierDecay 1 := by
  have hmain : ∀ h : Rd 1,
      ‖hatInd_cont (Metric.ball (0 : Rd 1) 1) h‖ ^ 2 ≤
        4 * (max (1 : ℝ) ‖h‖) ^ (-((1 + 1 : ℕ) : ℝ)) := by
    intro h
    rw [hatInd_cont_unitBall_one h]
    set c : ℂ := -(Complex.I * (h 0 : ℂ))
    have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
      intro x
      have hcx : c * (x : ℂ) = (-(h 0 * x) : ℝ) * Complex.I := by
        simp only [c]; push_cast; ring
      rw [hcx, Complex.norm_exp_ofReal_mul_I]
    rcases le_or_gt ‖h‖ 1 with hh | hh
    · rw [max_eq_left hh, Real.one_rpow, mul_one]
      have hfin : volume (Set.Ioo (-1 : ℝ) 1) < ⊤ := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_lt_top
      have hle : ‖∫ x in Set.Ioo (-1 : ℝ) 1, Complex.exp (c * (x : ℂ))‖ ≤ 2 := by
        calc
          ‖∫ x in Set.Ioo (-1 : ℝ) 1, Complex.exp (c * (x : ℂ))‖
              ≤ 1 * volume.real (Set.Ioo (-1 : ℝ) 1) :=
            norm_setIntegral_le_of_norm_le_const hfin (fun x _ => (hnorm_exp x).le)
          _ = 2 := by
            rw [Real.volume_real_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
            norm_num
      calc
        ‖∫ x in Set.Ioo (-1 : ℝ) 1, Complex.exp (c * (x : ℂ))‖ ^ 2
            ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 4 := by norm_num
    · have hnorm_h : ‖h‖ = |h 0| := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _),
          Real.norm_eq_abs]
      have hnorm_c : ‖c‖ = ‖h‖ := by
        simp only [c, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, hnorm_h]
      have hc : c ≠ 0 := by
        intro hc0
        rw [hc0, norm_zero] at hnorm_c
        linarith
      have hint : (∫ x in Set.Ioo (-1 : ℝ) 1, Complex.exp (c * (x : ℂ))) =
          (Complex.exp (c * ((1 : ℝ) : ℂ)) - Complex.exp (c * ((-1 : ℝ) : ℂ))) / c := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact integral_exp_mul_complex hc
      have hle : ‖∫ x in Set.Ioo (-1 : ℝ) 1, Complex.exp (c * (x : ℂ))‖ ≤ 2 / ‖h‖ := by
        rw [hint, norm_div, hnorm_c]
        have hnum : ‖Complex.exp (c * ((1 : ℝ) : ℂ)) - Complex.exp (c * ((-1 : ℝ) : ℂ))‖ ≤ 2 := by
          calc
            ‖Complex.exp (c * ((1 : ℝ) : ℂ)) - Complex.exp (c * ((-1 : ℝ) : ℂ))‖
                ≤ ‖Complex.exp (c * ((1 : ℝ) : ℂ))‖ + ‖Complex.exp (c * ((-1 : ℝ) : ℂ))‖ :=
              norm_sub_le _ _
            _ = 1 + 1 := by rw [hnorm_exp 1, hnorm_exp (-1)]
            _ = 2 := by norm_num
        exact div_le_div_of_nonneg_right hnum (by linarith)
      rw [max_eq_right hh.le, Real.rpow_neg (by linarith), Real.rpow_natCast]
      calc
        ‖∫ x in Set.Ioo (-1 : ℝ) 1, Complex.exp (c * (x : ℂ))‖ ^ 2
            ≤ (2 / ‖h‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 4 * (‖h‖ ^ (1 + 1))⁻¹ := by
          rw [div_pow, div_eq_mul_inv]
          norm_num
  exact ⟨hmain, ⟨4, by norm_num, hmain⟩⟩

/-! ### 3. Upper bound for two Euclidean balls -/

private lemma omega_d_pos (d : ℕ) : 0 < omega_d d :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos (volume : Measure (Rd d)) (0 : Rd d) zero_lt_one).ne'
    measure_ball_ne_top

private lemma volume_real_closedBall {d : ℕ} (x : Rd d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall x r) = r ^ d * omega_d d := by
  simpa only [omega_d, finrank_euclideanSpace_fin] using
    Measure.addHaar_real_closedBall (volume : Measure (Rd d)) x hr

private lemma volume_real_ball {d : ℕ} (hd : 1 ≤ d) (x : Rd d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) = r ^ d * omega_d d := by
  haveI : Nontrivial (Rd d) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; omega)
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball (volume : Measure (Rd d)) x r,
    volume_real_closedBall x hr]

private lemma image_add_ball {d : ℕ} (x₀ : Rd d) (r : ℝ) :
    (fun x : Rd d => x₀ + x) '' Metric.ball (0 : Rd d) r = Metric.ball x₀ r := by
  ext y
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨y - x₀, hy, by abel⟩

private lemma norm_hatInd_cont_ball_center {d : ℕ} (xB : Rd d) (RB : ℝ) (h : Rd d) :
    ‖hatInd_cont (Metric.ball xB RB) h‖ = ‖hatInd_cont (Metric.ball (0 : Rd d) RB) h‖ := by
  have himg := (measurePreserving_add_left (volume : Measure (Rd d)) xB).setIntegral_image_emb
    (MeasurableEquiv.addLeft xB).measurableEmbedding
    (fun p : Rd d => Complex.exp (-(Complex.I * (inner ℝ p h : ℂ))))
    (Metric.ball (0 : Rd d) RB)
  rw [image_add_ball xB RB] at himg
  have hfactor : ∀ p : Rd d,
      Complex.exp (-(Complex.I * (inner ℝ (xB + p) h : ℂ))) =
        Complex.exp (-(Complex.I * (inner ℝ xB h : ℂ))) *
          Complex.exp (-(Complex.I * (inner ℝ p h : ℂ))) := by
    intro p
    rw [inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hhat : hatInd_cont (Metric.ball xB RB) h =
      Complex.exp (-(Complex.I * (inner ℝ xB h : ℂ))) *
        hatInd_cont (Metric.ball (0 : Rd d) RB) h := by
    unfold hatInd_cont
    rw [himg]
    simp_rw [hfactor]
    rw [integral_const_mul]
  rw [hhat, norm_mul]
  have hnorm1 : ‖Complex.exp (-(Complex.I * (inner ℝ xB h : ℂ)))‖ = 1 := by
    have hexp : -(Complex.I * (inner ℝ xB h : ℂ)) = (-inner ℝ xB h : ℝ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm1, one_mul]

private lemma V_cont_ball_translate {d : ℕ} (xA xB : Rd d) (RA RB : ℝ) :
    V_cont (Metric.ball xA RA) (Metric.ball xB RB) =
      V_cont (Metric.ball (0 : Rd d) RA) (Metric.ball (0 : Rd d) RB) := by
  unfold V_cont
  congr 1
  simp_rw [norm_hatInd_cont_ball_center xB RB]
  have hbij : Function.Bijective (fun x : Rd d => xA + x) := (Equiv.addLeft xA).bijective
  have himgA : (fun x : Rd d => xA + x) '' Metric.ball (0 : Rd d) RA = Metric.ball xA RA :=
    image_add_ball xA RA
  rw [← himgA, ← Set.image_compl_eq hbij]
  rw [(measurePreserving_add_left (volume : Measure (Rd d)) xA).setIntegral_image_emb
    (MeasurableEquiv.addLeft xA).measurableEmbedding]
  congr 1
  ext y
  rw [(measurePreserving_add_left (volume : Measure (Rd d)) xA).setIntegral_image_emb
    (MeasurableEquiv.addLeft xA).measurableEmbedding]
  congr 1
  ext x
  have hsub : (xA + y) - (xA + x) = y - x := by abel
  rw [hsub]

private noncomputable def scaleEquiv {d : ℕ} (r : ℝ) (hr : r ≠ 0) : Rd d ≃ₗ[ℝ] Rd d where
  toFun x := r • x
  invFun x := r⁻¹ • x
  map_add' x y := smul_add r x y
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_smul, mul_comm]
  left_inv x := inv_smul_smul₀ hr x
  right_inv x := smul_inv_smul₀ hr x

private lemma image_smul_ball_zero {d : ℕ} {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (fun x : Rd d => c • x) '' Metric.ball (0 : Rd d) r = Metric.ball (0 : Rd d) (c * r) := by
  ext y
  simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_lt_mul_of_pos_left hx hc
  · intro hy
    refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      c⁻¹ * ‖y‖ < c⁻¹ * (c * r) := mul_lt_mul_of_pos_left hy (inv_pos.mpr hc)
      _ = r := inv_mul_cancel_left₀ hc.ne' r

private lemma V_cont_ball_dilate {d : ℕ} (hd : 1 ≤ d) {RA RB : ℝ} (hRA : 0 < RA) (hRB : 0 < RB) :
    V_cont (Metric.ball (0 : Rd d) RA) (Metric.ball (0 : Rd d) RB) =
      V_cont (Metric.ball (0 : Rd d) (RA * RB)) (Metric.ball (0 : Rd d) 1) := by
  let M : Rd d ≃ₗ[ℝ] Rd d := scaleEquiv RB hRB.ne'
  have hM_img : M '' Metric.ball (0 : Rd d) RA = Metric.ball (0 : Rd d) (RA * RB) := by
    change (fun x : Rd d => RB • x) '' Metric.ball (0 : Rd d) RA = _
    rw [image_smul_ball_zero hRB hRA, mul_comm]
  have hadj : LinearMap.adjoint M.symm.toLinearMap = M.symm.toLinearMap := by
    symm
    rw [LinearMap.eq_adjoint_iff]
    intro x y
    change inner ℝ (RB⁻¹ • x) y = inner ℝ x (RB⁻¹ • y)
    rw [real_inner_smul_left, real_inner_smul_right]
  have hN_img : (LinearMap.adjoint M.symm.toLinearMap) '' Metric.ball (0 : Rd d) RB =
      Metric.ball (0 : Rd d) 1 := by
    rw [hadj]
    change (fun x : Rd d => RB⁻¹ • x) '' Metric.ball (0 : Rd d) RB = _
    rw [image_smul_ball_zero (inv_pos.mpr hRB) hRB, inv_mul_cancel₀ hRB.ne']
  have hinv := affine_invariance_V_proof hd M
    (Metric.ball (0 : Rd d) RA) (Metric.ball (0 : Rd d) RB)
    measurableSet_ball measure_ball_ne_top measurableSet_ball measure_ball_ne_top
  rw [hM_img, hN_img] at hinv
  exact hinv.symm

private lemma pow_succ_sub_pow_succ_le :
    ∀ (n : ℕ) {a b : ℝ}, 0 ≤ b → b ≤ a →
      a ^ (n + 1) - b ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) * a ^ n * (a - b)
  | 0, _, _, _, _ => by simp
  | n + 1, a, b, hb0, hba => by
    have ha0 : 0 ≤ a := hb0.trans hba
    have hab : 0 ≤ a - b := sub_nonneg.mpr hba
    have ih := pow_succ_sub_pow_succ_le n hb0 hba
    have h1 : a * (a ^ (n + 1) - b ^ (n + 1)) ≤
        ((n + 1 : ℕ) : ℝ) * a ^ (n + 1) * (a - b) := by
      calc
        a * (a ^ (n + 1) - b ^ (n + 1))
            ≤ a * (((n + 1 : ℕ) : ℝ) * a ^ n * (a - b)) :=
          mul_le_mul_of_nonneg_left ih ha0
        _ = ((n + 1 : ℕ) : ℝ) * a ^ (n + 1) * (a - b) := by
          rw [pow_succ]; ring
    have h2 : b ^ (n + 1) * (a - b) ≤ a ^ (n + 1) * (a - b) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 hba (n + 1)) hab
    calc
      a ^ (n + 1 + 1) - b ^ (n + 1 + 1)
          = a * (a ^ (n + 1) - b ^ (n + 1)) + b ^ (n + 1) * (a - b) := by
        simp only [pow_succ]; ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * a ^ (n + 1) * (a - b) + a ^ (n + 1) * (a - b) :=
        add_le_add h1 h2
      _ = ((n + 1 + 1 : ℕ) : ℝ) * a ^ (n + 1) * (a - b) := by
        push_cast; ring

private lemma pow_sub_pow_le {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) :
    a ^ d - b ^ d ≤ (d : ℝ) * a ^ (d - 1) * (a - b) := by
  have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
  have h := pow_succ_sub_pow_succ_le (d - 1) hb0 hba
  rwa [hd_eq] at h

private lemma phi_cont_ball_le_strip {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (h : Rd d) :
    phi_cont (Metric.ball (0 : Rd d) R) h ≤
      (d : ℝ) * omega_d d * R ^ (d - 1) * ‖h‖ := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hω : 0 < omega_d d := omega_d_pos d
  rcases lt_or_ge ‖h‖ R with hh | hh
  · have hsub : Metric.ball (0 : Rd d) R \ (h +ᵥ Metric.ball (0 : Rd d) R) ⊆
        Metric.ball (0 : Rd d) R \ Metric.ball (0 : Rd d) (R - ‖h‖) := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      intro hx_in
      apply hx.2
      rw [Metric.mem_ball, dist_zero_right] at hx_in
      have hxh : x - h ∈ Metric.ball (0 : Rd d) R := by
        rw [Metric.mem_ball, dist_zero_right]
        calc
          ‖x - h‖ ≤ ‖x‖ + ‖h‖ := norm_sub_le x h
          _ < (R - ‖h‖) + ‖h‖ := by linarith
          _ = R := by ring
      refine ⟨x - h, hxh, ?_⟩
      change h +ᵥ (x - h) = x
      rw [vadd_eq_add]
      abel
    have hfin : volume (Metric.ball (0 : Rd d) R \ Metric.ball (0 : Rd d) (R - ‖h‖)) ≠ ⊤ :=
      measure_ne_top_of_subset sdiff_subset measure_ball_ne_top
    calc
      phi_cont (Metric.ball (0 : Rd d) R) h
          ≤ volume.real (Metric.ball (0 : Rd d) R \ Metric.ball (0 : Rd d) (R - ‖h‖)) :=
        measureReal_mono hsub hfin
      _ = volume.real (Metric.ball (0 : Rd d) R) -
            volume.real (Metric.ball (0 : Rd d) (R - ‖h‖)) :=
        measureReal_sdiff (Metric.ball_subset_ball (sub_le_self R (norm_nonneg h)))
          measurableSet_ball measure_ball_ne_top
      _ = (R ^ d - (R - ‖h‖) ^ d) * omega_d d := by
        rw [volume_real_ball hd 0 hR.le, volume_real_ball hd 0 (by linarith)]
        ring
      _ ≤ ((d : ℝ) * R ^ (d - 1) * (R - (R - ‖h‖))) * omega_d d :=
        mul_le_mul_of_nonneg_right
          (pow_sub_pow_le hd (by linarith) (sub_le_self R (norm_nonneg h))) hω.le
      _ = (d : ℝ) * omega_d d * R ^ (d - 1) * ‖h‖ := by ring
  · have hvol : phi_cont (Metric.ball (0 : Rd d) R) h ≤ R ^ d * omega_d d :=
      (phi_cont_le_vol measure_ball_ne_top h).trans_eq (volume_real_ball hd 0 hR.le)
    have hRd : R ^ d = R ^ (d - 1) * R := by
      conv_lhs => rw [← Nat.sub_add_cancel hd]
      rw [pow_succ]
    calc
      phi_cont (Metric.ball (0 : Rd d) R) h ≤ R ^ d * omega_d d := hvol
      _ = (omega_d d * R ^ (d - 1) * R) * 1 := by rw [hRd]; ring
      _ ≤ (omega_d d * R ^ (d - 1) * R) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ = (d : ℝ) * omega_d d * R ^ (d - 1) * R := by ring
      _ ≤ (d : ℝ) * omega_d d * R ^ (d - 1) * ‖h‖ :=
        mul_le_mul_of_nonneg_left hh (by positivity)

private lemma setIntegral_union_le {d : ℕ} {F : Rd d → ℝ}
    (hF_int : Integrable F) (hF_nn : ∀ h, 0 ≤ F h)
    {A B : Set (Rd d)} (hAm : MeasurableSet A) (hBm : MeasurableSet B) :
    ∫ h in A ∪ B, F h ≤ (∫ h in A, F h) + (∫ h in B, F h) := by
  have hunion : A ∪ B = A ∪ (B \ A) := union_sdiff_self.symm
  rw [hunion, setIntegral_union disjoint_sdiff_self_right (hBm.diff hAm)
    hF_int.integrableOn hF_int.integrableOn]
  have hle : ∫ h in B \ A, F h ≤ ∫ h in B, F h :=
    setIntegral_mono_set hF_int.integrableOn
      (Filter.Eventually.of_forall hF_nn) (Filter.Eventually.of_forall sdiff_subset)
  linarith

private lemma setIntegral_biUnion_finset_le {d : ℕ} {F : Rd d → ℝ}
    (hF_int : Integrable F) (hF_nn : ∀ h, 0 ≤ F h)
    (E : ℕ → Set (Rd d)) (hEm : ∀ k, MeasurableSet (E k)) (s : Finset ℕ) :
    (∫ h in ⋃ k ∈ s, E k, F h) ≤ ∑ k ∈ s, ∫ h in E k, F h := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hunion : (⋃ k ∈ insert a s, E k) = E a ∪ (⋃ k ∈ s, E k) := by
      ext x; simp
    have hm_s : MeasurableSet (⋃ k ∈ s, E k) :=
      Finset.measurableSet_biUnion s (fun k _ => hEm k)
    rw [hunion, Finset.sum_insert ha]
    exact (setIntegral_union_le hF_int hF_nn (hEm a) hm_s).trans (by linarith)

private lemma setIntegral_le_const_mul_vol {d : ℕ} {F : Rd d → ℝ}
    (hF_nn : ∀ h, 0 ≤ F h) {S : Set (Rd d)} (hS : volume S < ⊤)
    {M : ℝ} (hM : ∀ h ∈ S, F h ≤ M) :
    ∫ h in S, F h ≤ M * volume.real S := by
  calc
    ∫ h in S, F h ≤ ‖∫ h in S, F h‖ := by
      rw [Real.norm_eq_abs]
      exact le_abs_self _
    _ ≤ M * volume.real S := by
      refine norm_setIntegral_le_of_norm_le_const hS ?_
      intro h hh
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn h)]
      exact hM h hh

private lemma exists_dyadic_shell :
    ∀ {M : ℕ} {t : ℝ}, 1 < t → t ≤ (2 : ℝ) ^ M →
      ∃ k ∈ Finset.range M, (2 : ℝ) ^ k < t ∧ t ≤ (2 : ℝ) ^ (k + 1)
  | 0, _, ht1, ht0 => by
    simp only [pow_zero] at ht0
    linarith
  | M + 1, t, ht1, htM => by
    rcases le_or_gt t ((2 : ℝ) ^ M) with hle | hgt
    · obtain ⟨k, hk, h1, h2⟩ := exists_dyadic_shell ht1 hle
      exact ⟨k, by simp only [Finset.mem_range] at hk ⊢; omega, h1, h2⟩
    · exact ⟨M, by simp only [Finset.mem_range]; omega, hgt, htM⟩

private lemma nat_cast_le_two_pow : ∀ n : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := nat_cast_le_two_pow n
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ]
    linarith

private lemma sum_inv_two_pow_eq :
    ∀ N : ℕ, (∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ k)) = 2 - 2 * ((2 : ℝ)⁻¹ ^ N)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_inv_two_pow_eq N, pow_succ]
    have hhalf : (2 : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
    calc
      2 - 2 * ((2 : ℝ)⁻¹ ^ N) + (2 : ℝ)⁻¹ ^ N
          = 2 - ((2 : ℝ)⁻¹ ^ N) * 1 := by ring
      _ = 2 - ((2 : ℝ)⁻¹ ^ N) * ((2 : ℝ) * (2 : ℝ)⁻¹) := by rw [hhalf]
      _ = 2 - 2 * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹) := by ring

private lemma sum_inv_two_pow_le_two (N : ℕ) :
    (∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ k)) ≤ 2 := by
  rw [sum_inv_two_pow_eq N]
  have hnn : 0 ≤ 2 * ((2 : ℝ)⁻¹ ^ N) := by positivity
  linarith

private lemma V_cont_ball_le_X {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1) ≤
      ((omega_d d) ^ 2 / (2 * Real.pi) ^ d) * R ^ d := by
  obtain ⟨hF_int, hF_eq⟩ :=
    lemma_3_1_V_cont (A := Metric.ball (0 : Rd d) R) (B := Metric.ball (0 : Rd d) 1)
      measurableSet_ball measure_ball_ne_top measurableSet_ball measure_ball_ne_top
  obtain ⟨hP_int, hP_eq⟩ :=
    plancherel_ind_cont (B := Metric.ball (0 : Rd d) 1)
      measurableSet_ball measure_ball_ne_top
  have h2pi2 : 0 < (2 * Real.pi) ^ (2 * d) := by positivity
  have h2pi_ne : (2 * Real.pi) ^ d ≠ 0 := by positivity
  have hmono :
      (∫ h : Rd d, ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 *
        phi_cont (Metric.ball (0 : Rd d) R) h) ≤
      ∫ h : Rd d, (R ^ d * omega_d d) *
        ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 := by
    refine integral_mono hF_int (hP_int.const_mul (R ^ d * omega_d d)) ?_
    intro h
    have hphi : phi_cont (Metric.ball (0 : Rd d) R) h ≤ R ^ d * omega_d d :=
      (phi_cont_le_vol measure_ball_ne_top h).trans_eq (volume_real_ball hd 0 hR.le)
    calc
      ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 *
          phi_cont (Metric.ball (0 : Rd d) R) h
          ≤ ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 * (R ^ d * omega_d d) :=
        mul_le_mul_of_nonneg_left hphi (sq_nonneg _)
      _ = (R ^ d * omega_d d) * ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 :=
        mul_comm _ _
  have hmul : (2 * Real.pi) ^ (2 * d) *
      V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1) ≤
      (2 * Real.pi) ^ (2 * d) * (((omega_d d) ^ 2 / (2 * Real.pi) ^ d) * R ^ d) := by
    rw [hF_eq]
    refine hmono.trans_eq ?_
    rw [integral_const_mul, hP_eq]
    have h2d : (2 * Real.pi) ^ (2 * d) = (2 * Real.pi) ^ d * (2 * Real.pi) ^ d := by
      have hd2 : 2 * d = d + d := by omega
      rw [hd2, pow_add]
    have hvol1 : volume.real (Metric.ball (0 : Rd d) 1) = omega_d d := rfl
    rw [hvol1, h2d]
    calc
      (R ^ d * omega_d d) * ((2 * Real.pi) ^ d * omega_d d)
          = (2 * Real.pi) ^ d * ((omega_d d) ^ 2) * R ^ d := by ring
      _ = (2 * Real.pi) ^ d * (((omega_d d) ^ 2 / (2 * Real.pi) ^ d) * (2 * Real.pi) ^ d) *
            R ^ d := by
        rw [div_mul_cancel₀ _ h2pi_ne]
      _ = (2 * Real.pi) ^ d * (2 * Real.pi) ^ d *
            (((omega_d d) ^ 2 / (2 * Real.pi) ^ d) * R ^ d) := by ring
  exact le_of_mul_le_mul_left hmul h2pi2

private lemma integral_ball_one_le {d : ℕ} (hd : 1 ≤ d) {C : ℝ} (hC_pos : 0 < C)
    (hC_decay : ∀ h : Rd d,
      ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 ≤
        C * (max (1 : ℝ) ‖h‖) ^ (-((d + 1 : ℕ) : ℝ)))
    {R : ℝ} (hR1 : 1 ≤ R) :
    (2 * Real.pi) ^ (2 * d) *
        V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1) ≤
      C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 *
        (4 + Real.log R / Real.log 2) * R ^ (d - 1) := by
  have hR_pos : 0 < R := by linarith
  have hω : 0 < omega_d d := omega_d_pos d
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let F : Rd d → ℝ := fun h =>
    ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 *
      phi_cont (Metric.ball (0 : Rd d) R) h
  obtain ⟨hF_int, hF_eq⟩ :=
    lemma_3_1_V_cont (A := Metric.ball (0 : Rd d) R) (B := Metric.ball (0 : Rd d) 1)
      measurableSet_ball measure_ball_ne_top measurableSet_ball measure_ball_ne_top
  have hF_nn : ∀ h : Rd d, 0 ≤ F h := fun h =>
    mul_nonneg (sq_nonneg _) (phi_cont_nonneg _ h)
  let K : ℕ := Nat.ceil (Real.log R / Real.log 2)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv_nn : 0 ≤ Real.log R / Real.log 2 :=
    div_nonneg (Real.log_nonneg hR1) hlog2_pos.le
  have hR_le_2K : R ≤ (2 : ℝ) ^ K := by
    have h1 : Real.log R ≤ (K : ℝ) * Real.log 2 :=
      (div_le_iff₀ hlog2_pos).mp (Nat.le_ceil _)
    rw [← Real.log_pow 2 K] at h1
    exact (Real.log_le_log_iff hR_pos (by positivity)).mp h1
  have hK_le : (K : ℝ) ≤ 1 + Real.log R / Real.log 2 := by
    linarith [Nat.ceil_lt_add_one hdiv_nn]
  let E₁ : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
  let E₂ : ℕ → Set (Rd d) := fun k =>
    Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ (k + 1)) \
      Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ k)
  let E₃ : ℕ → Set (Rd d) := fun k =>
    Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ (k + 1) * R) \
      Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ k * R)
  have hI₁ : ∫ h in E₁, F h ≤ C * (d : ℝ) * (omega_d d) ^ 2 * R ^ (d - 1) := by
    have hpt : ∀ h ∈ E₁, F h ≤ C * ((d : ℝ) * omega_d d * R ^ (d - 1)) := by
      intro h hh
      rw [Metric.mem_closedBall, dist_zero_right] at hh
      have hdecay1 : ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 ≤ C := by
        simpa only [max_eq_left hh, Real.one_rpow, mul_one] using hC_decay h
      have hphi1 : phi_cont (Metric.ball (0 : Rd d) R) h ≤
          (d : ℝ) * omega_d d * R ^ (d - 1) := by
        calc
          phi_cont (Metric.ball (0 : Rd d) R) h
              ≤ (d : ℝ) * omega_d d * R ^ (d - 1) * ‖h‖ :=
            phi_cont_ball_le_strip hd hR_pos h
          _ ≤ (d : ℝ) * omega_d d * R ^ (d - 1) * 1 :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = (d : ℝ) * omega_d d * R ^ (d - 1) := mul_one _
      exact mul_le_mul hdecay1 hphi1 (phi_cont_nonneg _ h) hC_pos.le
    calc
      ∫ h in E₁, F h ≤ (C * ((d : ℝ) * omega_d d * R ^ (d - 1))) * volume.real E₁ :=
        setIntegral_le_const_mul_vol hF_nn measure_closedBall_lt_top hpt
      _ = C * (d : ℝ) * (omega_d d) ^ 2 * R ^ (d - 1) := by
        rw [volume_real_closedBall (0 : Rd d) zero_le_one, one_pow]
        ring
  have hI₂_each : ∀ k : ℕ,
      ∫ h in E₂ k, F h ≤ C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1) := by
    intro k
    have hk_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpt : ∀ h ∈ E₂ k,
        F h ≤ C * (d : ℝ) * omega_d d * R ^ (d - 1) * (((2 : ℝ) ^ k) ^ d)⁻¹ := by
      intro h hh
      have h_lo : (2 : ℝ) ^ k < ‖h‖ := by
        have hnot : h ∉ Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ k) := hh.2
        rw [Metric.mem_closedBall, dist_zero_right] at hnot
        exact not_le.mp hnot
      have h_one : (1 : ℝ) ≤ ‖h‖ := hk_one.trans h_lo.le
      have h_pos : 0 < ‖h‖ := by linarith
      have hdecay2 : ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 ≤
          C * (‖h‖ ^ (d + 1))⁻¹ := by
        have hd0 := hC_decay h
        rwa [max_eq_right h_one, Real.rpow_neg h_pos.le, Real.rpow_natCast] at hd0
      have hphi2 := phi_cont_ball_le_strip hd hR_pos h
      calc
        F h ≤ (C * (‖h‖ ^ (d + 1))⁻¹) * ((d : ℝ) * omega_d d * R ^ (d - 1) * ‖h‖) :=
          mul_le_mul hdecay2 hphi2 (phi_cont_nonneg _ h) (by positivity)
        _ = C * (d : ℝ) * omega_d d * R ^ (d - 1) * ((‖h‖ ^ d)⁻¹ * (‖h‖⁻¹ * ‖h‖)) := by
          rw [pow_succ, mul_inv]
          ring
        _ = C * (d : ℝ) * omega_d d * R ^ (d - 1) * (‖h‖ ^ d)⁻¹ := by
          rw [inv_mul_cancel₀ h_pos.ne', mul_one]
        _ ≤ C * (d : ℝ) * omega_d d * R ^ (d - 1) * (((2 : ℝ) ^ k) ^ d)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h_lo.le d)
    have hfin2 : volume (E₂ k) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
    have hvol2 : volume.real (E₂ k) ≤ ((2 : ℝ) ^ (k + 1)) ^ d * omega_d d := by
      calc
        volume.real (E₂ k) ≤
            volume.real (Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ (k + 1))) :=
          measureReal_mono sdiff_subset measure_closedBall_lt_top.ne
        _ = ((2 : ℝ) ^ (k + 1)) ^ d * omega_d d :=
          volume_real_closedBall (0 : Rd d) (by positivity)
    have hpow : ((2 : ℝ) ^ (k + 1)) ^ d = ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ d := by
      rw [pow_succ, mul_pow]
    have hne : ((2 : ℝ) ^ k) ^ d ≠ 0 := by positivity
    calc
      ∫ h in E₂ k, F h ≤
          (C * (d : ℝ) * omega_d d * R ^ (d - 1) * (((2 : ℝ) ^ k) ^ d)⁻¹) *
            volume.real (E₂ k) :=
        setIntegral_le_const_mul_vol hF_nn hfin2 hpt
      _ ≤ (C * (d : ℝ) * omega_d d * R ^ (d - 1) * (((2 : ℝ) ^ k) ^ d)⁻¹) *
            (((2 : ℝ) ^ (k + 1)) ^ d * omega_d d) :=
        mul_le_mul_of_nonneg_left hvol2 (by positivity)
      _ = (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) *
            ((((2 : ℝ) ^ k) ^ d)⁻¹ * ((2 : ℝ) ^ k) ^ d) := by
        rw [hpow]; ring
      _ = C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1) := by
        rw [inv_mul_cancel₀ hne, mul_one]
  have hI₂ : (∫ h in ⋃ k ∈ Finset.range K, E₂ k, F h) ≤
      (K : ℝ) * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by
    calc
      (∫ h in ⋃ k ∈ Finset.range K, E₂ k, F h)
          ≤ ∑ k ∈ Finset.range K, ∫ h in E₂ k, F h :=
        setIntegral_biUnion_finset_le hF_int hF_nn E₂
          (fun _ => measurableSet_closedBall.diff measurableSet_closedBall) (Finset.range K)
      _ ≤ ∑ _k ∈ Finset.range K,
            (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) :=
        Finset.sum_le_sum (fun k _ => hI₂_each k)
      _ = (K : ℝ) * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hI₃_each : ∀ k : ℕ,
      ∫ h in E₃ k, F h ≤
        (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) * ((2 : ℝ)⁻¹ ^ k) := by
    intro k
    have hk_one : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hkR_one : (1 : ℝ) ≤ (2 : ℝ) ^ k * R := by
      calc
        (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (2 : ℝ) ^ k * R := mul_le_mul hk_one hR1 zero_le_one (by positivity)
    have hpt : ∀ h ∈ E₃ k,
        F h ≤ C * (((2 : ℝ) ^ k * R) ^ (d + 1))⁻¹ * (R ^ d * omega_d d) := by
      intro h hh
      have h_lo : (2 : ℝ) ^ k * R < ‖h‖ := by
        have hnot : h ∉ Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ k * R) := hh.2
        rw [Metric.mem_closedBall, dist_zero_right] at hnot
        exact not_le.mp hnot
      have h_one : (1 : ℝ) ≤ ‖h‖ := hkR_one.trans h_lo.le
      have h_pos : 0 < ‖h‖ := by linarith
      have hdecay3 : ‖hatInd_cont (Metric.ball (0 : Rd d) 1) h‖ ^ 2 ≤
          C * (((2 : ℝ) ^ k * R) ^ (d + 1))⁻¹ := by
        have hd0 := hC_decay h
        rw [max_eq_right h_one, Real.rpow_neg h_pos.le, Real.rpow_natCast] at hd0
        refine hd0.trans (mul_le_mul_of_nonneg_left ?_ hC_pos.le)
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h_lo.le (d + 1))
      have hphi3 : phi_cont (Metric.ball (0 : Rd d) R) h ≤ R ^ d * omega_d d :=
        (phi_cont_le_vol measure_ball_ne_top h).trans_eq (volume_real_ball hd 0 hR_pos.le)
      exact mul_le_mul hdecay3 hphi3 (phi_cont_nonneg _ h) (by positivity)
    have hfin3 : volume (E₃ k) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
    have hvol3 : volume.real (E₃ k) ≤ ((2 : ℝ) ^ (k + 1) * R) ^ d * omega_d d := by
      calc
        volume.real (E₃ k) ≤
            volume.real (Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ (k + 1) * R)) :=
          measureReal_mono sdiff_subset measure_closedBall_lt_top.ne
        _ = ((2 : ℝ) ^ (k + 1) * R) ^ d * omega_d d :=
          volume_real_closedBall (0 : Rd d) (by positivity)
    have hRd2 : R ^ d * omega_d d = R ^ (d - 1) * R * omega_d d := by
      have hRd : R ^ d = R ^ (d - 1) * R := by
        conv_lhs => rw [← Nat.sub_add_cancel hd]
        rw [pow_succ]
      rw [hRd]
    have h1 : (((2 : ℝ) ^ k * R) ^ (d + 1))⁻¹ =
        (((2 : ℝ) ^ k) ^ d)⁻¹ * ((2 : ℝ)⁻¹ ^ k) * (R ^ d)⁻¹ * R⁻¹ := by
      rw [mul_pow, pow_succ ((2 : ℝ) ^ k) d, pow_succ R d]
      simp only [mul_inv, inv_pow]
      ring
    have h2 : ((2 : ℝ) ^ (k + 1) * R) ^ d = ((2 : ℝ) ^ k) ^ d * (2 : ℝ) ^ d * R ^ d := by
      rw [mul_pow, pow_succ, mul_pow]
    have hne1 : ((2 : ℝ) ^ k) ^ d ≠ 0 := by positivity
    have hne2 : R ^ d ≠ 0 := by positivity
    have hne3 : R ≠ 0 := hR_pos.ne'
    calc
      ∫ h in E₃ k, F h ≤
          (C * (((2 : ℝ) ^ k * R) ^ (d + 1))⁻¹ * (R ^ d * omega_d d)) *
            volume.real (E₃ k) :=
        setIntegral_le_const_mul_vol hF_nn hfin3 hpt
      _ ≤ (C * (((2 : ℝ) ^ k * R) ^ (d + 1))⁻¹ * (R ^ d * omega_d d)) *
            (((2 : ℝ) ^ (k + 1) * R) ^ d * omega_d d) :=
        mul_le_mul_of_nonneg_left hvol3 (by positivity)
      _ = (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1) * ((2 : ℝ)⁻¹ ^ k)) *
            ((((2 : ℝ) ^ k) ^ d)⁻¹ * ((2 : ℝ) ^ k) ^ d) *
            ((R ^ d)⁻¹ * R ^ d) * (R⁻¹ * R) := by
        rw [hRd2, h1, h2]; ring
      _ = (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) * ((2 : ℝ)⁻¹ ^ k) := by
        rw [inv_mul_cancel₀ hne1, inv_mul_cancel₀ hne2, inv_mul_cancel₀ hne3]
        ring
  have hI₃ : ∀ N : ℕ, (∫ h in ⋃ k ∈ Finset.range N, E₃ k, F h) ≤
      2 * (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by
    intro N
    calc
      (∫ h in ⋃ k ∈ Finset.range N, E₃ k, F h)
          ≤ ∑ k ∈ Finset.range N, ∫ h in E₃ k, F h :=
        setIntegral_biUnion_finset_le hF_int hF_nn E₃
          (fun _ => measurableSet_closedBall.diff measurableSet_closedBall) (Finset.range N)
      _ ≤ ∑ k ∈ Finset.range N,
            (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) * ((2 : ℝ)⁻¹ ^ k) :=
        Finset.sum_le_sum (fun k _ => hI₃_each k)
      _ = (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) *
            ∑ k ∈ Finset.range N, ((2 : ℝ)⁻¹ ^ k) := by
        rw [← Finset.mul_sum]
      _ ≤ (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two N) (by positivity)
      _ = 2 * (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by ring
  let S : ℕ → Set (Rd d) := fun N => Metric.closedBall (0 : Rd d) ((2 : ℝ) ^ N * R)
  have hcover : ∀ N : ℕ,
      S N ⊆ (E₁ ∪ ⋃ k ∈ Finset.range K, E₂ k) ∪ ⋃ k ∈ Finset.range N, E₃ k := by
    intro N h hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    rcases le_or_gt ‖h‖ 1 with h1 | h1
    · left; left
      rwa [Metric.mem_closedBall, dist_zero_right]
    · rcases le_or_gt ‖h‖ R with hR | hR
      · left; right
        obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_shell h1 (hR.trans hR_le_2K)
        refine Set.mem_iUnion₂_of_mem hk ⟨?_, ?_⟩
        · rwa [Metric.mem_closedBall, dist_zero_right]
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact not_le.mpr hlo
      · right
        have ht1 : 1 < ‖h‖ / R := (one_lt_div hR_pos).mpr hR
        have htN : ‖h‖ / R ≤ (2 : ℝ) ^ N := (div_le_iff₀ hR_pos).mpr hh
        obtain ⟨k, hk, hlo, hhi⟩ := exists_dyadic_shell ht1 htN
        refine Set.mem_iUnion₂_of_mem hk ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact (div_le_iff₀ hR_pos).mp hhi
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact not_le.mpr ((lt_div_iff₀ hR_pos).mp hlo)
  have hS_bound : ∀ N : ℕ,
      ∫ h in S N, F h ≤
        C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 *
          (4 + Real.log R / Real.log 2) * R ^ (d - 1) := by
    intro N
    have hm1 : MeasurableSet E₁ := measurableSet_closedBall
    have hm2 : MeasurableSet (⋃ k ∈ Finset.range K, E₂ k) :=
      Finset.measurableSet_biUnion (Finset.range K)
        (fun _ _ => measurableSet_closedBall.diff measurableSet_closedBall)
    have hm3 : MeasurableSet (⋃ k ∈ Finset.range N, E₃ k) :=
      Finset.measurableSet_biUnion (Finset.range N)
        (fun _ _ => measurableSet_closedBall.diff measurableSet_closedBall)
    have hmono : ∫ h in S N, F h ≤
        ∫ h in (E₁ ∪ ⋃ k ∈ Finset.range K, E₂ k) ∪ ⋃ k ∈ Finset.range N, E₃ k, F h :=
      setIntegral_mono_set hF_int.integrableOn
        (Filter.Eventually.of_forall hF_nn) (Filter.Eventually.of_forall (hcover N))
    have hunion1 := setIntegral_union_le hF_int hF_nn (hm1.union hm2) hm3
    have hunion2 := setIntegral_union_le hF_int hF_nn hm1 hm2
    have h2d : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hB1 : C * (d : ℝ) * (omega_d d) ^ 2 * R ^ (d - 1) ≤
        1 * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by
      calc
        C * (d : ℝ) * (omega_d d) ^ 2 * R ^ (d - 1)
            = (C * (d : ℝ) * (omega_d d) ^ 2 * R ^ (d - 1)) * 1 := by ring
        _ ≤ (C * (d : ℝ) * (omega_d d) ^ 2 * R ^ (d - 1)) * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left h2d (by positivity)
        _ = 1 * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by ring
    have hB2 : (K : ℝ) * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) ≤
        (1 + Real.log R / Real.log 2) *
          (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) :=
      mul_le_mul_of_nonneg_right hK_le (by positivity)
    have hB3 : 2 * (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) ≤
        2 * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by
      calc
        2 * (C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1))
            = (2 * C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) * 1 := by ring
        _ ≤ (2 * C * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hd1 (by positivity)
        _ = 2 * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) := by ring
    have hsum_eq :
        1 * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) +
          (1 + Real.log R / Real.log 2) *
            (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) +
          2 * (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * R ^ (d - 1)) =
        C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 *
          (4 + Real.log R / Real.log 2) * R ^ (d - 1) := by ring
    linarith [hmono, hunion1, hunion2, hI₁, hI₂, hI₃ N, hB1, hB2, hB3, hsum_eq]
  have hS_meas : ∀ N : ℕ, MeasurableSet (S N) := fun _ => measurableSet_closedBall
  have hS_mono : Monotone S := by
    intro m n hmn
    refine Metric.closedBall_subset_closedBall ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmn) hR_pos.le
  have hS_univ : (⋃ N : ℕ, S N) = Set.univ := by
    ext h
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨Nat.ceil ‖h‖, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖h‖ ≤ (Nat.ceil ‖h‖ : ℝ) := Nat.le_ceil ‖h‖
      _ ≤ (2 : ℝ) ^ (Nat.ceil ‖h‖) := nat_cast_le_two_pow (Nat.ceil ‖h‖)
      _ = (2 : ℝ) ^ (Nat.ceil ‖h‖) * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ) ^ (Nat.ceil ‖h‖) * R :=
        mul_le_mul_of_nonneg_left hR1 (by positivity)
  have hF_intOn : IntegrableOn F (⋃ N : ℕ, S N) volume := by
    rw [hS_univ]
    exact hF_int.integrableOn
  have htend := tendsto_setIntegral_of_monotone hS_meas hS_mono hF_intOn
  rw [hS_univ, MeasureTheory.setIntegral_univ] at htend
  rw [hF_eq]
  exact le_of_tendsto' htend hS_bound

theorem balls_upper_bound_proof (d : ℕ) (hd : 1 ≤ d) (hDecay : UnitBallFourierDecay d) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (xA xB : Rd d) (RA RB : ℝ), 0 < RA → 0 < RB →
        1 ≤ X_cont (Metric.ball xA RA) (Metric.ball xB RB) →
        V_cont (Metric.ball xA RA) (Metric.ball xB RB) ≤
          C_d * (X_cont (Metric.ball xA RA) (Metric.ball xB RB)) ^ (1 - (1 : ℝ) / (d : ℝ)) *
            Real.log (2 + X_cont (Metric.ball xA RA) (Metric.ball xB RB)) := by
  obtain ⟨C, hC_pos, hC_decay⟩ := hDecay
  have hω : 0 < omega_d d := omega_d_pos d
  have h2pi : 0 < (2 * Real.pi) ^ d := by positivity
  have h2pi2 : 0 < (2 * Real.pi) ^ (2 * d) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let α : ℝ := (omega_d d) ^ 2 / (2 * Real.pi) ^ d
  have hα_pos : 0 < α := div_pos (pow_pos hω 2) h2pi
  let p : ℝ := 1 - (1 : ℝ) / (d : ℝ)
  have hp_nn : 0 ≤ p := by
    dsimp only [p]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [(div_le_one hd_pos).mpr hd1]
  have hαp_pos : 0 < α ^ p := Real.rpow_pos_of_pos hα_pos p
  let K_log : ℝ := (4 + |Real.log (α⁻¹)| / Real.log 2) / Real.log 3 + 1 / Real.log 2
  have hK_log_pos : 0 < K_log := by
    dsimp only [K_log]
    have h1 : 0 ≤ |Real.log (α⁻¹)| / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
    positivity
  let C₁ : ℝ := α / Real.log 3
  have hC₁_pos : 0 < C₁ := div_pos hα_pos hlog3
  let C₂ : ℝ := ((2 * Real.pi) ^ (2 * d))⁻¹ *
    (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 * K_log * (α ^ p)⁻¹)
  have hC₂_pos : 0 < C₂ := by
    dsimp only [C₂]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    positivity
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, ?_⟩
  intro xA xB RA RB hRA hRB hX1
  set X : ℝ := X_cont (Metric.ball xA RA) (Metric.ball xB RB)
  set R : ℝ := RA * RB
  have hR_pos : 0 < R := mul_pos hRA hRB
  have hX_eq : X = α * R ^ d := by
    dsimp only [X, X_cont, α, R]
    rw [volume_real_ball hd xA hRA.le, volume_real_ball hd xB hRB.le, mul_pow]
    ring
  have hV_red : V_cont (Metric.ball xA RA) (Metric.ball xB RB) =
      V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1) := by
    rw [V_cont_ball_translate xA xB RA RB, V_cont_ball_dilate hd hRA hRB]
  rw [hV_red]
  have hXp_ge1 : (1 : ℝ) ≤ X ^ p := Real.one_le_rpow hX1 hp_nn
  have hXp_nn : 0 ≤ X ^ p := by linarith
  have hlog2X_ge : Real.log 3 ≤ Real.log (2 + X) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog2X_nn : 0 ≤ Real.log (2 + X) := hlog3.le.trans hlog2X_ge
  rcases lt_or_ge R 1 with hR_lt1 | hR1
  · have hV_le_X : V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1) ≤ X := by
      rw [hX_eq]
      exact V_cont_ball_le_X hd hR_pos
    have hX_le_α : X ≤ α := by
      rw [hX_eq]
      calc
        α * R ^ d ≤ α * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hR_pos.le hR_lt1.le) hα_pos.le
        _ = α := mul_one α
    have hα_le : α ≤ C₁ * X ^ p * Real.log (2 + X) := by
      calc
        α = C₁ * 1 * Real.log 3 := by
          dsimp only [C₁]
          rw [mul_one, div_mul_cancel₀ _ hlog3.ne']
        _ ≤ C₁ * X ^ p * Real.log 3 := by
          refine mul_le_mul_of_nonneg_right ?_ hlog3.le
          exact mul_le_mul_of_nonneg_left hXp_ge1 hC₁_pos.le
        _ ≤ C₁ * X ^ p * Real.log (2 + X) :=
          mul_le_mul_of_nonneg_left hlog2X_ge (mul_nonneg hC₁_pos.le hXp_nn)
    have hC1_le : C₁ * X ^ p * Real.log (2 + X) ≤ (C₁ + C₂) * X ^ p * Real.log (2 + X) := by
      refine mul_le_mul_of_nonneg_right ?_ hlog2X_nn
      exact mul_le_mul_of_nonneg_right (by linarith) hXp_nn
    exact ((hV_le_X.trans hX_le_α).trans hα_le).trans hC1_le
  · have hRd_eq : R ^ d = α⁻¹ * X := by
      rw [hX_eq, inv_mul_cancel_left₀ hα_pos.ne']
    have hlogR_le : Real.log R ≤ |Real.log (α⁻¹)| + Real.log (2 + X) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlogRd : (d : ℝ) * Real.log R = Real.log (α⁻¹) + Real.log X := by
        rw [← Real.log_pow R d, hRd_eq,
          Real.log_mul (inv_ne_zero hα_pos.ne') (by linarith : X ≠ 0)]
      have h1 : Real.log R ≤ (d : ℝ) * Real.log R := by
        calc
          Real.log R = 1 * Real.log R := (one_mul _).symm
          _ ≤ (d : ℝ) * Real.log R :=
            mul_le_mul_of_nonneg_right hd1 (Real.log_nonneg hR1)
      have h2 : Real.log X ≤ Real.log (2 + X) :=
        Real.log_le_log (by linarith) (by linarith)
      have h3 : Real.log (α⁻¹) ≤ |Real.log (α⁻¹)| := le_abs_self _
      linarith
    have hfactor_log : 4 + Real.log R / Real.log 2 ≤ K_log * Real.log (2 + X) := by
      have hdiv : Real.log R / Real.log 2 ≤
          |Real.log (α⁻¹)| / Real.log 2 + (1 / Real.log 2) * Real.log (2 + X) := by
        calc
          Real.log R / Real.log 2 ≤
              (|Real.log (α⁻¹)| + Real.log (2 + X)) / Real.log 2 :=
            div_le_div_of_nonneg_right hlogR_le hlog2.le
          _ = |Real.log (α⁻¹)| / Real.log 2 + (1 / Real.log 2) * Real.log (2 + X) := by
            ring
      have hconst_le : 4 + |Real.log (α⁻¹)| / Real.log 2 ≤
          ((4 + |Real.log (α⁻¹)| / Real.log 2) / Real.log 3) * Real.log (2 + X) := by
        have hA_nn : 0 ≤ 4 + |Real.log (α⁻¹)| / Real.log 2 := by
          have : 0 ≤ |Real.log (α⁻¹)| / Real.log 2 := div_nonneg (abs_nonneg _) hlog2.le
          linarith
        calc
          4 + |Real.log (α⁻¹)| / Real.log 2
              = ((4 + |Real.log (α⁻¹)| / Real.log 2) / Real.log 3) * Real.log 3 := by
            rw [div_mul_cancel₀ _ hlog3.ne']
          _ ≤ ((4 + |Real.log (α⁻¹)| / Real.log 2) / Real.log 3) * Real.log (2 + X) :=
            mul_le_mul_of_nonneg_left hlog2X_ge (div_nonneg hA_nn hlog3.le)
      have hK_expand :
          ((4 + |Real.log (α⁻¹)| / Real.log 2) / Real.log 3) * Real.log (2 + X) +
            (1 / Real.log 2) * Real.log (2 + X) =
          K_log * Real.log (2 + X) := by
        dsimp only [K_log]; ring
      linarith [hdiv, hconst_le, hK_expand]
    have hXp_eq : X ^ p = α ^ p * R ^ (d - 1) := by
      rw [hX_eq, Real.mul_rpow hα_pos.le (pow_nonneg hR_pos.le d)]
      congr 1
      rw [← Real.rpow_natCast R d, ← Real.rpow_mul hR_pos.le]
      have hdp : (d : ℝ) * p = ((d - 1 : ℕ) : ℝ) := by
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        rw [Nat.cast_sub hd, Nat.cast_one]
        dsimp only [p]
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hd0]
      rw [hdp, Real.rpow_natCast]
    have hRd1_eq : R ^ (d - 1) = (α ^ p)⁻¹ * X ^ p := by
      rw [hXp_eq, inv_mul_cancel_left₀ hαp_pos.ne']
    have hint := integral_ball_one_le hd hC_pos hC_decay hR1
    have hV_le_C2 : V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1) ≤
        C₂ * X ^ p * Real.log (2 + X) := by
      calc
        V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1)
            = ((2 * Real.pi) ^ (2 * d))⁻¹ *
                ((2 * Real.pi) ^ (2 * d) *
                  V_cont (Metric.ball (0 : Rd d) R) (Metric.ball (0 : Rd d) 1)) := by
          rw [inv_mul_cancel_left₀ h2pi2.ne']
        _ ≤ ((2 * Real.pi) ^ (2 * d))⁻¹ *
              (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 *
                (4 + Real.log R / Real.log 2) * R ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr h2pi2.le)
        _ ≤ ((2 * Real.pi) ^ (2 * d))⁻¹ *
              (C * (d : ℝ) * (2 : ℝ) ^ d * (omega_d d) ^ 2 *
                (K_log * Real.log (2 + X)) * R ^ (d - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr h2pi2.le)
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hR_pos.le _)
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
          exact mul_le_mul_of_nonneg_left hfactor_log (by positivity)
        _ = C₂ * X ^ p * Real.log (2 + X) := by
          rw [hRd1_eq]
          dsimp only [C₂]
          ring
    have hC2_le : C₂ * X ^ p * Real.log (2 + X) ≤ (C₁ + C₂) * X ^ p * Real.log (2 + X) := by
      refine mul_le_mul_of_nonneg_right ?_ hlog2X_nn
      exact mul_le_mul_of_nonneg_right (by linarith) hXp_nn
    exact hV_le_C2.trans hC2_le

end FreeFermionEntanglement.Proofs.BallsUpper
