/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic

/-!
# Non-Vacuity Witnesses for Typed External Hypotheses

Demonstrates in Lean that the typed external input structures (`ContinuumSpectralData`,
`SharpDomainData`, `MinkowskiMixedVolumeBound`, `PettyProjectionBound`) are jointly
satisfiable on concrete objects.
-/

@[expose] public section

namespace FreeFermionEntanglement

open MeasureTheory Set
open scoped RealInnerProductSpace ENNReal Pointwise

private noncomputable def witnessLam (m : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then t else if k ≤ m then (1 - t) / (m : ℝ) else 0

private lemma witnessLam_zero (m : ℕ) (t : ℝ) : witnessLam m t 0 = t := by
  rw [witnessLam, if_pos rfl]

private lemma witnessLam_succ_of_lt {m k : ℕ} (t : ℝ) (hk : k < m) :
    witnessLam m t (k + 1) = (1 - t) / (m : ℝ) := by
  have hk0 : k + 1 ≠ 0 := by omega
  have hkm : k + 1 ≤ m := by omega
  rw [witnessLam, if_neg hk0, if_pos hkm]

private lemma witnessLam_eq_zero_of_not_mem_range (m : ℕ) (t : ℝ) {k : ℕ}
    (hk : k ∉ Finset.range (m + 1)) : witnessLam m t k = 0 := by
  rw [Finset.mem_range] at hk
  have hk0 : k ≠ 0 := by omega
  have hkm : ¬ k ≤ m := by omega
  rw [witnessLam, if_neg hk0, if_neg hkm]

private lemma witnessLam_mem_Icc {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (k : ℕ) :
    witnessLam m t k ∈ Set.Icc (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  unfold witnessLam
  split_ifs
  · exact ⟨ht0, ht1⟩
  · refine ⟨div_nonneg (by linarith) hm_pos.le, ?_⟩
    rw [div_le_one hm_pos]
    linarith
  · exact ⟨le_rfl, zero_le_one⟩

private lemma summable_witnessLam (m : ℕ) (t : ℝ) : Summable (witnessLam m t) :=
  summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun _ hk =>
    witnessLam_eq_zero_of_not_mem_range m t hk

private lemma tsum_witnessLam {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ∑' k : ℕ, witnessLam m t k = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk =>
    witnessLam_eq_zero_of_not_mem_range m t hk]
  rw [Finset.sum_range_succ' (witnessLam m t) m, witnessLam_zero]
  have hsum : ∑ k ∈ Finset.range m, witnessLam m t (k + 1) =
      ∑ _ ∈ Finset.range m, (1 - t) / (m : ℝ) :=
    Finset.sum_congr rfl fun k hk => witnessLam_succ_of_lt t (Finset.mem_range.mp hk)
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm (m : ℝ),
    div_mul_cancel₀ _ hm_ne]
  ring

private lemma tsum_witnessLam_var {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ∑' k : ℕ, witnessLam m t k * (1 - witnessLam m t k) =
      1 - (t ^ 2 + (1 - t) ^ 2 / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk => by
    rw [witnessLam_eq_zero_of_not_mem_range m t hk, zero_mul]]
  rw [Finset.sum_range_succ' (fun k => witnessLam m t k * (1 - witnessLam m t k)) m,
    witnessLam_zero]
  have hsum : ∑ k ∈ Finset.range m,
      witnessLam m t (k + 1) * (1 - witnessLam m t (k + 1)) =
      ∑ _ ∈ Finset.range m, ((1 - t) / (m : ℝ)) * (1 - (1 - t) / (m : ℝ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [witnessLam_succ_of_lt t (Finset.mem_range.mp hk)]
  rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    mul_comm (m : ℝ), div_mul_cancel₀ _ hm_ne]
  ring

/-- Witness that `ContinuumSpectralData A B` is satisfiable whenever `X_cont A B = 1`
and `0 < V_cont A B < 1` (constructed explicitly via a finite-support sequence of
eigenvalues in `[0, 1]` using the intermediate value theorem). -/
theorem exists_continuumSpectralData_unit_X {d : ℕ} (A B : Set (Rd d))
    (hX : X_cont A B = 1) (hVpos : 0 < V_cont A B) (hVlt : V_cont A B < 1) :
    Nonempty (ContinuumSpectralData A B) := by
  set V : ℝ := V_cont A B
  have h1V_pos : 0 < 1 - V := by linarith
  let m : ℕ := Nat.ceil (1 / (1 - V)) + 1
  have hm_ge_one : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := hm1_pos.ne'
  have h_ceil : 1 / (1 - V) ≤ (m : ℝ) + 1 := by
    calc 1 / (1 - V)
        ≤ (Nat.ceil (1 / (1 - V)) : ℝ) := Nat.le_ceil (1 / (1 - V))
      _ ≤ (Nat.ceil (1 / (1 - V)) : ℝ) + 1 + 1 := by linarith
      _ = (m : ℝ) + 1 := by simp only [m, Nat.cast_add, Nat.cast_one]
  let a : ℝ := 1 / ((m : ℝ) + 1)
  have ha_pos : 0 < a := div_pos one_pos hm1_pos
  have ha_le_one : a ≤ 1 := by
    dsimp only [a]
    rw [div_le_one hm1_pos]
    linarith
  have ha_le_1V : a ≤ 1 - V := (one_div_le hm1_pos h1V_pos).mpr h_ceil
  let S : ℝ → ℝ := fun t => t ^ 2 + (1 - t) ^ 2 / (m : ℝ)
  have hS_cont : Continuous S := by
    have h1 : Continuous (fun t : ℝ => t ^ 2 + (1 - t) ^ 2 * ((m : ℝ))⁻¹) :=
      (continuous_id.pow 2).add
        (((continuous_const.sub continuous_id).pow 2).mul continuous_const)
    simpa only [S, div_eq_mul_inv] using h1
  have hSa : S a = a := by
    have h1a : ((m : ℝ) + 1) * a = 1 := mul_one_div_cancel hm1_ne
    have h_sub : 1 - a = (m : ℝ) * a := by
      calc (1 : ℝ) - a = ((m : ℝ) + 1) * a - a := by rw [h1a]
        _ = (m : ℝ) * a := by ring
    have h_div : (1 - a) ^ 2 / (m : ℝ) = (m : ℝ) * a ^ 2 := by
      refine mul_right_cancel₀ hm_ne ?_
      rw [div_mul_cancel₀ _ hm_ne, h_sub]
      ring
    dsimp only [S]
    rw [h_div]
    calc a ^ 2 + (m : ℝ) * a ^ 2 = (((m : ℝ) + 1) * a) * a := by ring
      _ = 1 * a := by rw [h1a]
      _ = a := one_mul a
  have hS1 : S 1 = 1 := by
    dsimp only [S]
    ring
  have h_mem_Icc : 1 - V ∈ Set.Icc (S a) (S 1) := by
    rw [hSa, hS1]
    exact ⟨ha_le_1V, by linarith⟩
  obtain ⟨t, ht_Icc, hSt⟩ :=
    intermediate_value_Icc ha_le_one hS_cont.continuousOn h_mem_Icc
  have ht0 : 0 ≤ t := le_trans ha_pos.le ht_Icc.1
  have ht1 : t ≤ 1 := ht_Icc.2
  refine ⟨⟨witnessLam m t, witnessLam_mem_Icc hm_ge_one ht0 ht1,
    summable_witnessLam m t, ?_, ?_⟩⟩
  · rw [tsum_witnessLam hm_ge_one t, hX]
  · rw [tsum_witnessLam_var hm_ge_one t]
    change 1 - S t = V
    linarith

private lemma omega_d_pos {n : ℕ} (hn : 1 ≤ n) : 0 < omega_d n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let c : ℝ :=
    Real.sqrt Real.pi ^ Fintype.card (Fin n) /
      Real.Gamma ((Fintype.card (Fin n) : ℝ) / 2 + 1)
  have hc_pos : 0 < c := by
    refine div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _) ?_
    refine Real.Gamma_pos_of_pos ?_
    positivity
  have hvol : volume (Metric.ball (0 : Rd n) 1) = ENNReal.ofReal c := by
    rw [EuclideanSpace.volume_ball (Fin n) (0 : Rd n) 1, ENNReal.ofReal_one, one_pow,
      one_mul]
  have homega : omega_d n = c := by
    rw [omega_d, measureReal_def, hvol, ENNReal.toReal_ofReal hc_pos.le]
  rw [homega]
  exact hc_pos

private lemma volume_real_closedBall_zero {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : Rd n) r) = r ^ n * omega_d n := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let c : ℝ :=
    Real.sqrt Real.pi ^ Fintype.card (Fin n) /
      Real.Gamma ((Fintype.card (Fin n) : ℝ) / 2 + 1)
  have hball : volume (Metric.ball (0 : Rd n) 1) = ENNReal.ofReal c := by
    rw [EuclideanSpace.volume_ball (Fin n) (0 : Rd n) 1, ENNReal.ofReal_one, one_pow,
      one_mul]
  have homega : omega_d n = (ENNReal.ofReal c).toReal := by
    rw [omega_d, measureReal_def, hball]
  rw [measureReal_def, EuclideanSpace.volume_closedBall (Fin n) (0 : Rd n) r]
  change ((ENNReal.ofReal r) ^ Fintype.card (Fin n) * ENNReal.ofReal c).toReal =
    r ^ n * omega_d n
  rw [Fintype.card_fin n, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, homega]

private lemma supportFun_unitClosedBall {d : ℕ} (u : Metric.sphere (0 : Rd d) 1) :
    supportFun (Metric.closedBall (0 : Rd d) 1) u.1 = 1 := by
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  unfold supportFun
  have h_ub : ∀ y ∈ (fun x : Rd d => inner ℝ x u.1) '' Metric.closedBall (0 : Rd d) 1,
      y ≤ (1 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    calc inner ℝ x u.1
        ≤ ‖x‖ * ‖u.1‖ := real_inner_le_norm x u.1
      _ = ‖x‖ * 1 := by rw [hu_norm]
      _ ≤ 1 * 1 := mul_le_mul_of_nonneg_right hx_norm zero_le_one
      _ = 1 := one_mul 1
  have h_mem :
      (1 : ℝ) ∈ (fun x : Rd d => inner ℝ x u.1) '' Metric.closedBall (0 : Rd d) 1 := by
    refine ⟨u.1, mem_closedBall_zero_iff.mpr hu_norm.le, ?_⟩
    change inner ℝ u.1 u.1 = 1
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  refine le_antisymm ?_ ?_
  · exact csSup_le ⟨1, h_mem⟩ h_ub
  · exact le_csSup ⟨1, fun _ hy => h_ub _ hy⟩ h_mem

private lemma projSupportFun_eq_omega {d : ℕ}
    (σ : Measure (Metric.sphere (0 : Rd d) 1))
    (hσ_proj : ∀ u : Metric.sphere (0 : Rd d) 1,
      ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ (u : Rd d) (v : Rd d)| ∂σ =
        2 * omega_d (d - 1))
    (u : Metric.sphere (0 : Rd d) 1) :
    projSupportFun σ u.1 = omega_d (d - 1) := by
  have h_int : ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ u.1 (v : Rd d)| ∂σ =
      2 * omega_d (d - 1) := hσ_proj u
  rw [projSupportFun, h_int]
  ring

private lemma projBody_eq_closedBall {d : ℕ} (hd : 2 ≤ d)
    (σ : Measure (Metric.sphere (0 : Rd d) 1))
    (hσ_proj : ∀ u : Metric.sphere (0 : Rd d) 1,
      ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ (u : Rd d) (v : Rd d)| ∂σ =
        2 * omega_d (d - 1)) :
    projBody σ = Metric.closedBall (0 : Rd d) (omega_d (d - 1)) := by
  have hr_pos : 0 < omega_d (d - 1) := omega_d_pos (by omega)
  ext x
  simp only [projBody, Set.mem_setOf_eq, mem_closedBall_zero_iff]
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]
      exact hr_pos.le
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxn_ne : ‖x‖ ≠ 0 := hxn_pos.ne'
      let v : Rd d := ‖x‖⁻¹ • x
      have hv_mem : v ∈ Metric.sphere (0 : Rd d) 1 := by
        rw [mem_sphere_zero_iff_norm]
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn_pos.le),
          inv_mul_cancel₀ hxn_ne]
      let u : Metric.sphere (0 : Rd d) 1 := ⟨v, hv_mem⟩
      have h_le : inner ℝ x u.1 ≤ projSupportFun σ u.1 := hx u
      have h_inner : inner ℝ x u.1 = ‖x‖ := by
        dsimp only [u, v]
        rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, ← mul_assoc,
          inv_mul_cancel₀ hxn_ne, one_mul]
      rw [projSupportFun_eq_omega σ hσ_proj u, h_inner] at h_le
      exact h_le
  · intro hx u
    have hu_norm : ‖(u : Rd d)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [projSupportFun_eq_omega σ hσ_proj u]
    calc inner ℝ x (u : Rd d)
        ≤ ‖x‖ * ‖(u : Rd d)‖ := real_inner_le_norm x (u : Rd d)
      _ = ‖x‖ * 1 := by rw [hu_norm]
      _ ≤ omega_d (d - 1) * 1 := mul_le_mul_of_nonneg_right hx zero_le_one
      _ = omega_d (d - 1) := mul_one _

/-- Witness that for any `d ≥ 2`, the unit ball `B(0, 1)` together with the standard
unit-sphere surface measure `σ` (with `σ(S^{d-1}) = d ω_d` and
`∫ |⟨u, v⟩| dσ(v) = 2 ω_{d-1}` for every `u ∈ S^{d-1}`) simultaneously satisfies
`SharpDomainData`, `MinkowskiMixedVolumeBound`, and `PettyProjectionBound` with equality. -/
theorem sharpDomainData_unitBall_witness (d : ℕ) (hd : 2 ≤ d)
    (σ : Measure (Metric.sphere (0 : Rd d) 1)) [IsFiniteMeasure σ]
    (hσ_mass : σ.real Set.univ = (d : ℝ) * omega_d d)
    (hσ_proj : ∀ u : Metric.sphere (0 : Rd d) 1,
      ∫ v : Metric.sphere (0 : Rd d) 1, |inner ℝ (u : Rd d) (v : Rd d)| ∂σ =
        2 * omega_d (d - 1)) :
    ∃ (dom : SharpDomainData d (Metric.ball (0 : Rd d) 1)),
      dom.μ = σ ∧ dom.K = Metric.closedBall (0 : Rd d) 1 ∧
      MinkowskiMixedVolumeBound dom dom ∧ PettyProjectionBound dom := by
  have hd1 : 1 ≤ d := by omega
  have hd1_sub : 1 ≤ d - 1 := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  have hw_pos : 0 < omega_d d := omega_d_pos hd1
  have hw1_pos : 0 < omega_d (d - 1) := omega_d_pos hd1_sub
  let K : Set (Rd d) := Metric.closedBall (0 : Rd d) 1
  have hvolK : volume.real K = omega_d d := by
    dsimp only [K]
    rw [volume_real_closedBall_zero hd1 zero_le_one, one_pow, one_mul]
  have hvolK_pos : 0 < volume.real K := by
    rw [hvolK]
    exact hw_pos
  have h_supp_fun :
      (fun u : Metric.sphere (0 : Rd d) 1 => supportFun K u.1) = fun _ => (1 : ℝ) := by
    ext u
    exact supportFun_unitClosedBall u
  have h_int_supp :
      ∫ u : Metric.sphere (0 : Rd d) 1, supportFun K u.1 ∂σ = (d : ℝ) * omega_d d := by
    rw [h_supp_fun, integral_const, smul_eq_mul, mul_one, hσ_mass]
  have h_vol_formula :
      (d : ℝ) * volume.real K = ∫ u : Metric.sphere (0 : Rd d) 1, supportFun K u.1 ∂σ := by
    rw [hvolK, h_int_supp]
  have h_wulff :
      (d : ℝ) * (volume.real K) ^ ((1 : ℝ) / (d : ℝ)) *
        (volume.real (Metric.ball (0 : Rd d) 1)) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
      ∫ u : Metric.sphere (0 : Rd d) 1, supportFun K u.1 ∂σ := by
    have hvolA : volume.real (Metric.ball (0 : Rd d) 1) = omega_d d := rfl
    rw [hvolK, hvolA, h_int_supp]
    refine le_of_eq ?_
    calc (d : ℝ) * (omega_d d) ^ ((1 : ℝ) / (d : ℝ)) *
          (omega_d d) ^ (1 - (1 : ℝ) / (d : ℝ))
        = (d : ℝ) * ((omega_d d) ^ ((1 : ℝ) / (d : ℝ)) *
            (omega_d d) ^ (1 - (1 : ℝ) / (d : ℝ))) := by ring
      _ = (d : ℝ) * (omega_d d) ^ (((1 : ℝ) / (d : ℝ)) + (1 - (1 : ℝ) / (d : ℝ))) := by
            rw [Real.rpow_add hw_pos]
      _ = (d : ℝ) * (omega_d d) ^ (1 : ℝ) := by
            have hexp : ((1 : ℝ) / (d : ℝ)) + (1 - (1 : ℝ) / (d : ℝ)) = 1 := by ring
            rw [hexp]
      _ = (d : ℝ) * omega_d d := by rw [Real.rpow_one]
  let dom : SharpDomainData d (Metric.ball (0 : Rd d) 1) :=
    { μ := σ
      finite_μ := inferInstance
      K := K
      compact_K := isCompact_closedBall (0 : Rd d) 1
      convex_K := convex_closedBall (0 : Rd d) 1
      vol_K_pos := hvolK_pos
      vol_formula := h_vol_formula
      wulff_ineq := h_wulff }
  have h_proj_eq : projBody dom.μ = Metric.closedBall (0 : Rd d) (omega_d (d - 1)) :=
    projBody_eq_closedBall hd σ hσ_proj
  have h_vol_proj : volume.real (projBody dom.μ) = (omega_d (d - 1)) ^ d * omega_d d := by
    rw [h_proj_eq, volume_real_closedBall_zero hd1 hw1_pos.le]
  refine ⟨dom, rfl, rfl, ?_, ?_⟩
  · unfold MinkowskiMixedVolumeBound
    have hdomK : volume.real dom.K = omega_d d := hvolK
    have h_proj_fun :
        (fun u : Metric.sphere (0 : Rd d) 1 => projSupportFun dom.μ u.1) =
          fun _ => omega_d (d - 1) := by
      ext u
      exact projSupportFun_eq_omega σ hσ_proj u
    have h_int_proj :
        ∫ u : Metric.sphere (0 : Rd d) 1, projSupportFun dom.μ u.1 ∂dom.μ =
          (d : ℝ) * omega_d d * omega_d (d - 1) := by
      change ∫ u : Metric.sphere (0 : Rd d) 1, projSupportFun dom.μ u.1 ∂σ =
        (d : ℝ) * omega_d d * omega_d (d - 1)
      rw [h_proj_fun, integral_const, smul_eq_mul, hσ_mass]
    rw [hdomK, h_vol_proj, h_int_proj]
    refine le_of_eq ?_
    have h_pow_rpow :
        ((omega_d (d - 1)) ^ d * omega_d d) ^ ((1 : ℝ) / (d : ℝ)) =
          omega_d (d - 1) * (omega_d d) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [Real.mul_rpow (pow_nonneg hw1_pos.le d) hw_pos.le]
      rw [← Real.rpow_natCast (omega_d (d - 1)) d]
      rw [← Real.rpow_mul hw1_pos.le (d : ℝ) ((1 : ℝ) / (d : ℝ))]
      rw [mul_one_div_cancel hd_ne, Real.rpow_one]
    rw [h_pow_rpow]
    calc (d : ℝ) * (omega_d d) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          (omega_d (d - 1) * (omega_d d) ^ ((1 : ℝ) / (d : ℝ)))
        = (d : ℝ) * ((omega_d d) ^ (1 - (1 : ℝ) / (d : ℝ)) *
            (omega_d d) ^ ((1 : ℝ) / (d : ℝ))) * omega_d (d - 1) := by ring
      _ = (d : ℝ) * (omega_d d) ^ ((1 - (1 : ℝ) / (d : ℝ)) + (1 : ℝ) / (d : ℝ)) *
            omega_d (d - 1) := by rw [Real.rpow_add hw_pos]
      _ = (d : ℝ) * (omega_d d) ^ (1 : ℝ) * omega_d (d - 1) := by
            have hexp : (1 - (1 : ℝ) / (d : ℝ)) + (1 : ℝ) / (d : ℝ) = 1 := by ring
            rw [hexp]
      _ = (d : ℝ) * omega_d d * omega_d (d - 1) := by rw [Real.rpow_one]
  · unfold PettyProjectionBound
    have hdomK : volume.real dom.K = omega_d d := hvolK
    rw [hdomK, h_vol_proj]
    refine le_of_eq ?_
    calc (omega_d (d - 1)) ^ d * (omega_d d) ^ ((2 : ℝ) - (d : ℝ)) * (omega_d d) ^ (d - 1)
        = (omega_d (d - 1)) ^ d *
            ((omega_d d) ^ ((2 : ℝ) - (d : ℝ)) * (omega_d d) ^ (d - 1)) := by ring
      _ = (omega_d (d - 1)) ^ d *
            ((omega_d d) ^ ((2 : ℝ) - (d : ℝ)) *
              (omega_d d) ^ (((d - 1 : ℕ) : ℝ))) := by
            rw [Real.rpow_natCast (omega_d d) (d - 1)]
      _ = (omega_d (d - 1)) ^ d *
            (omega_d d) ^ (((2 : ℝ) - (d : ℝ)) + ((d - 1 : ℕ) : ℝ)) := by
            rw [Real.rpow_add hw_pos]
      _ = (omega_d (d - 1)) ^ d * (omega_d d) ^ (1 : ℝ) := by
            have hexp : ((2 : ℝ) - (d : ℝ)) + ((d - 1 : ℕ) : ℝ) = 1 := by
              rw [Nat.cast_sub hd1, Nat.cast_one]
              ring
            rw [hexp]
      _ = (omega_d (d - 1)) ^ d * omega_d d := by rw [Real.rpow_one]

end FreeFermionEntanglement
