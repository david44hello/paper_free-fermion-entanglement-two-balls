/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
public import FreeFermionEntanglement.Proofs.ContinuumFourier
public import FreeFermionEntanglement.Proofs.LogScale
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proof of Theorem 1.1 (`ad:thm:main`) — Section 4 Multiscale Logarithm on `ℝ^d`
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.Theorem11

open MeasureTheory Set Finset
open FreeFermionEntanglement.Proofs.ContinuumFourier
open FreeFermionEntanglement.Proofs.LogScale
open scoped RealInnerProductSpace ENNReal Pointwise

/-- Explicit constant `c_d = 2^{-3(d+1)} (512 d · 48^{1/d})^{-1}` for Theorem 1.1. -/
noncomputable def c_main (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) *
    (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹

private lemma c_main_pos {d : ℕ} (hd : 1 ≤ d) : 0 < c_main d := by
  unfold c_main
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

private lemma norm_hatInd_cont_le {d : ℕ} (B : Set (Rd d)) (h : Rd d) :
    ‖hatInd_cont B h‖ ≤ volume.real B := by
  unfold hatInd_cont
  have hnorm : ∀ p : Rd d, ‖Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))‖ = 1 := by
    intro p
    rw [show -(Complex.I * (inner ℝ p h : ℂ)) = ((-inner ℝ p h : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  calc ‖∫ p in B, Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))‖
      ≤ ∫ p in B, ‖Complex.exp (-(Complex.I * (inner ℝ p h : ℂ)))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ _p in B, (1 : ℝ) := by simp_rw [hnorm]
    _ = volume.real B := by simp [Measure.real]

private lemma X_cont_pos {d : ℕ} {A B : Set (Rd d)}
    (hA0 : 0 < volume A) (hAtop : volume A ≠ ⊤)
    (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤) :
    0 < X_cont A B := by
  unfold X_cont
  have hAr : 0 < volume.real A := ENNReal.toReal_pos (ne_of_gt hA0) hAtop
  have hBr : 0 < volume.real B := ENNReal.toReal_pos (ne_of_gt hB0) hBtop
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  positivity

private lemma theorem_1_1_small {d : ℕ} (hd : 1 ≤ d) {A B : Set (Rd d)}
    (hAm : MeasurableSet A) (hA0 : 0 < volume A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤)
    (hX : X_cont A B ≤ 1) :
    (1 / 32 : ℝ) * X_cont A B ≤ V_cont A B := by
  have hXpos : 0 < X_cont A B := X_cont_pos hA0 hAtop hB0 hBtop
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have h1d_le : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge (by positivity)
  have h4pow : (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 4 := by
    calc (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d_le
      _ = 4 := Real.rpow_one 4
  have hXpow : X_cont A B ≤ (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    calc X_cont A B = (X_cont A B) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge hXpos hX (by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity])
  have hbound := eq_3_3_cont hd hAm hA0 hAtop hBm hB0 hBtop
  refine le_trans ?_ hbound
  refine le_min (by linarith) ?_
  have hden_pos : 0 < 8 * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
  calc (1 / 32 : ℝ) * X_cont A B
      = X_cont A B / 32 := by ring
    _ ≤ (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / 32 := by gcongr
    _ ≤ (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / (8 * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)

/-- Tent function `s(x) = max 0 (1 - φ_A(x) / ε)` properties (eqs. (4.1)–(4.2)). -/
private lemma tent_props {d : ℕ} {A : Set (Rd d)}
    (hAm : MeasurableSet A) (hAtop : volume A ≠ ⊤)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < volume.real A) :
    let s : Rd d → ℝ := fun x => max 0 (1 - phi_cont A x / ε)
    let σ := volume.real (S_cont A ε)
    let σ' := volume.real (S_cont A (ε / 2))
    Integrable s ∧ MemLp s 2 volume ∧
    ∫ x : Rd d, |s x| ≤ σ ∧
    σ' / 4 ≤ ∫ x : Rd d, (s x) ^ 2 ∧
    ∀ h : Rd d, ∫ x : Rd d, (s x - s (x - h)) ^ 2 ≤
      2 * σ * min 1 (phi_cont A h ^ 2 / ε ^ 2) := by
  intro s σ σ'
  have hS_comp : IsCompact (S_cont A ε) := isCompact_S_cont hAm hAtop hε_lt
  have hS'_comp : IsCompact (S_cont A (ε / 2)) := isCompact_S_cont hAm hAtop (by linarith)
  have hS_meas : MeasurableSet (S_cont A ε) := hS_comp.measurableSet
  have hS'_meas : MeasurableSet (S_cont A (ε / 2)) := hS'_comp.measurableSet
  have hS_fin : volume (S_cont A ε) ≠ ⊤ := hS_comp.measure_lt_top.ne
  have hS'_fin : volume (S_cont A (ε / 2)) ≠ ⊤ := hS'_comp.measure_lt_top.ne
  have hs_cont : Continuous s :=
    continuous_const.max (continuous_const.sub ((phi_cont_continuous hAm hAtop).div_const _))
  have hs_nn : ∀ x, 0 ≤ s x := fun x => le_max_left _ _
  have hs_le1 : ∀ x, s x ≤ 1 := fun x => by
    dsimp [s]
    refine max_le (by norm_num) ?_
    have : 0 ≤ phi_cont A x / ε := div_nonneg (phi_cont_nonneg A x) (le_of_lt hε_pos)
    linarith
  have hs_zero : ∀ x, x ∉ S_cont A ε → s x = 0 := fun x hx => by
    have hgt : ε < phi_cont A x := lt_of_not_ge hx
    have h1 : 1 - phi_cont A x / ε ≤ 0 := by
      rw [sub_nonpos, one_le_div hε_pos]; exact le_of_lt hgt
    exact max_eq_left h1
  have hs_half : ∀ x ∈ S_cont A (ε / 2), (1 / 2 : ℝ) ≤ s x := fun x hx => by
    have hle : phi_cont A x ≤ ε / 2 := hx
    have hdiv : phi_cont A x / ε ≤ 1 / 2 := by rw [div_le_iff₀ hε_pos]; linarith
    exact le_trans (by linarith) (le_max_right 0 (1 - phi_cont A x / ε))
  have hs_dom : ∀ x : Rd d, ‖s x‖ ≤ Set.indicator (S_cont A ε) (fun _ => (1 : ℝ)) x := fun x => by
    by_cases hx : x ∈ S_cont A ε
    · simp [hx, Real.norm_of_nonneg (hs_nn x), hs_le1 x]
    · simp [hx, hs_zero x hx]
  have hs_int : Integrable s := by
    have hind : Integrable (Set.indicator (S_cont A ε) (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const (hs := hS_fin))
    exact hind.mono' hs_cont.aestronglyMeasurable (Filter.Eventually.of_forall hs_dom)
  have hs_memLp2 : MemLp s 2 volume := by
    have hind : MemLp (Set.indicator (S_cont A ε) (fun _ => (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin)
    exact hind.mono' hs_cont.aestronglyMeasurable (Filter.Eventually.of_forall hs_dom)
  have hnorm1_le : ∫ x : Rd d, |s x| ≤ σ := by
    have hind : Integrable (Set.indicator (S_cont A ε) (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff hS_meas).mpr (integrableOn_const (hs := hS_fin))
    calc ∫ x : Rd d, |s x|
        ≤ ∫ x : Rd d, Set.indicator (S_cont A ε) (fun _ => (1 : ℝ)) x :=
          integral_mono hs_int.abs hind (fun x => by simpa [Real.norm_eq_abs] using hs_dom x)
      _ = σ := by rw [integral_indicator_const (1 : ℝ) hS_meas, smul_eq_mul, mul_one]
  have hs_sq_int : Integrable (fun x : Rd d => (s x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hs_memLp2.integrable_sq
  have hnorm2_ge : σ' / 4 ≤ ∫ x : Rd d, (s x) ^ 2 := by
    have hind : Integrable (Set.indicator (S_cont A (ε / 2)) (fun _ => (1 / 4 : ℝ))) :=
      (integrable_indicator_iff hS'_meas).mpr (integrableOn_const (hs := hS'_fin))
    calc σ' / 4
        = ∫ x : Rd d, Set.indicator (S_cont A (ε / 2)) (fun _ => (1 / 4 : ℝ)) x := by
          rw [integral_indicator_const (1 / 4 : ℝ) hS'_meas, smul_eq_mul]; dsimp [σ']; ring
      _ ≤ ∫ x : Rd d, (s x) ^ 2 := by
          refine integral_mono hind hs_sq_int fun x => ?_
          by_cases hx : x ∈ S_cont A (ε / 2)
          · simp only [Set.indicator_of_mem hx]; have := hs_half x hx; nlinarith
          · simp only [Set.indicator_of_notMem hx]; exact sq_nonneg _
  refine ⟨hs_int, hs_memLp2, hnorm1_le, hnorm2_ge, fun h => ?_⟩
  let U : Set (Rd d) := S_cont A ε ∪ (h +ᵥ S_cont A ε)
  have hU_meas : MeasurableSet U := hS_meas.union (hS_meas.const_vadd h)
  have hU_fin : volume U ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (measure_union_le _ _) ?_)
    rw [measure_vadd]
    exact ENNReal.add_lt_top.mpr ⟨hS_fin.lt_top, hS_fin.lt_top⟩
  have hU_vol : volume.real U ≤ 2 * σ := by
    have h1 : volume U ≤ volume (S_cont A ε) + volume (S_cont A ε) := by
      calc volume U ≤ volume (S_cont A ε) + volume (h +ᵥ S_cont A ε) := measure_union_le _ _
        _ = volume (S_cont A ε) + volume (S_cont A ε) := by rw [measure_vadd]
    calc volume.real U
        ≤ (volume (S_cont A ε) + volume (S_cont A ε)).toReal :=
          ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hS_fin, hS_fin⟩) h1
      _ = 2 * σ := by
          rw [ENNReal.toReal_add hS_fin hS_fin]; dsimp [σ, Measure.real]; ring
  have hdiff_int : Integrable (fun x : Rd d => (s x - s (x - h)) ^ 2) := by
    have hshift : MemLp (fun x : Rd d => s (x - h)) 2 volume :=
      hs_memLp2.comp_measurePreserving (measurePreserving_sub_right volume h)
    simpa [Real.norm_eq_abs, sq_abs] using (hs_memLp2.sub hshift).integrable_sq
  have hc_nn : 0 ≤ min 1 (phi_cont A h ^ 2 / ε ^ 2) := le_min (by norm_num) (by positivity)
  have hind : Integrable (Set.indicator U (fun _ => min 1 (phi_cont A h ^ 2 / ε ^ 2))) :=
    (integrable_indicator_iff hU_meas).mpr (integrableOn_const (hs := hU_fin))
  have hpt : ∀ x : Rd d,
      (s x - s (x - h)) ^ 2 ≤ Set.indicator U (fun _ => min 1 (phi_cont A h ^ 2 / ε ^ 2)) x := by
    intro x
    by_cases hx : x ∈ U
    · simp only [Set.indicator_of_mem hx]
      have habs1 : |s x - s (x - h)| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hs_nn x, hs_le1 x, hs_nn (x - h), hs_le1 (x - h)]
      have hphi_diff : |phi_cont A x - phi_cont A (x - h)| ≤ phi_cont A h := by
        rw [abs_le]
        have h1 : phi_cont A x ≤ phi_cont A (x - h) + phi_cont A h := by
          have := phi_cont_subadd hAm hAtop (x - h) h
          rwa [sub_add_cancel] at this
        have h2 : phi_cont A (x - h) ≤ phi_cont A x + phi_cont A h := by
          have := phi_cont_subadd hAm hAtop x (-h)
          rw [← sub_eq_add_neg, phi_cont_neg hAm hAtop h] at this
          exact this
        constructor <;> linarith
      have habs2 : |s x - s (x - h)| ≤ phi_cont A h / ε := by
        have hmax_lip : ∀ u v : ℝ, |max (0 : ℝ) u - max (0 : ℝ) v| ≤ |u - v| := by
          intro u v; rw [abs_le]
          constructor <;> cases le_total 0 u <;> cases le_total 0 v <;>
            simp [*] <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
        calc |s x - s (x - h)|
            ≤ |(1 - phi_cont A x / ε) - (1 - phi_cont A (x - h) / ε)| := hmax_lip _ _
          _ = |phi_cont A (x - h) - phi_cont A x| / ε := by
              rw [show (1 - phi_cont A x / ε) - (1 - phi_cont A (x - h) / ε) =
                (phi_cont A (x - h) - phi_cont A x) / ε by ring, abs_div, abs_of_pos hε_pos]
          _ = |phi_cont A x - phi_cont A (x - h)| / ε := by rw [abs_sub_comm]
          _ ≤ phi_cont A h / ε := div_le_div_of_nonneg_right hphi_diff (le_of_lt hε_pos)
      rw [← sq_abs]
      refine le_min (by nlinarith [abs_nonneg (s x - s (x - h))]) ?_
      rw [← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs2 2
    · simp only [Set.indicator_of_notMem hx]
      have hx1 : x ∉ S_cont A ε := fun hmem => hx (Or.inl hmem)
      have hx2 : x - h ∉ S_cont A ε := fun hmem =>
        hx (Or.inr ⟨x - h, hmem, by simp [vadd_eq_add, add_sub_cancel]⟩)
      rw [hs_zero x hx1, hs_zero (x - h) hx2, sub_self, zero_pow (by norm_num)]
  calc ∫ x : Rd d, (s x - s (x - h)) ^ 2
      ≤ ∫ x : Rd d, Set.indicator U (fun _ => min 1 (phi_cont A h ^ 2 / ε ^ 2)) x :=
        integral_mono hdiff_int hind hpt
    _ = volume.real U * min 1 (phi_cont A h ^ 2 / ε ^ 2) := by
        rw [integral_indicator_const _ hU_meas, smul_eq_mul]
    _ ≤ 2 * σ * min 1 (phi_cont A h ^ 2 / ε ^ 2) := mul_le_mul_of_nonneg_right hU_vol hc_nn

/-- Per-scale lower bound (eq. (4.3)) for a single dyadic scale `j` with `2^{d j} < X^{1/2}`. -/
private lemma scale_lower_bound {d : ℕ} (hd : 1 ≤ d) {A B : Set (Rd d)}
    (hAm : MeasurableSet A) (hA0 : 0 < volume A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤)
    (hX : 16 ≤ X_cont A B) (j : ℕ)
    (h2dj_lt : (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) < (X_cont A B) ^ ((1 : ℝ) / 2)) :
    let ε := (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real A
    let ε' := (2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ)) * volume.real A
    let σ := volume.real (S_cont A ε)
    let σ' := volume.real (S_cont A ε')
    let a := σ / σ'
    Integrable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2 * min ε (phi_cont A h ^ 2 / ε)) ∧
    ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
      (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * a ^ (-(1 + (1 : ℝ) / (d : ℝ))) ≤
      ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * min ε (phi_cont A h ^ 2 / ε) := by
  intro ε ε' σ σ' a
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAr : 0 < volume.real A := ENNReal.toReal_pos (ne_of_gt hA0) hAtop
  have hBr : 0 < volume.real B := ENNReal.toReal_pos (ne_of_gt hB0) hBtop
  have hXpos : 0 < X_cont A B := by linarith
  have h2pi_d : 0 < (2 * Real.pi) ^ d := by positivity
  have hX_def : (2 * Real.pi) ^ d * X_cont A B = volume.real A * volume.real B := by
    unfold X_cont; field_simp
  have hX_def2 : (2 * Real.pi) ^ (2 * d) * X_cont A B =
      (2 * Real.pi) ^ d * volume.real A * volume.real B := by
    rw [mul_comm 2 d, pow_mul, sq, mul_assoc, hX_def]; ring
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  have hε_step : ε' = ε / 2 := by
    dsimp [ε, ε']
    have h1 : (-(↑j + 1 + 1 : ℤ)) = (-(↑j + 1 : ℤ)) - 1 := by omega
    rw [h1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring
  have hε_lt : ε < volume.real A := by
    dsimp [ε]
    have hpow : (2 : ℝ) ^ (-(↑j + 1 : ℤ)) ≤ 1 / 2 := by
      have : (-(↑j + 1 : ℤ)) ≤ (-1 : ℤ) := by omega
      calc (2 : ℝ) ^ (-(↑j + 1 : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) this
        _ = 1 / 2 := by norm_num
    nlinarith
  have hS_comp : IsCompact (S_cont A ε) := isCompact_S_cont hAm hAtop hε_lt
  have hS_fin : volume (S_cont A ε) ≠ ⊤ := hS_comp.measure_lt_top.ne
  have hσ_pos : 0 < σ := volume_S_cont_pos hAm hAtop hε_pos hε_lt
  have hσ'_pos : 0 < σ' := volume_S_cont_pos hAm hAtop hε'_pos (by linarith)
  have hS_sub : S_cont A ε' ⊆ S_cont A ε := fun x hx => by
    change phi_cont A x ≤ ε
    have : phi_cont A x ≤ ε' := hx
    linarith
  have hσ'_le : σ' ≤ σ := ENNReal.toReal_mono hS_fin (measure_mono hS_sub)
  have ha_ge1 : 1 ≤ a := (one_le_div hσ'_pos).mpr hσ'_le
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha_ge1
  have hV_int := (lemma_3_1_V_cont hAm hAtop hBm hBtop).1
  have hI_int : Integrable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2 * min ε (phi_cont A h ^ 2 / ε)) := by
    refine hV_int.mono' ?_ ?_
    · have hcont : Continuous (fun h : Rd d => min ε (phi_cont A h ^ 2 / ε)) :=
        continuous_const.min (((phi_cont_continuous hAm hAtop).pow 2).div_const _)
      exact (plancherel_ind_cont hBm hBtop).1.aestronglyMeasurable.mul hcont.aestronglyMeasurable
    · filter_upwards with h
      have hmin_le : min ε (phi_cont A h ^ 2 / ε) ≤ phi_cont A h := by
        by_cases hle : ε ≤ phi_cont A h
        · exact le_trans (min_le_left _ _) hle
        · push Not at hle
          have hnn := phi_cont_nonneg A h
          calc min ε (phi_cont A h ^ 2 / ε) ≤ phi_cont A h ^ 2 / ε := min_le_right _ _
            _ ≤ phi_cont A h := by rw [div_le_iff₀ hε_pos]; nlinarith
      have hmin_nn : 0 ≤ min ε (phi_cont A h ^ 2 / ε) := le_min (le_of_lt hε_pos) (by positivity)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hmin_nn)]
      exact mul_le_mul_of_nonneg_left hmin_le (sq_nonneg _)
  refine ⟨hI_int, ?_⟩
  let s : Rd d → ℝ := fun x => max 0 (1 - phi_cont A x / ε)
  obtain ⟨hs_int, hs_memLp2, hnorm1_le, hnorm2_ge', hlip⟩ := tent_props hAm hAtop hε_pos hε_lt
  have hnorm2_ge : σ' / 4 ≤ ∫ x : Rd d, (s x) ^ 2 := by
    have hσ'_eq : volume.real (S_cont A (ε / 2)) = σ' := by rw [← hε_step]
    simpa [hσ'_eq] using hnorm2_ge'
  have hnorm2_pos : 0 < ∫ x : Rd d, (s x) ^ 2 := lt_of_lt_of_le (by linarith) hnorm2_ge
  -- Apply Lemma 3.1 (eq. 3.2) and Prop 3.2
  have hlem31 := lemma_3_1_s_cont hBm hBtop hs_int hs_memLp2
  have hprop32 := prop_3_2_cont hd hBm hB0 hBtop hs_int hs_memLp2 hnorm2_pos
  set I_val := ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * min ε (phi_cont A h ^ 2 / ε)
  have hI_ge_s : (ε / σ) * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p ≤ I_val := by
    have hstep1 : ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * (∫ x : Rd d, (s x - s (x - h)) ^ 2) ≤
        (2 * σ / ε) * I_val := by
      rw [← integral_const_mul]
      refine integral_mono hlem31.1 (hI_int.const_mul (2 * σ / ε)) fun h => ?_
      have hmin_eq : min ε (phi_cont A h ^ 2 / ε) = ε * min 1 (phi_cont A h ^ 2 / ε ^ 2) := by
        rw [mul_min_of_nonneg _ _ (le_of_lt hε_pos), mul_one]
        congr 1; field_simp [ne_of_gt hε_pos]
      have hmin_scale :
          (2 * σ / ε) * (‖hatInd_cont B h‖ ^ 2 * min ε (phi_cont A h ^ 2 / ε)) =
            ‖hatInd_cont B h‖ ^ 2 * (2 * σ * min 1 (phi_cont A h ^ 2 / ε ^ 2)) := by
        rw [hmin_eq]; field_simp [ne_of_gt hε_pos]
      rw [hmin_scale]
      exact mul_le_mul_of_nonneg_left (hlip h) (sq_nonneg _)
    rw [hlem31.2.2] at hstep1
    have hpos_f : 0 < ε / (2 * σ) := div_pos hε_pos (by linarith)
    have := mul_le_mul_of_nonneg_left hstep1 (le_of_lt hpos_f)
    have hlhs : (ε / (2 * σ)) * (2 * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p) =
        (ε / σ) * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by
      field_simp [ne_of_gt hσ_pos]
    have hrhs : (ε / (2 * σ)) * ((2 * σ / ε) * I_val) = I_val := by
      field_simp [ne_of_gt hσ_pos, ne_of_gt hε_pos]
    linarith
  set norm1 := ∫ x : Rd d, |s x|
  set norm2sq := ∫ x : Rd d, (s x) ^ 2
  set m := norm1 ^ 2 / norm2sq
  set r := (2 * Real.pi) ^ d / (4 * m * volume.real B)
  have hnorm1_nn : 0 ≤ norm1 := integral_nonneg fun _ => abs_nonneg _
  have hm_le : m ≤ 4 * σ * a := by
    have h1 : norm1 ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hnorm1_nn hnorm1_le 2
    calc norm1 ^ 2 / norm2sq
        ≤ σ ^ 2 / (σ' / 4) := div_le_div₀ (sq_nonneg _) h1 (by linarith) hnorm2_ge
      _ = 4 * σ * a := by dsimp [a]; field_simp [ne_of_gt hσ'_pos]
  have hσ_le3 : σ ≤ 3 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A := by
    have h1 := lemma_2_1_cont hd hAm hA0 hAtop j
    have h2 : (2 : ℝ) ^ (1 - (d : ℤ) * (j : ℤ)) = 2 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    rw [h2] at h1
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) := by positivity
    nlinarith
  have hm_le2 : m ≤ 12 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A * a := by
    calc m ≤ 4 * σ * a := hm_le
      _ ≤ 4 * (3 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A) * a := by gcongr
      _ = 12 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A * a := by ring
  let r_tgt : ℝ := (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) / (48 * a * X_cont A B)
  have hr_tgt_pos : 0 < r_tgt := by dsimp [r_tgt]; positivity
  have hr_tgt_le1 : r_tgt ≤ 1 := by
    dsimp [r_tgt]
    have hXhalf_le : (X_cont A B) ^ ((1 : ℝ) / 2) ≤ X_cont A B := by
      calc (X_cont A B) ^ ((1 : ℝ) / 2) ≤ (X_cont A B) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = X_cont A B := Real.rpow_one _
    rw [div_le_one (by positivity)]
    nlinarith
  have hm_pos : 0 < m := by
    by_contra hle
    push Not at hle
    have hm0 : m = 0 := le_antisymm hle (div_nonneg (sq_nonneg _) (le_of_lt hnorm2_pos))
    have h1 : norm1 = 0 :=
      sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hm0).resolve_right (ne_of_gt hnorm2_pos))
    have h_ae := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hs_int.abs).mp h1
    have hsq0 : norm2sq = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h_ae] with x hx
      have hsx : s x = 0 := abs_eq_zero.mp hx
      simp [hsx]
    linarith
  have hmin_ge : r_tgt ^ ((1 : ℝ) / (d : ℝ)) ≤ min 2 (r ^ ((1 : ℝ) / (d : ℝ))) := by
    have hpow_le1 : r_tgt ^ ((1 : ℝ) / (d : ℝ)) ≤ 1 :=
      Real.rpow_le_one (le_of_lt hr_tgt_pos) hr_tgt_le1 (by positivity)
    refine le_min (by linarith) ?_
    have hr_ge : r_tgt ≤ r := by
      dsimp [r_tgt, r]
      have hden_le : 4 * m * volume.real B ≤
          48 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A * a * volume.real B := by
        have h1 : 4 * m ≤ 48 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A * a := by
          linarith [hm_le2]
        exact mul_le_mul_of_nonneg_right h1 (le_of_lt hBr)
      calc (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) / (48 * a * X_cont A B)
          = (2 * Real.pi) ^ d /
              (48 * (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) * volume.real A * a * volume.real B) := by
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) := by positivity
            have h2neg : (2 : ℝ) ^ (-((d : ℤ) * (j : ℤ))) = ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)))⁻¹ :=
              zpow_neg 2 _
            rw [h2neg, div_eq_div_iff (by positivity) (by positivity)]
            have hcancel : (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) * ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)))⁻¹ = 1 :=
              mul_inv_cancel₀ (ne_of_gt h2pos)
            calc (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) *
                  (48 * ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)))⁻¹ * volume.real A * a * volume.real B)
                = 48 * ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) * ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ)))⁻¹) *
                    a * (volume.real A * volume.real B) := by ring
              _ = 48 * 1 * a * ((2 * Real.pi) ^ d * X_cont A B) := by rw [hcancel, ← hX_def]
              _ = (2 * Real.pi) ^ d * (48 * a * X_cont A B) := by ring
        _ ≤ (2 * Real.pi) ^ d / (4 * m * volume.real B) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    exact Real.rpow_le_rpow (le_of_lt hr_tgt_pos) hr_ge (by positivity)
  have hr_tgt_rpow :
      r_tgt ^ ((1 : ℝ) / (d : ℝ)) =
        (2 : ℝ) ^ (j : ℤ) * ((48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
          a ^ (-((1 : ℝ) / (d : ℝ))) * (X_cont A B) ^ (-((1 : ℝ) / (d : ℝ))) := by
    dsimp [r_tgt]
    have h2pow : ((2 : ℝ) ^ ((d : ℤ) * (j : ℤ))) ^ ((1 : ℝ) / (d : ℝ)) = (2 : ℝ) ^ (j : ℤ) := by
      rw [← Real.rpow_intCast 2 ((d : ℤ) * (j : ℤ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (((d : ℤ) * (j : ℤ) : ℤ) : ℝ) * ((1 : ℝ) / (d : ℝ)) = ((j : ℤ) : ℝ) by
          push_cast; field_simp [ne_of_gt hd_pos],
        Real.rpow_intCast]
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (le_of_lt hXpos),
      Real.mul_rpow (by positivity) (le_of_lt ha_pos),
      h2pow, Real.rpow_neg (le_of_lt ha_pos), Real.rpow_neg (le_of_lt hXpos)]
    ring
  have hnorm2_ge_a : σ / (4 * a) ≤ norm2sq := by
    have : σ / (4 * a) = σ' / 4 := by dsimp [a]; field_simp [ne_of_gt hσ_pos, ne_of_gt hσ'_pos]
    linarith
  have hstep2 :
      ((2 * Real.pi) ^ d * ε * volume.real B) / (32 * a) * r_tgt ^ ((1 : ℝ) / (d : ℝ)) ≤ I_val := by
    calc ((2 * Real.pi) ^ d * ε * volume.real B) / (32 * a) * r_tgt ^ ((1 : ℝ) / (d : ℝ))
        = (ε / σ) * (((2 * Real.pi) ^ d / 8) * volume.real B * (σ / (4 * a)) *
            r_tgt ^ ((1 : ℝ) / (d : ℝ))) := by
          field_simp [ne_of_gt hσ_pos, ne_of_gt ha_pos]; ring
      _ ≤ (ε / σ) * (((2 * Real.pi) ^ d / 8) * volume.real B * norm2sq *
            min 2 (r ^ ((1 : ℝ) / (d : ℝ)))) := by gcongr
      _ ≤ (ε / σ) * ∫ p : Rd d, ‖hatFn_cont s p‖ ^ 2 * phi_cont B p := by gcongr
      _ ≤ I_val := hI_ge_s
  refine le_trans ?_ hstep2
  have h2cancel : ε * (2 : ℝ) ^ (j : ℤ) = volume.real A / 2 := by
    dsimp [ε]
    rw [show (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real A * (2 : ℝ) ^ (j : ℤ) =
      ((2 : ℝ) ^ (-(↑j + 1 : ℤ)) * (2 : ℝ) ^ (j : ℤ)) * volume.real A by ring,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show (-(↑j + 1 : ℤ) + (j : ℤ)) = (-1 : ℤ) by omega]
    norm_num; ring
  have hX_rpow : X_cont A B * (X_cont A B) ^ (-((1 : ℝ) / (d : ℝ))) =
      (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]
  have ha_rpow : a⁻¹ * a ^ (-((1 : ℝ) / (d : ℝ))) = a ^ (-(1 + (1 : ℝ) / (d : ℝ))) := by
    rw [show -(1 + (1 : ℝ) / (d : ℝ)) = (-1 : ℝ) + (-((1 : ℝ) / (d : ℝ))) by ring,
      Real.rpow_add ha_pos, Real.rpow_neg_one]
  rw [hr_tgt_rpow]
  have h1 : (2 * Real.pi) ^ d * (ε * (2 : ℝ) ^ (j : ℤ)) * volume.real B =
      (2 * Real.pi) ^ (2 * d) * X_cont A B / 2 := by
    rw [h2cancel, hX_def2]; ring
  apply le_of_eq
  rw [← hX_rpow, ← ha_rpow]
  calc ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
        (X_cont A B * (X_cont A B) ^ (-((1 : ℝ) / (d : ℝ)))) *
        (a⁻¹ * a ^ (-((1 : ℝ) / (d : ℝ))))
      = ((2 * Real.pi) ^ (2 * d) * X_cont A B / 2) / 32 *
          ((48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
          (a⁻¹ * a ^ (-((1 : ℝ) / (d : ℝ)))) *
          (X_cont A B) ^ (-((1 : ℝ) / (d : ℝ))) := by ring
    _ = ((2 * Real.pi) ^ d * (ε * (2 : ℝ) ^ (j : ℤ)) * volume.real B) / 32 *
          ((48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
          (a⁻¹ * a ^ (-((1 : ℝ) / (d : ℝ)))) *
          (X_cont A B) ^ (-((1 : ℝ) / (d : ℝ))) := by rw [← h1]
    _ = ((2 * Real.pi) ^ d * ε * volume.real B) / (32 * a) *
          ((2 : ℝ) ^ (j : ℤ) * ((48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
            a ^ (-((1 : ℝ) / (d : ℝ))) * (X_cont A B) ^ (-((1 : ℝ) / (d : ℝ)))) := by ring

private lemma theorem_1_1_large {d : ℕ} (hd : 1 ≤ d) {A B : Set (Rd d)}
    (hAm : MeasurableSet A) (hA0 : 0 < volume A) (hAtop : volume A ≠ ⊤)
    (hBm : MeasurableSet B) (hB0 : 0 < volume B) (hBtop : volume B ≠ ⊤)
    (hX : 16 ≤ X_cont A B) :
    c_main d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B) ≤
      V_cont A B := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hAr : 0 < volume.real A := ENNReal.toReal_pos (ne_of_gt hA0) hAtop
  have hBr : 0 < volume.real B := ENNReal.toReal_pos (ne_of_gt hB0) hBtop
  have hXpos : 0 < X_cont A B := by linarith
  have h2pi_d : 0 < (2 * Real.pi) ^ d := by positivity
  have h2pi_2d : 0 < (2 * Real.pi) ^ (2 * d) := by positivity
  have hX_def : (2 * Real.pi) ^ d * X_cont A B = volume.real A * volume.real B := by
    unfold X_cont; field_simp
  have hX_def2 : (2 * Real.pi) ^ (2 * d) * X_cont A B =
      (2 * Real.pi) ^ d * volume.real A * volume.real B := by
    rw [mul_comm 2 d, pow_mul, sq, mul_assoc, hX_def]; ring
  let ε : ℕ → ℝ := fun j => (2 : ℝ) ^ (-(↑j + 1 : ℤ)) * volume.real A
  let S : ℕ → Set (Rd d) := fun j => S_cont A (ε j)
  let σ : ℕ → ℝ := fun j => volume.real (S j)
  let a : ℕ → ℝ := fun j => σ j / σ (j + 1)
  have hε_pos : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  have hε_lt : ∀ j, ε j < volume.real A := fun j => by
    dsimp [ε]
    have hpow : (2 : ℝ) ^ (-(↑j + 1 : ℤ)) ≤ 1 / 2 := by
      have : (-(↑j + 1 : ℤ)) ≤ (-1 : ℤ) := by omega
      calc (2 : ℝ) ^ (-(↑j + 1 : ℤ)) ≤ (2 : ℝ) ^ (-1 : ℤ) :=
            zpow_le_zpow_right₀ (by norm_num) this
        _ = 1 / 2 := by norm_num
    nlinarith
  have hS_comp : ∀ j, IsCompact (S j) := fun j => isCompact_S_cont hAm hAtop (hε_lt j)
  have hS_meas : ∀ j, MeasurableSet (S j) := fun j => (hS_comp j).measurableSet
  have hS_fin : ∀ j, volume (S j) ≠ ⊤ := fun j => (hS_comp j).measure_lt_top.ne
  have hσ_pos : ∀ j, 0 < σ j := fun j => volume_S_cont_pos hAm hAtop (hε_pos j) (hε_lt j)
  have hlogX_ge4 : 4 ≤ Real.logb 2 (X_cont A B) := by
    have : Real.logb 2 16 ≤ Real.logb 2 (X_cont A B) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hX
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; ring
    linarith
  let L : ℝ := Real.logb 2 (X_cont A B) / (2 * (d : ℝ))
  have hL_pos : 0 < L := by dsimp [L]; positivity
  let N : ℕ := Nat.ceil L
  have hN_ge1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr hL_pos))
  have hN_ge_L : L ≤ (N : ℝ) := Nat.le_ceil L
  have hN_lt_L1 : (N : ℝ) < L + 1 := Nat.ceil_lt_add_one (le_of_lt hL_pos)
  have h2_rpow_logb : ∀ t : ℝ, (2 : ℝ) ^ (Real.logb 2 (X_cont A B) * t) = (X_cont A B) ^ t := by
    intro t
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_logb (by norm_num) (by norm_num) hXpos]
  by_cases hcase : (2 : ℝ) ^ (-(3 * (d : ℤ) * (N : ℤ))) * σ 0 ≤ σ N
  · -- First case: sum over j < N + AM-GM
    let I : ℕ → ℝ := fun j =>
      ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * min (ε j) (phi_cont A h ^ 2 / ε j)
    have hV_int := (lemma_3_1_V_cont hAm hAtop hBm hBtop).1
    have hV_eq := (lemma_3_1_V_cont hAm hAtop hBm hBtop).2
    have hscale : ∀ j ∈ Finset.range N,
        Integrable (fun h : Rd d => ‖hatInd_cont B h‖ ^ 2 * min (ε j) (phi_cont A h ^ 2 / ε j)) ∧
        ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
          (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * (a j) ^ (-(1 + (1 : ℝ) / (d : ℝ))) ≤ I j := by
      intro j hj
      have hjL : (j : ℝ) < L := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
      have h2dj_lt : (2 : ℝ) ^ ((d : ℤ) * (j : ℤ)) < (X_cont A B) ^ ((1 : ℝ) / 2) := by
        have hdj_lt : (((d : ℤ) * (j : ℤ) : ℤ) : ℝ) < Real.logb 2 (X_cont A B) * (1 / 2) := by
          push_cast
          have : (j : ℝ) * (2 * (d : ℝ)) < Real.logb 2 (X_cont A B) :=
            (lt_div_iff₀ (by positivity)).mp hjL
          linarith
        calc (2 : ℝ) ^ ((d : ℤ) * (j : ℤ))
            = (2 : ℝ) ^ (((d : ℤ) * (j : ℤ) : ℤ) : ℝ) := (Real.rpow_intCast 2 _).symm
          _ < (2 : ℝ) ^ (Real.logb 2 (X_cont A B) * (1 / 2)) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hdj_lt
          _ = (X_cont A B) ^ ((1 : ℝ) / 2) := h2_rpow_logb (1 / 2)
      exact scale_lower_bound hd hAm hA0 hAtop hBm hB0 hBtop hX j h2dj_lt
    have hsum_I_le : ∑ j ∈ Finset.range N, I j ≤ 4 * (2 * Real.pi) ^ (2 * d) * V_cont A B := by
      have h1 : ∑ j ∈ Finset.range N, I j =
          ∫ h : Rd d, ∑ j ∈ Finset.range N,
            ‖hatInd_cont B h‖ ^ 2 * min (ε j) (phi_cont A h ^ 2 / ε j) :=
        (integral_finsetSum _ fun j hj => (hscale j hj).1).symm
      rw [h1, show 4 * (2 * Real.pi) ^ (2 * d) * V_cont A B =
        4 * ((2 * Real.pi) ^ (2 * d) * V_cont A B) by ring, hV_eq, ← integral_const_mul]
      refine integral_mono (integrable_finsetSum _ fun j hj => (hscale j hj).1)
        (hV_int.const_mul 4) fun h => ?_
      rw [← Finset.mul_sum]
      have hdy := dyadic_min_sum_le hAr (phi_cont_nonneg A h) N
      have hsq : 0 ≤ ‖hatInd_cont B h‖ ^ 2 := sq_nonneg _
      nlinarith
    have hsum_lb :
        ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
          (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
          ∑ j ∈ Finset.range N, (a j) ^ (-(1 + (1 : ℝ) / (d : ℝ))) ≤
        ∑ j ∈ Finset.range N, I j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (hscale j hj).2
    have hamgm := am_gm_ratio_sum hσ_pos hN_ge1 (p := 1 + (1 : ℝ) / (d : ℝ)) (by positivity)
    have hratio_lb : (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) ≤
        (σ N / σ 0) ^ ((1 + (1 : ℝ) / (d : ℝ)) / (N : ℝ)) := by
      have hdiv : (2 : ℝ) ^ (-(3 * (d : ℤ) * (N : ℤ))) ≤ σ N / σ 0 :=
        (le_div_iff₀ (hσ_pos 0)).mpr hcase
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      calc (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ)))
          = (2 : ℝ) ^ (-(3 * ((d : ℝ) + 1))) := by
            rw [← Real.rpow_intCast]; congr 1; push_cast; ring
        _ = ((2 : ℝ) ^ (-(3 * (d : ℝ) * (N : ℝ)))) ^ ((1 + (1 : ℝ) / (d : ℝ)) / (N : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; field_simp [ne_of_gt hd_pos, ne_of_gt hNpos]
        _ = ((2 : ℝ) ^ (-(3 * (d : ℤ) * (N : ℤ)))) ^ ((1 + (1 : ℝ) / (d : ℝ)) / (N : ℝ)) := by
            congr 1; rw [← Real.rpow_intCast]; congr 1; push_cast; ring
        _ ≤ (σ N / σ 0) ^ ((1 + (1 : ℝ) / (d : ℝ)) / (N : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hdiv (by positivity)
    have hV_comb :
        (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / (256 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          ((N : ℝ) * (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ)))) ≤ V_cont A B := by
      have hstep : (N : ℝ) * (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) ≤
          ∑ j ∈ Finset.range N, (a j) ^ (-(1 + (1 : ℝ) / (d : ℝ))) :=
        le_trans (mul_le_mul_of_nonneg_left hratio_lb (Nat.cast_nonneg N)) hamgm
      have h1 : ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
            (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
            ((N : ℝ) * (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ)))) ≤
          4 * (2 * Real.pi) ^ (2 * d) * V_cont A B := by
        calc ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
              (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
              ((N : ℝ) * (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))))
            ≤ ((2 * Real.pi) ^ (2 * d) / (64 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) *
              (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
              ∑ j ∈ Finset.range N, (a j) ^ (-(1 + (1 : ℝ) / (d : ℝ))) := by gcongr
          _ ≤ ∑ j ∈ Finset.range N, I j := hsum_lb
          _ ≤ 4 * (2 * Real.pi) ^ (2 * d) * V_cont A B := hsum_I_le
      have hdiv : 0 < 4 * (2 * Real.pi) ^ (2 * d) := by positivity
      refine le_trans ?_ ((div_le_iff₀' hdiv).mpr h1)
      apply le_of_eq
      field_simp [ne_of_gt h2pi_2d]
      ring
    refine le_trans ?_ hV_comb
    unfold c_main
    have h1 : (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / (256 * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          (L * (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ)))) =
        (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) *
          (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
          (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B) := by
      dsimp [L]; field_simp [ne_of_gt hd_pos]; ring
    rw [← h1]
    gcongr
  · -- Second case: σ N < 2^(-3 d N) σ 0
    push Not at hcase
    have hσ0_le : σ 0 ≤ 2 * volume.real A := by
      have := lemma_2_1_base_cont hAm hA0 hAtop
      have hε0 : ε 0 = volume.real A / 2 := by dsimp [ε]; norm_num; ring
      dsimp [σ, S]; rwa [hε0]
    have h2dN_ge : (X_cont A B) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℤ) * (N : ℤ)) := by
      have hdN_ge : Real.logb 2 (X_cont A B) * (1 / 2) ≤ (((d : ℤ) * (N : ℤ) : ℤ) : ℝ) := by
        push_cast
        have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mp hN_ge_L
        linarith
      calc (X_cont A B) ^ ((1 : ℝ) / 2)
          = (2 : ℝ) ^ (Real.logb 2 (X_cont A B) * (1 / 2)) := (h2_rpow_logb (1 / 2)).symm
        _ ≤ (2 : ℝ) ^ (((d : ℤ) * (N : ℤ) : ℤ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hdN_ge
        _ = (2 : ℝ) ^ ((d : ℤ) * (N : ℤ)) := Real.rpow_intCast 2 _
    have h2_3dN_le : (2 : ℝ) ^ (-(3 * (d : ℤ) * (N : ℤ))) ≤ (X_cont A B) ^ (-(3 : ℝ) / 2) := by
      have h1 : (X_cont A B) ^ ((3 : ℝ) / 2) ≤ (2 : ℝ) ^ (3 * (d : ℤ) * (N : ℤ)) := by
        calc (X_cont A B) ^ ((3 : ℝ) / 2)
            = ((X_cont A B) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hXpos)]; norm_num
          _ ≤ ((2 : ℝ) ^ ((d : ℤ) * (N : ℤ))) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (by positivity) h2dN_ge 3
          _ = (2 : ℝ) ^ (3 * (d : ℤ) * (N : ℤ)) := by
              rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [zpow_neg, show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hXpos)]
      exact inv_anti₀ (by positivity) h1
    have hσN_le : σ N ≤ 2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * volume.real A := by
      calc σ N ≤ (2 : ℝ) ^ (-(3 * (d : ℤ) * (N : ℤ))) * σ 0 := le_of_lt hcase
        _ ≤ (X_cont A B) ^ (-(3 : ℝ) / 2) * (2 * volume.real A) := by gcongr
        _ = 2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * volume.real A := by ring
    have hX_mhalf : (X_cont A B) ^ (-(1 : ℝ) / 2) ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ (X_cont A B) ^ ((1 : ℝ) / 2) := by
        calc (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
          _ ≤ (X_cont A B) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by norm_num) hX (by norm_num)
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hXpos)]
      exact (inv_le_comm₀ (by positivity) (by norm_num)).mpr (by simpa using h4)
    have hplanch := plancherel_ind_cont hBm hBtop
    have hint_SN_le : ∫ h in S N, ‖hatInd_cont B h‖ ^ 2 ≤ (1 / 2 : ℝ) * (2 * Real.pi) ^ d * volume.real B := by
      have hbound_pt : ∫ h in S N, ‖hatInd_cont B h‖ ^ 2 ≤ ∫ _h in S N, (volume.real B) ^ 2 := by
        refine setIntegral_mono_on hplanch.1.integrableOn
          (integrableOn_const (hs := hS_fin N)) (hS_meas N) fun h _ => ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_hatInd_cont_le B h) 2
      have hconst_int : ∫ _h in S N, (volume.real B) ^ 2 = σ N * (volume.real B) ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
      have hcalc : 2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * volume.real A * (volume.real B) ^ 2 =
          2 * (X_cont A B) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ d * volume.real B := by
        have hXmul : (X_cont A B) ^ (-(3 : ℝ) / 2) * X_cont A B = (X_cont A B) ^ (-(1 : ℝ) / 2) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (X_cont A B)]
          rw [← Real.rpow_add hXpos]; congr 1; norm_num
        calc 2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * volume.real A * (volume.real B) ^ 2
            = 2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * (volume.real A * volume.real B) * volume.real B := by ring
          _ = 2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * ((2 * Real.pi) ^ d * X_cont A B) * volume.real B := by
              rw [hX_def]
          _ = 2 * ((X_cont A B) ^ (-(3 : ℝ) / 2) * X_cont A B) * (2 * Real.pi) ^ d * volume.real B := by ring
          _ = 2 * (X_cont A B) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ d * volume.real B := by rw [hXmul]
      calc ∫ h in S N, ‖hatInd_cont B h‖ ^ 2
          ≤ σ N * (volume.real B) ^ 2 := by linarith
        _ ≤ (2 * (X_cont A B) ^ (-(3 : ℝ) / 2) * volume.real A) * (volume.real B) ^ 2 := by gcongr
        _ = 2 * (X_cont A B) ^ (-(1 : ℝ) / 2) * (2 * Real.pi) ^ d * volume.real B := hcalc
        _ ≤ (1 / 2 : ℝ) * (2 * Real.pi) ^ d * volume.real B := by
            have : 2 * (X_cont A B) ^ (-(1 : ℝ) / 2) ≤ 1 / 2 := by linarith
            gcongr
    have hint_compl_ge : (1 / 2 : ℝ) * (2 * Real.pi) ^ d * volume.real B ≤
        ∫ h in (S N)ᶜ, ‖hatInd_cont B h‖ ^ 2 := by
      have hsplit := integral_add_compl (hS_meas N) hplanch.1
      rw [hplanch.2] at hsplit
      linarith
    have hV_int := (lemma_3_1_V_cont hAm hAtop hBm hBtop).1
    have hV_eq := (lemma_3_1_V_cont hAm hAtop hBm hBtop).2
    have hV_ge_compl : ε N * ∫ h in (S N)ᶜ, ‖hatInd_cont B h‖ ^ 2 ≤ (2 * Real.pi) ^ (2 * d) * V_cont A B := by
      rw [hV_eq, ← integral_const_mul]
      calc ∫ h in (S N)ᶜ, ε N * ‖hatInd_cont B h‖ ^ 2
          ≤ ∫ h in (S N)ᶜ, ‖hatInd_cont B h‖ ^ 2 * phi_cont A h := by
            refine setIntegral_mono_on (hplanch.1.const_mul (ε N)).integrableOn
              hV_int.integrableOn (hS_meas N).compl fun h hh => ?_
            have hgt : ε N < phi_cont A h := lt_of_not_ge hh
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (sq_nonneg _)
        _ ≤ ∫ h : Rd d, ‖hatInd_cont B h‖ ^ 2 * phi_cont A h := by
            refine setIntegral_le_integral hV_int ?_
            filter_upwards with h
            exact mul_nonneg (sq_nonneg _) (phi_cont_nonneg A h)
    have h2N_le : (2 : ℝ) ^ (N : ℤ) ≤ 2 * (X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
      calc (2 : ℝ) ^ (N : ℤ)
          = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_intCast 2 N).symm
        _ ≤ (2 : ℝ) ^ (L + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hN_lt_L1)
        _ = 2 * (2 : ℝ) ^ L := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
        _ = 2 * (X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
            dsimp [L]
            rw [div_eq_mul_inv, show (2 * (d : ℝ))⁻¹ = (1 : ℝ) / (2 * (d : ℝ)) by ring,
              h2_rpow_logb]
    have hV_ge_exp : (1 / 8 : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) ≤ V_cont A B := by
      have h1 : (1 / 2 : ℝ) * ε N * (2 * Real.pi) ^ d * volume.real B ≤
          (2 * Real.pi) ^ (2 * d) * V_cont A B := by
        have := mul_le_mul_of_nonneg_left hint_compl_ge (le_of_lt (hε_pos N))
        linarith
      have h2 : (2 : ℝ) ^ (-(↑N + 2 : ℤ)) * X_cont A B ≤ V_cont A B := by
        have hstep : (1 / 2 : ℝ) * ε N * (2 * Real.pi) ^ d * volume.real B =
            (2 * Real.pi) ^ (2 * d) * ((2 : ℝ) ^ (-(↑N + 2 : ℤ)) * X_cont A B) := by
          dsimp [ε]
          rw [show (2 * Real.pi) ^ (2 * d) * ((2 : ℝ) ^ (-(↑N + 2 : ℤ)) * X_cont A B) =
              ((2 * Real.pi) ^ (2 * d) * X_cont A B) * (2 : ℝ) ^ (-(↑N + 2 : ℤ)) by ring,
            hX_def2, show (-(↑N + 2 : ℤ)) = (-(↑N + 1 : ℤ)) - 1 by omega,
            zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
          ring
        rw [hstep] at h1
        exact le_of_mul_le_mul_left h1 h2pi_2d
      have h3 : (1 / 8 : ℝ) * (X_cont A B) ^ (-((1 : ℝ) / (2 * (d : ℝ)))) ≤ (2 : ℝ) ^ (-(↑N + 2 : ℤ)) := by
        rw [show (-(↑N + 2 : ℤ)) = -((N : ℤ) + 2) by omega, zpow_neg,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num,
          Real.rpow_neg (le_of_lt hXpos)]
        have h4 : (2 : ℝ) ^ (N : ℤ) * 4 ≤ 8 * (X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by linarith
        calc (1 / 8 : ℝ) * ((X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹
            = (8 * (X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ))))⁻¹ := by ring
          _ ≤ ((2 : ℝ) ^ (N : ℤ) * 4)⁻¹ := inv_anti₀ (by positivity) h4
      have h4 : (1 / 8 : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) =
          (1 / 8 : ℝ) * (X_cont A B) ^ (-((1 : ℝ) / (2 * (d : ℝ)))) * X_cont A B := by
        rw [sub_eq_add_neg, Real.rpow_add hXpos, Real.rpow_one]; ring
      rw [h4]
      exact le_trans (mul_le_mul_of_nonneg_right h3 (le_of_lt hXpos)) h2
    have hV_ge_log :
        (1 / (32 * (d : ℝ))) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B) ≤
          V_cont A B := by
      have hpow_split :
          (X_cont A B) ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) =
            (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * (X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ))) := by
        rw [← Real.rpow_add hXpos]
        congr 1; field_simp [ne_of_gt hd_pos]; ring
      have hrp := rpow_ge_logb_div hd hX
      calc (1 / (32 * (d : ℝ))) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B)
          = (1 / 8 : ℝ) * ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
              (Real.logb 2 (X_cont A B) / (4 * (d : ℝ)))) := by
            field_simp [ne_of_gt hd_pos]; ring
        _ ≤ (1 / 8 : ℝ) * ((X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) *
              (X_cont A B) ^ ((1 : ℝ) / (2 * (d : ℝ)))) := by gcongr
        _ = (1 / 8 : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (2 * (d : ℝ))) := by rw [← hpow_split]
        _ ≤ V_cont A B := hV_ge_exp
    refine le_trans ?_ hV_ge_log
    have hc_le : c_main d ≤ 1 / (32 * (d : ℝ)) := by
      unfold c_main
      have h2le : (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) ≤ 1 := by
        have : (-(3 * ((d + 1 : ℕ) : ℤ))) ≤ 0 := by omega
        exact le_trans (zpow_le_zpow_right₀ (by norm_num) this) (by norm_num)
      have h48ge : (1 : ℝ) ≤ (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hinv : (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ ≤ 1 / (32 * (d : ℝ)) := by
        rw [show (1 : ℝ) / (32 * (d : ℝ)) = (32 * (d : ℝ))⁻¹ from one_div _]
        exact inv_anti₀ (by positivity : (0 : ℝ) < 32 * (d : ℝ))
          (by nlinarith : 32 * (d : ℝ) ≤ 512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
      calc (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) *
            (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹
          ≤ 1 * (1 / (32 * (d : ℝ))) := mul_le_mul h2le hinv (by positivity) (by norm_num)
        _ = 1 / (32 * (d : ℝ)) := one_mul _
    gcongr

theorem theorem_1_1_proof (d : ℕ) (hd : 1 ≤ d) :
    ∃ c_d : ℝ, 0 < c_d ∧
      ∀ (A B : Set (Rd d)),
        MeasurableSet A → 0 < volume A → volume A ≠ ⊤ →
        MeasurableSet B → 0 < volume B → volume B ≠ ⊤ →
        (1 ≤ X_cont A B →
          c_d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B) ≤
            V_cont A B) ∧
        (X_cont A B ≤ 1 →
          (1 / 32 : ℝ) * X_cont A B ≤ V_cont A B) ∧
        (16 ≤ X_cont A B →
          (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) *
            (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ *
            (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B) ≤
            V_cont A B) := by
  refine ⟨c_main d, c_main_pos hd, fun A B hAm hA0 hAtop hBm hB0 hBtop => ?_⟩
  refine ⟨?_, theorem_1_1_small hd hAm hA0 hAtop hBm hB0 hBtop,
    theorem_1_1_large hd hAm hA0 hAtop hBm hB0 hBtop⟩
  intro hX1
  by_cases hX16 : 16 ≤ X_cont A B
  · have hlarge := theorem_1_1_large hd hAm hA0 hAtop hBm hB0 hBtop hX16
    have hlog := log_two_add_le_logb_two hX16
    have hcpos := c_main_pos hd
    have hXpos : 0 < X_cont A B := by linarith
    calc c_main d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)
        ≤ c_main d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.logb 2 (X_cont A B) := by
          gcongr
      _ ≤ V_cont A B := hlarge
  · push Not at hX16
    have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have h1d_le : (1 : ℝ) / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd_ge (by positivity)
    have h4pow : (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 4 := by
      calc (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1d_le
        _ = 4 := Real.rpow_one 4
    have hXpow : (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ X_cont A B := by
      calc (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ (X_cont A B) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hX1 (by linarith [show (0 : ℝ) ≤ 1 / (d : ℝ) by positivity])
        _ = X_cont A B := Real.rpow_one _
    have h33 := eq_3_3_cont hd hAm hA0 hAtop hBm hB0 hBtop
    have hV_ge : (1 / 32 : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤ V_cont A B := by
      refine le_trans ?_ h33
      refine le_min (by linarith) ?_
      have hden_pos : 0 < 8 * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
      calc (1 / 32 : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ))
          = (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / 32 := by ring
        _ ≤ (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) / (8 * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
    have hlog_le : Real.log (2 + X_cont A B) ≤ 18 := by
      have h1 := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 + X_cont A B)
      linarith
    have hc_le : c_main d * Real.log (2 + X_cont A B) ≤ 1 / 32 := by
      have hc1 : c_main d ≤ 1 / 576 := by
        unfold c_main
        have h2le : (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) ≤ 1 / 4 := by
          have : (-(3 * ((d + 1 : ℕ) : ℤ))) ≤ (-2 : ℤ) := by omega
          calc (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
                zpow_le_zpow_right₀ (by norm_num) this
            _ = 1 / 4 := by norm_num
        have h48ge : (1 : ℝ) ≤ (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.one_le_rpow (by norm_num) (by positivity)
        have hinv : (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ ≤ 1 / 512 := by
          rw [show (1 : ℝ) / 512 = (512 : ℝ)⁻¹ from one_div _]
          exact inv_anti₀ (by norm_num : (0 : ℝ) < 512)
            (by nlinarith : (512 : ℝ) ≤ 512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
        calc (2 : ℝ) ^ (-(3 * ((d + 1 : ℕ) : ℤ))) *
              (512 * (d : ℝ) * (48 : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹
            ≤ (1 / 4 : ℝ) * (1 / 512) := mul_le_mul h2le hinv (by positivity) (by norm_num)
          _ ≤ 1 / 576 := by norm_num
      have hlog_nn : 0 ≤ Real.log (2 + X_cont A B) := Real.log_nonneg (by linarith)
      have hc_nn : 0 ≤ c_main d := le_of_lt (c_main_pos hd)
      nlinarith
    calc c_main d * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) * Real.log (2 + X_cont A B)
        = (c_main d * Real.log (2 + X_cont A B)) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) := by ring
      _ ≤ (1 / 32 : ℝ) * (X_cont A B) ^ (1 - (1 : ℝ) / (d : ℝ)) := by gcongr
      _ ≤ V_cont A B := hV_ge

end FreeFermionEntanglement.Proofs.Theorem11
