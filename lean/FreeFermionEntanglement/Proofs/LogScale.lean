/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import FreeFermionEntanglement.Defs.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 4 Algebraic Engine: Dyadic Scale Sum and AM-GM Bounds

Shared elementary lemmas used for both continuum (`Theorem 1.1`) and lattice
(`Theorem 1.5(a)` and `Theorem 1.5(b)`) logarithmic multiscale arguments.
-/

@[expose] public section

namespace FreeFermionEntanglement.Proofs.LogScale

open Finset

private lemma dyadic_step (M : ℝ) (j : ℕ) :
    ((2 : ℝ) ^ (-(↑(j + 1) + 1 : ℤ))) * M = (((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M) / 2 := by
  have h1 : (-(↑(j + 1) + 1 : ℤ)) = (-(↑j + 1 : ℤ)) - 1 := by omega
  rw [h1, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

private lemma dyadic_shift (M : ℝ) (j k : ℕ) :
    ((2 : ℝ) ^ (-(↑(j + k) + 1 : ℤ))) * M =
      (((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M) * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, dyadic_step, ih, pow_succ]
    ring

private lemma geom_half_sum_le (N : ℕ) : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  have heq : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
  linarith

private lemma prod_ratio_tele {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j) (N : ℕ) :
    ∏ j ∈ Finset.range N, (σ (j + 1) / σ j) = σ N / σ 0 := by
  induction N with
  | zero => simp [div_self (ne_of_gt (hσ 0))]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [ne_of_gt (hσ n), ne_of_gt (hσ 0)]

/-- Dyadic sum bound: for any `M > 0`, `φ ≥ 0`, and `N : ℕ`, with `ε_j = 2^{-(j+1)} M`,
`∑_{j < N} min(ε_j, φ² / ε_j) ≤ 4 φ`. -/
theorem dyadic_min_sum_le {M φ : ℝ} (hM : 0 < M) (hφ : 0 ≤ φ) (N : ℕ) :
    ∑ j ∈ Finset.range N,
      min (((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M) (φ ^ 2 / (((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M)) ≤
      4 * φ := by
  by_cases hφ0 : φ = 0
  · subst hφ0
    have hzero : ∀ j ∈ Finset.range N,
        min (((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M) (0 ^ 2 / (((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M)) = 0 := by
      intro j _
      have hε : 0 ≤ ((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M := by positivity
      rw [zero_pow (by norm_num), zero_div, min_eq_right hε]
    rw [Finset.sum_eq_zero hzero]
    linarith
  have hφpos : 0 < φ := lt_of_le_of_ne hφ (Ne.symm hφ0)
  let ε : ℕ → ℝ := fun j => ((2 : ℝ) ^ (-(↑j + 1 : ℤ))) * M
  have hε_pos : ∀ j, 0 < ε j := fun j => by dsimp [ε]; positivity
  let S₁ := (Finset.range N).filter (fun j => ε j ≤ φ)
  let S₂ := (Finset.range N).filter (fun j => ¬ ε j ≤ φ)
  have hsplit :
      ∑ j ∈ Finset.range N, min (ε j) (φ ^ 2 / ε j) =
        ∑ j ∈ S₁, min (ε j) (φ ^ 2 / ε j) + ∑ j ∈ S₂, min (ε j) (φ ^ 2 / ε j) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun j => ε j ≤ φ)]
  have hS₁ : ∑ j ∈ S₁, min (ε j) (φ ^ 2 / ε j) ≤ 2 * φ := by
    by_cases hne : S₁.Nonempty
    · let j₀ := S₁.min' hne
      have hj₀_mem : j₀ ∈ S₁ := Finset.min'_mem S₁ hne
      have hj₀_le : ε j₀ ≤ φ := (Finset.mem_filter.mp hj₀_mem).2
      have hterm : ∀ j ∈ S₁, min (ε j) (φ ^ 2 / ε j) ≤ ε j₀ * ((1 / 2 : ℝ) ^ (j - j₀)) := by
        intro j hj
        have hge : j₀ ≤ j := Finset.min'_le S₁ j hj
        have hε_eq : ε j = ε j₀ * (1 / 2 : ℝ) ^ (j - j₀) := by
          have := dyadic_shift M j₀ (j - j₀)
          rw [Nat.add_sub_of_le hge] at this
          exact this
        calc min (ε j) (φ ^ 2 / ε j) ≤ ε j := min_le_left _ _
          _ = ε j₀ * (1 / 2 : ℝ) ^ (j - j₀) := hε_eq
      have hsum_le : ∑ j ∈ S₁, min (ε j) (φ ^ 2 / ε j) ≤
          ∑ k ∈ Finset.range N, ε j₀ * (1 / 2 : ℝ) ^ k := by
        calc ∑ j ∈ S₁, min (ε j) (φ ^ 2 / ε j)
            ≤ ∑ j ∈ S₁, ε j₀ * (1 / 2 : ℝ) ^ (j - j₀) := Finset.sum_le_sum hterm
          _ = ∑ k ∈ S₁.image (fun j => j - j₀), ε j₀ * (1 / 2 : ℝ) ^ k := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              have ha' : j₀ ≤ a := Finset.min'_le S₁ a ha
              have hb' : j₀ ≤ b := Finset.min'_le S₁ b hb
              dsimp only at hab
              omega
          _ ≤ ∑ k ∈ Finset.range N, ε j₀ * (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
              have hjN : j < N := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
              exact Finset.mem_range.mpr (by omega)
      calc ∑ j ∈ S₁, min (ε j) (φ ^ 2 / ε j)
          ≤ ∑ k ∈ Finset.range N, ε j₀ * (1 / 2 : ℝ) ^ k := hsum_le
        _ = ε j₀ * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ ε j₀ * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le N) (le_of_lt (hε_pos j₀))
        _ ≤ 2 * φ := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  have hS₂ : ∑ j ∈ S₂, min (ε j) (φ ^ 2 / ε j) ≤ 2 * φ := by
    by_cases hne : S₂.Nonempty
    · let j₁ := S₂.max' hne
      have hj₁_mem : j₁ ∈ S₂ := Finset.max'_mem S₂ hne
      have hj₁_gt : φ < ε j₁ := lt_of_not_ge (Finset.mem_filter.mp hj₁_mem).2
      have hterm : ∀ j ∈ S₂,
          min (ε j) (φ ^ 2 / ε j) ≤ (φ ^ 2 / ε j₁) * ((1 / 2 : ℝ) ^ (j₁ - j)) := by
        intro j hj
        have hle : j ≤ j₁ := Finset.le_max' S₂ j hj
        have hε_eq : ε j₁ = ε j * (1 / 2 : ℝ) ^ (j₁ - j) := by
          have := dyadic_shift M j (j₁ - j)
          rw [Nat.add_sub_of_le hle] at this
          exact this
        have hratio : φ ^ 2 / ε j = (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ (j₁ - j) := by
          have h1 : ε j ≠ 0 := ne_of_gt (hε_pos j)
          have h2 : ε j₁ ≠ 0 := ne_of_gt (hε_pos j₁)
          rw [hε_eq] at h2 ⊢
          field_simp
        calc min (ε j) (φ ^ 2 / ε j) ≤ φ ^ 2 / ε j := min_le_right _ _
          _ = (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ (j₁ - j) := hratio
      have hsum_le : ∑ j ∈ S₂, min (ε j) (φ ^ 2 / ε j) ≤
          ∑ k ∈ Finset.range N, (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ k := by
        calc ∑ j ∈ S₂, min (ε j) (φ ^ 2 / ε j)
            ≤ ∑ j ∈ S₂, (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ (j₁ - j) := Finset.sum_le_sum hterm
          _ = ∑ k ∈ S₂.image (fun j => j₁ - j), (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ k := by
              rw [Finset.sum_image]
              intro a ha b hb hab
              have ha' : a ≤ j₁ := Finset.le_max' S₂ a ha
              have hb' : b ≤ j₁ := Finset.le_max' S₂ b hb
              dsimp only at hab
              omega
          _ ≤ ∑ k ∈ Finset.range N, (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ k := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro k hk
              rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
              have hj₁N : j₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp hj₁_mem).1
              exact Finset.mem_range.mpr (by omega)
      have hfrac_le : φ ^ 2 / ε j₁ ≤ φ := by
        rw [div_le_iff₀ (hε_pos j₁)]
        nlinarith
      calc ∑ j ∈ S₂, min (ε j) (φ ^ 2 / ε j)
          ≤ ∑ k ∈ Finset.range N, (φ ^ 2 / ε j₁) * (1 / 2 : ℝ) ^ k := hsum_le
        _ = (φ ^ 2 / ε j₁) * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
        _ ≤ (φ ^ 2 / ε j₁) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le N) (by positivity)
        _ ≤ 2 * φ := by linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      linarith
  linarith

/-- AM-GM telescoping bound for the multiscale ratios `a_j = σ_j / σ_{j+1}`:
for positive `σ : ℕ → ℝ`, `N ≥ 1`, and `p > 0`,
`N * (σ N / σ 0) ^ (p / N) ≤ ∑_{j < N} (σ j / σ (j + 1)) ^ (-p)`. -/
theorem am_gm_ratio_sum {σ : ℕ → ℝ} (hσ : ∀ j, 0 < σ j) {N : ℕ} (hN : 1 ≤ N)
    {p : ℝ} (hp : 0 < p) :
    (N : ℝ) * (σ N / σ 0) ^ (p / (N : ℝ)) ≤
      ∑ j ∈ Finset.range N, (σ j / σ (j + 1)) ^ (-p) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm_pos : ∀ j, 0 < (σ j / σ (j + 1)) ^ (-p) := fun j =>
    Real.rpow_pos_of_pos (div_pos (hσ j) (hσ (j + 1))) _
  have hprod : ∏ j ∈ Finset.range N, (σ j / σ (j + 1)) ^ (-p) = (σ N / σ 0) ^ p := by
    have hterm_eq : ∀ j, (σ j / σ (j + 1)) ^ (-p) = (σ (j + 1) / σ j) ^ p := fun j => by
      rw [Real.rpow_neg (le_of_lt (div_pos (hσ j) (hσ (j + 1)))),
        ← Real.inv_rpow (le_of_lt (div_pos (hσ j) (hσ (j + 1)))), inv_div]
    simp_rw [hterm_eq]
    rw [← prod_ratio_tele hσ N,
      Real.finsetProd_rpow (Finset.range N) (fun j => σ (j + 1) / σ j)
        (fun j _ => le_of_lt (div_pos (hσ (j + 1)) (hσ j)))]
  let G : ℝ := (σ N / σ 0) ^ (p / (N : ℝ))
  have hGpos : 0 < G := Real.rpow_pos_of_pos (div_pos (hσ N) (hσ 0)) _
  have hG_pow : G ^ N = (σ N / σ 0) ^ p := by
    dsimp [G]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (div_pos (hσ N) (hσ 0)))]
    congr 1
    field_simp [ne_of_gt hNpos]
  have hlog_sum : ∑ j ∈ Finset.range N, Real.log ((σ j / σ (j + 1)) ^ (-p) / G) = 0 := by
    have hlog_eq : ∀ j ∈ Finset.range N,
        Real.log ((σ j / σ (j + 1)) ^ (-p) / G) =
          Real.log ((σ j / σ (j + 1)) ^ (-p)) - Real.log G := fun j _ =>
      Real.log_div (ne_of_gt (hterm_pos j)) (ne_of_gt hGpos)
    rw [Finset.sum_congr rfl hlog_eq, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul,
      ← Real.log_prod (fun j _ => ne_of_gt (hterm_pos j)), hprod, ← hG_pow,
      Real.log_pow, sub_self]
  have hle : ∑ j ∈ Finset.range N, Real.log ((σ j / σ (j + 1)) ^ (-p) / G) ≤
      ∑ j ∈ Finset.range N, ((σ j / σ (j + 1)) ^ (-p) / G - 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    exact Real.log_le_sub_one_of_pos (div_pos (hterm_pos j) hGpos)
  rw [hlog_sum, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one] at hle
  have hle2 : (N : ℝ) ≤ (∑ j ∈ Finset.range N, (σ j / σ (j + 1)) ^ (-p)) / G := by linarith
  exact (le_div_iff₀ hGpos).mp hle2

/-- For `X ≥ 16`, `Real.log (2 + X) ≤ Real.logb 2 X`. -/
theorem log_two_add_le_logb_two {X : ℝ} (hX : 16 ≤ X) :
    Real.log (2 + X) ≤ Real.logb 2 X := by
  rw [Real.logb]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by
    have := Real.log_two_lt_d9
    linarith
  have h2X : 2 + X ≤ X ^ ((5 : ℝ) / 4) := by
    have hX0 : 0 < X := by linarith
    have hlin : 2 + X ≤ (9 / 8 : ℝ) * X := by linarith
    have h4 : (2 + X) ^ 4 ≤ X ^ 5 := by
      have h98 : ((9 / 8 : ℝ) * X) ^ 4 = (6561 / 4096 : ℝ) * X ^ 4 := by ring
      have hpow4 : (2 + X) ^ 4 ≤ ((9 / 8 : ℝ) * X) ^ 4 := by gcongr
      have hX4 : 0 ≤ X ^ 4 := by positivity
      have h5 : (6561 / 4096 : ℝ) * X ^ 4 ≤ X ^ 5 := by
        rw [show X ^ 5 = X * X ^ 4 by ring]
        nlinarith
      linarith
    have h4' : (2 + X) ^ (4 : ℝ) ≤ (X ^ ((5 : ℝ) / 4)) ^ (4 : ℝ) := by
      rw [← Real.rpow_mul (le_of_lt hX0)]
      norm_num
      exact_mod_cast h4
    exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 4)).mp h4'
  have hlog_le : Real.log (2 + X) ≤ (5 / 4 : ℝ) * Real.log X := by
    calc Real.log (2 + X) ≤ Real.log (X ^ ((5 : ℝ) / 4)) :=
          Real.log_le_log (by linarith) h2X
      _ = (5 / 4 : ℝ) * Real.log X := Real.log_rpow (by linarith) _
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  nlinarith

/-- For `D ≥ 1` and `X ≥ 16`, `X ^ (1 / (2 * D)) ≥ log_2 X / (4 * D)`. -/
theorem rpow_ge_logb_div {D : ℕ} (hD : 1 ≤ D) {X : ℝ} (hX : 16 ≤ X) :
    Real.logb 2 X / (4 * (D : ℝ)) ≤ X ^ ((1 : ℝ) / (2 * (D : ℝ))) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hXpos : 0 < X := by linarith
  have hu_pos : 0 < X ^ ((1 : ℝ) / (2 * (D : ℝ))) := Real.rpow_pos_of_pos hXpos _
  have hlog_u : Real.log (X ^ ((1 : ℝ) / (2 * (D : ℝ)))) ≤ X ^ ((1 : ℝ) / (2 * (D : ℝ))) := by
    have h := Real.log_le_sub_one_of_pos hu_pos
    linarith
  rw [Real.log_rpow hXpos] at hlog_u
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlogX_nonneg : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rw [Real.logb, div_div]
  have hdenom : 2 * (D : ℝ) ≤ Real.log 2 * (4 * (D : ℝ)) := by nlinarith
  calc Real.log X / (Real.log 2 * (4 * (D : ℝ)))
      ≤ Real.log X / (2 * (D : ℝ)) :=
        div_le_div_of_nonneg_left hlogX_nonneg (by positivity) hdenom
    _ = (1 / (2 * (D : ℝ))) * Real.log X := by ring
    _ ≤ X ^ ((1 : ℝ) / (2 * (D : ℝ))) := hlog_u

end FreeFermionEntanglement.Proofs.LogScale
