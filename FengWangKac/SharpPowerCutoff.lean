import FengWangKac.SharpPowerAlgebra

/-!
# Approximating a closed energy sublevel away from diagonals

Take an exterior transition of width 1/(n+1). Together with the
diagonal cutoff, it converges almost everywhere to the indicator of
the closed sublevel, including on its boundary.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.PowerLocal

open KacEntropyYoung

variable {N : ℕ} {B : ℝ}

def ramp (B : ℝ) (N n : ℕ) (e : ℝ) :=
  smoothTransition (1 + ((n : ℝ) + 1) * (B * N - e))

def mask (B : ℝ) (n : ℕ) : Configuration N → ℝ :=
  localEntropyWeight (ramp B N n) n

theorem ramp_smooth (B : ℝ) (N n : ℕ) : ContDiff ℝ ∞ (ramp B N n) :=
  smoothTransition.contDiff.comp (contDiff_const.add
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem mask_smooth (B : ℝ) (n : ℕ) : ContDiff ℝ ∞ (mask (N := N) B n) :=
  localEntropyWeight_smooth (ramp_smooth _ _ _) _

theorem mask_range (B : ℝ) (n : ℕ) (V : Configuration N) : mask B n V ∈ Icc 0 1 :=
  localEntropyWeight_range (fun _ _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) n V

theorem mask_support (hn : 0 < N) (B : ℝ) (n : ℕ) :
    tsupport (mask (N := N) B n) ⊆ lowEnergy (B + 1) N := by
  refine closure_minimal ?_ (lowEnergy_isCompact _ _).isClosed
  intro V h
  by_contra hv
  have hx : (B + 1) * N < energy V := lt_of_not_ge hv
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have he : ramp B N n (energy V) = 0 := by
    apply smoothTransition.zero_of_nonpos
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (show 0 ≤ energy V - B * N from by linarith)]
  exact h (by rw [mask,localEntropyWeight_apply,he,zero_mul])

theorem mask_limit (B : ℝ) :
    ∀ᵐ V : Configuration N ∂volume, ∀ᶠ n in atTop,
      mask B n V = (lowEnergy B N).indicator (fun _ => 1) V := by
  filter_upwards [diagonalCutoff_ae_one] with V hv
  by_cases he : V ∈ lowEnergy B N
  · have he' : 0 ≤ B * N - energy V := sub_nonneg.mpr he
    filter_upwards [hv] with n hn
    rw [indicator_of_mem he,mask,localEntropyWeight_apply,hn,one_pow,mul_one,ramp]
    exact smoothTransition.one_of_one_le (le_add_of_nonneg_right (by positivity))
  · have he' : 0 < energy V - B * N := sub_pos.mpr (lt_of_not_ge he)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds he')] with n hn
    have h := (div_lt_iff₀ (by positivity : (0:ℝ) < n + 1)).mp hn
    rw [indicator_of_notMem he,mask,localEntropyWeight_apply,ramp,
      smoothTransition.zero_of_nonpos (by linarith :
        1 + ((n : ℝ) + 1) * (B * N - energy V) ≤ 0),zero_mul]

def diagonalEnergy (n : ℕ) (V : Configuration N) :=
  collisionForm V (fun i => particleGradient (diagonalCutoff n) i V)

theorem diagonalEnergy_eventually_zero (V : Configuration N) :
    ∀ᶠ n in atTop, diagonalEnergy n V = 0 ∧ gradientFlux (diagonalCutoff n) V = 0 := by
  filter_upwards [diagonalCutoff_gradient_eventually_zero V] with n hn
  constructor
  · simp [diagonalEnergy,collisionForm,pairCost,hn]
  · funext A
    simp [gradientFlux,mixed,hn]

theorem mask_flux (B : ℝ) (n : ℕ) (V A : Configuration N) :
    |gradientFlux (mask B n) V A| ≤ collisionForm V A + diagonalEnergy n V := by
  have h := KacEntropyYoung.absorb zero_lt_one V A
    (fun i => particleGradient (diagonalCutoff n) i V) (diagonalCutoff n V) 1
  rw [mask,gradientFlux_energy ((ramp_smooth _ _ _).differentiable (by simp)),mul_assoc,
    abs_mul,abs_of_nonneg (show 0 ≤ ramp B N n (energy V) from smoothTransition.nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (smoothTransition.le_one _)).trans ?_
  rw [mul_one,one_mul,one_pow,one_div,inv_one,one_mul] at h
  exact h.trans (add_le_add (mul_le_of_le_one_left (collisionForm_nonneg _ _)
    (pow_le_one₀ (diagonalCutoff_range n V).1 (diagonalCutoff_range n V).2)) le_rfl)

theorem mask_flux_zero (B : ℝ) (V A : Configuration N) :
    ∀ᶠ n in atTop, gradientFlux (mask B n) V A = 0 := by
  filter_upwards [diagonalEnergy_eventually_zero V] with n hn
  rw [mask,gradientFlux_energy ((ramp_smooth _ _ _).differentiable (by simp)), hn.2,
    Pi.zero_apply,mul_zero]

end FengWangKac.Sharp.PowerLocal
