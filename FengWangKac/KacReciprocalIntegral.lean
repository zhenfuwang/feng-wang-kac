import FengWangKac.KacReciprocalPoint
import FengWangKac.KacReciprocalEstimate

/-!
# Integration of the angular entropy estimate

The compact support of the test controls all angular components. The
tested flux has the same integral as the negative normalized entropy
derivative by angular integration by parts in the collision-free buffer.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff

namespace FengWangKac.KacReciprocal

open SmoothParticle

variable {N n m : ℕ} {ψ : ℝ → ℝ} {F χ : Configuration N → ℝ}
  {L : Set (Configuration N)} {l : ℝ}

theorem integral_rate (hi : Integrable F) (hp : ∀ W, 0 ≤ roundMollify n F W)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hb : ∀ V ∈ tsupport χ, ∀ W, ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L) :
    Integrable (rate χ L n F) ∧ (∫ V, rate χ L n F V) = roundReciprocalRate χ n F := by
  let φ := test χ (roundMollify n F)
  have hφ : ContDiff ℝ ∞ φ := test_smooth hc (roundMollify_smooth hi.locallyIntegrable n) hp
  have hφk : HasCompactSupport φ := hk.mul_right
  have hs : Function.support φ ⊆ tsupport χ := (subset_tsupport φ).trans (test_support _ _)
  have hc' (i j : Fin N) (hij : i ≠ j) (k : Fin 3) : Integrable (component χ L n F i j k) := by
    have hu := roundMollify_smooth
      (KacRoundError.integrable_indicator hL hd hij hi).locallyIntegrable n
    exact ((contDiff_angular hφ i j k).continuous.mul
      (contDiff_angular hu i j k).continuous).integrable_of_hasCompactSupport
        (compact_angular (hφ.differentiable (by simp)) hφk i j k).mul_right
  have he := integral_roundMollifiedRate hi hk.isCompact hL hd hb hφ hs
  constructor
  · have hi' : Integrable (fun V => ∑ i, ∑ j ∈ Ioi i, ∑ k, component χ L n F i j k V) :=
      integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j hj =>
        integrable_finset_sum _ fun k _ => hc' i j (mem_Ioi.mp hj).ne k
    exact (hi'.div_const _).div_const _
  · unfold rate
    rw [integral_div,KacAngularFlux.integral_triples _ hc']
    change _ = -(∫ V, φ V * (∫ W, kacGenerator (fun Y => roundBump n (V-Y)) W * F W)) / N
    rw [neg_div] at he
    rw [he,neg_neg]
    rfl

theorem integrated (hn : 0 < N) (hc : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (hb : ∀ x, 0 ≤ x → ψ x ∈ Set.Icc 0 1)
    (hi : Integrable F) (hp : ∀ W, 0 ≤ roundMollify n F W)
    (hl : 0 < l) (hs : ∀ V ∈ tsupport (localEntropyWeight (N := N) ψ m), ∀ i j, i ≠ j →
        l ≤ ‖V i - V j‖⁻¹ ^ 3)
    (hL : IsCompact L) (hd : ∀ W ∈ L, Function.Injective W)
    (hbuf : ∀ V ∈ tsupport (localEntropyWeight ψ m), ∀ W,
      ‖V-W‖ ≤ 1 / ((n : ℝ) + 1) → W ∈ L)
    (he : Integrable (residual (tsupport (localEntropyWeight ψ m)) L n F)) :
    0 ≤ roundReciprocalRate (localEntropyWeight ψ m) n F +
        (∫ V : Configuration N, cutoffEnergy ψ (diagonalCutoff m) V) +
        l⁻¹ * ∫ V, residual (tsupport (localEntropyWeight ψ m)) L n F V := by
  have hu := roundMollify_smooth hi.locallyIntegrable n
  obtain ⟨hr,hr'⟩ := integral_rate hi hp (localEntropyWeight_smooth hc m)
    (localEntropyWeight_compact hk m) hL hd hbuf
  have h₁ := cutoffEnergy_integrable (N := N) hk m
  have h₂ := he.const_mul l⁻¹
  have h₃ : Integrable (fun V => rate (localEntropyWeight ψ m) L n F V +
      cutoffEnergy ψ (diagonalCutoff m) V) := hr.add h₁
  have h : 0 ≤ ∫ V, rate (localEntropyWeight ψ m) L n F V +
      cutoffEnergy ψ (diagonalCutoff m) V +
      l⁻¹ * residual (tsupport (localEntropyWeight ψ m)) L n F V :=
    integral_nonneg (point hn hc hb hu hp hl hs L)
  rw [integral_add h₃ h₂,integral_add hr h₁,hr',integral_const_mul] at h
  exact h

end FengWangKac.KacReciprocal
