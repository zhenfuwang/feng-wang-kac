import FengWangKac.SuperadditivityMarginals

/-!
# Changing representatives in both convergence estimates

Marginalization respects almost-everywhere equality by Fubini. The
exceptional subset of the full configuration space may vary with time.
-/

noncomputable section
open MeasureTheory

namespace FengWangKac

variable {n k : ℕ} {F G : Configuration n → ℝ}

theorem normalizedEntropy_congr_left (h : F =ᵐ[volume] G) (R : Configuration n → ℝ) :
    normalizedEntropy F R = normalizedEntropy G R := by
  unfold normalizedEntropy
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with V hv
  simp only [entropyDensity,hv]

theorem marginalDensity_congr (h : F =ᵐ[volume] G) (hk : k ≤ n) :
    marginalDensity hk F =ᵐ[volume] marginalDensity hk G := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hj : ∀ᵐ z ∂volume, F (joinBlocks e z) = G (joinBlocks e z) :=
    (measurePreserving_joinBlocks e).quasiMeasurePreserving.ae h
  have hp : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume,
      F (joinBlocks e (x,y)) = G (joinBlocks e (x,y)) := Measure.ae_ae_of_ae_prod hj
  exact hp.mono fun _ hx => integral_congr_ae hx

theorem marginal_distance_congr (h : F =ᵐ[volume] G) (hk : k ≤ n) (R : Configuration k → ℝ) :
    (∫ x, |marginalDensity hk F x - R x|) = ∫ x, |marginalDensity hk G x - R x| := by
  apply integral_congr_ae
  filter_upwards [marginalDensity_congr h hk] with x hx
  rw [hx]

end FengWangKac
