import FengWangKac.BoltzmannPeakSeriesDyadic
import FengWangKac.BoltzmannPeakSeriesReciprocal

/-! # The inverse height exponent dictated by the kinetic time scale -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

/-- Dimensionless inverse growth factor at a time distance d,
with v the reciprocal of the height. -/
def inverseGrowth (A d v : ℝ) := (v^A/d)^((1-A)⁻¹)

theorem inverseGrowth_nn (hd : 0 < d) (hv : 0 ≤ z) (A : ℝ) :
    0 ≤ inverseGrowth A d z := Real.rpow_nonneg
  (div_nonneg (Real.rpow_nonneg hv _) hd.le) _

theorem comparison (hA : A ∈ Ioo (0:ℝ) 1) (hd : 0 < d) (he : d ≤ t)
    (hx : 0 ≤ z) (hy : z ≤ y) :
    inverseGrowth A t z ≤ inverseGrowth A d y := by
  have hh := hd.trans_le he
  have hv := hx.trans hy
  exact Real.rpow_le_rpow (by positivity) (div_le_div₀
    (by positivity) (Real.rpow_le_rpow hx hy hA.1.le) hd he)
    (inv_nonneg.mpr (sub_nonneg.mpr hA.2.le))

theorem identity (hc : 0 < c) (hr : 0 < r) (hB : 0 < B)
    (he : κ+ν₀ = 2+A) (ha : A < 1) :
    inverseGrowth A (duration c ν₀ B r/8) (windowLevel B r κ)⁻¹ =
      (8/c)^((1-A)⁻¹)*(r^(κ-2)*B) := by
  have h₀ : A = κ+ν₀-2 := by linarith only [he]
  have h₁ : ((windowLevel B r κ)⁻¹)^A/(duration c ν₀ B r/8) =
      8/c*(r^(κ-2)*B)^(1-A) := by
    unfold windowLevel duration
    rw [Real.inv_rpow (by positivity),Real.mul_rpow hB.le (by positivity),
      ← Real.rpow_mul hr.le,Real.mul_rpow (by positivity) hB.le,← Real.rpow_mul hr.le,
      Real.rpow_sub hB,Real.rpow_one,
      show (κ-2)*(1-A) = -((κ-3)*A)-ν₀ by rw [h₀]; ring,
      Real.rpow_sub hr,Real.rpow_neg hr.le]
    field_simp
  rw [inverseGrowth,h₁,Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_rpow_inv (by positivity) (sub_pos.mpr ha).ne']

theorem decay (hA : A ∈ Ioo (0:ℝ) 1) (hc : 0 < c) (hr : 0 < r) (hB : 0 < B)
    (he : κ+ν₀ = 2+A) (ht : duration c ν₀ B r ≤ 8*d)
    (hu : ¬ (∀ᵐ v, f v ≤ windowLevel B r κ)) :
    inverseGrowth A d (reciprocal f) ≤ (8/c)^((1-A)⁻¹)*(r^(κ-2)*B) := by
  have hp : reciprocal f ≤ (windowLevel B r κ)⁻¹ := by
    by_contra! hh
    have hv := inv_pos.mpr (windowLevel_pos hB hr κ)
    have hz := (inv_anti₀ hv hh.le).trans_eq (inv_inv _)
    exact hu ((to_height (hv.trans hh)).mono fun _ hw => hw.trans hz)
  rw [← identity hc hr hB he hA.2]
  exact comparison hA (div_pos (duration_pos hc hB hr _) (by norm_num))
    (by linarith only [ht]) (reciprocal_nn f) hp

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
