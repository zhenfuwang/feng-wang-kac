import FengWangKac.BoltzmannCapMassErrors
import FengWangKac.BoltzmannHSEcnEstimate

/-! # Comparison at a contact point with a coarser mass estimate -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

theorem contact_ratio (hf : Density f) (ha : 0 < a) (hρ : 0 < ρ)
    (hr : ρ ≤ R) (hs : Scale f a κ j R) (x : Velocity) :
    sample (cap (a*ρ)) f x / (a*ρ)^κ ≤ R^j/ρ^κ := by
  have ht := (sample_peak hf (mul_pos ha hρ) x).trans
    ((peak_mono hf (mul_pos ha hρ) (mul_le_mul_of_nonneg_left hr ha.le)).trans hs)
  refine (div_le_div_of_nonneg_right ht (by positivity : 0 ≤ (a*ρ)^κ)).trans_eq ?_
  rw [Real.mul_rpow ha.le hρ.le]
  exact mul_div_mul_left _ _ (by positivity)

theorem returned_mass (hf : Density f) (ha : 0 < a) (hρ : 0 < ρ)
    (hr : ρ ≤ R) (hs : Scale f a κ j R)
    (hy : 32*X*K*ρ ≤ R) (he : a^κ*ρ^j ≤ sample (cap (a*ρ)) f x) :
    (∫ v in closedBall x (32*X*K*(a*ρ)), f v) ≤
      128*(R^j/ρ^j)*sample (cap (a*ρ)) f x := by
  have ht : 32*X*K*(a*ρ) ≤ a*R := by
    linarith only [mul_le_mul_of_nonneg_left hy ha.le]
  have hm : (∫ v in closedBall x (32*X*K*(a*ρ)), f v) ≤ ∫ v in closedBall x (a*R), f v :=
    setIntegral_mono_set hf.integrable.integrableOn (ae_of_all _ hf.nonneg)
      (ae_of_all _ fun _ h => closedBall_subset_closedBall ht h)
  have hp := hρ.trans_le hr
  refine hm.trans ((peak_ball hf (mul_pos ha hp) x).trans ?_)
  refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 128)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 128*(R^j/ρ^j))))
  exact le_of_eq (by field_simp)

theorem local_contact (hi : Integrable (test f x (a*ρ)) (full b γ).law)
    (hf : Density f) (hb : Charges b ν₀ G) (hγ : VerySoft γ) (he : κ = -(γ+ν₀))
    (ha : 0 < a) (hp : Placement ρ R K A L Y) (hs : Scale f a κ j R)
    (hx : AtPeak f (a*ρ) x) :
    (a*ρ)^ν₀ * drift b γ f x (a*ρ) (localPairs x L (a*ρ)) ≤
      nearCost γ G * L^6 * (R^j/ρ^κ) * sample (cap (a*ρ)) f x := by
  have hr := mul_pos ha hp.small.1
  have hN := nearCost_nonneg hγ (zero_le_one.trans hb.size)
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.rpow_nonneg hr.le ν₀)).trans
    ((scaled_local hi hf hb hγ hr hp.local_large hx he).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (contact_ratio hf ha hp.small.1 hp.previous.1 hs x) (by positivity)) (cap_nonneg hf _ _)

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
