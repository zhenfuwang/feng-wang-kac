import FengWangKac.BoltzmannRapidFisherSeed

/-! # Coercivity on an angular band with a local error -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RapidFisher
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}
open UniformScore
variable {X₁ S₀ X₂ Y₀ : ℝ}

theorem fiber_improved (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hX : 1 ≤ X) (hx : 1+‖x‖ ≤ 2*X) (hn : 1 ≤ n)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hr : r = ρ/X^n) (hs : s ∈ Continuation.band r)
    (hi : Integrable (diffusion γ f x s) (spinLaw 0)) :
    ground c₀ A₀ / (2*X)^3 * f x * gain (legPrice c₀ A₀ X ρ (scale ρ f x) n) ‖logGradient f x‖ ≤
      ∫ J, diffusion γ f x s J ∂spinLaw 0 := by
  have hp : 0 < X := by linarith [norm_nonneg x]
  refine (mul_le_mul_of_nonneg_left (seed_improved hf hc ha hl hX hx hn hρ hr hs)
    (mul_nonneg (div_nonneg (ground_pos hc A₀).le (by positivity)) (hf.density.pos x).le)).trans ?_
  rw [← integral_const_mul]
  exact integral_mono ((seed_integrable hf x s).const_mul _) hi (localized hf hc ha hl hγ hx s)

theorem band_improved (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hX : 1 ≤ X) (hx : 1+‖x‖ ≤ 2*X) (hn : 1 ≤ n)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hr : r = ρ/X^n)
    (hi : Integrable (Function.uncurry (diffusion γ f x)) (Spatial.angular b)) :
    Continuation.bandCost l 1 ν₀ * r^(-ν₀) *
      (ground c₀ A₀ / (2*X)^3 * f x * gain (legPrice c₀ A₀ X ρ (scale ρ f x) n) ‖logGradient f x‖) ≤ hour b γ f x := by
  let W := ground c₀ A₀ / (2*X)^3 * f x * gain (legPrice c₀ A₀ X ρ (scale ρ f x) n) ‖logGradient f x‖
  have hP := bandCost_pos hb.lower_pos zero_lt_one ν₀
  have hr' : r ∈ Ioc (0:ℝ) (1/2) := hr.symm ▸ UniformScore.radius hρ hX n
  have hR := hr'.1
  by_cases hw : 0 ≤ W
  case neg =>
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hw)).trans
      (hour_nonneg hf.density b γ x)
  obtain ⟨hn',he⟩ := mass_band hb hr'.1 (by linarith only [hr'.2,two_le_pi])
  have hm : MeasurableSet (Continuation.band r) := measurableSet_Ioc
  have hj : IntegrableOn (fun _ => W) (Continuation.band r) (angleMeasure b) :=
    integrableOn_const hn'
  refine (mul_le_mul_of_nonneg_right he hw).trans ?_
  refine le_trans ?_ (integral_prod _ hi).ge
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hm]
  refine integral_mono_ae (hj.integrable_indicator hm) hi.integral_prod_left ?_
  filter_upwards [hi.prod_right_ae] with s hs
  by_cases hs' : s ∈ Continuation.band r
  · rw [indicator_of_mem hs']
    exact fiber_improved hf hc ha hl hγ hX hx hn hρ hr hs' hs
  rw [indicator_of_notMem hs']
  exact integral_nonneg fun J => diffusion_nonneg hf.density γ x s J

theorem coercive_local (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hX : 1 ≤ X) (hx : 1+‖x‖ ≤ 2*X) (hn : 1 ≤ n)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2)) (hr : r = ρ/X^n)
    (hi : Integrable (Function.uncurry (diffusion γ f x)) (Spatial.angular b)) :
    f x * ‖logGradient f x‖^2 ≤
      UniformScore.factor c₀ A₀ l ν₀ * (2*X)^3 * r^ν₀ * hour b γ f x +
        36/Spatial.core^2 * (legPrice c₀ A₀ X ρ (scale ρ f x) n)^2 * f x := by
  have hp : 0 < X := by linarith [norm_nonneg x]
  have hr' : r ∈ Ioc (0:ℝ) (1/2) := hr.symm ▸ UniformScore.radius hρ hX n
  have hq := hr'.1
  have ht := factor_pos hc hb.lower_pos A₀ ν₀
  have h₀ := band_improved hf hc ha hl hγ hb hX hx hn hρ hr hi
  rw [← sub_le_iff_le_add]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ UniformScore.factor c₀ A₀ l ν₀ * (2*X)^3 * r^ν₀))
  have h₁ := bandCost_pos hb.lower_pos zero_lt_one ν₀
  have h₂ := ground_pos hc A₀
  have h₃ := Spatial.core_pos
  have h₄ : 0 < r^ν₀ := by positivity
  rw [Real.rpow_neg hq.le]
  unfold UniformScore.factor gain
  field_simp
  ring

end RapidFisher
end FengWangKac.Boltzmann.Continuation.Viscosity
