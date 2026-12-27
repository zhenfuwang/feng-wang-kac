import FengWangKac.BoltzmannProductBarriers

/-! # The raw collision entropy integrand and its restriction to an energy sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}

def eventLoss (F : Configuration n → ℝ) (i j : Fin n) (z : Attempt n) :=
  ell (F z.1) (F (nextState i j z))

theorem ell_scale (x y : ℝ) (hp : 0 < r) : ell (r*x) (r*y) = r * ell x y := by
  rw [ell,ell,mul_div_mul_left _ _ hp.ne']
  ring

theorem costFlux_loss (W : Rate) (hij : i ≠ j) (F : Configuration n → ℝ) :
    (W.particle hij).costFlux F (tensorDensity baseThermal) = eventLoss F i j := by
  ext z
  have hp := tensorDensity_pos baseThermal_density.pos z.1
  rw [Jump.costFlux, likelihood,likelihood,
    baseThermal_equilibrium.particle_fixed baseThermal_density,← ell_scale _ _ hp,
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',Rate.particle_target]
  rfl

theorem costPair_loss (W : Rate) (hij : i ≠ j) (F : Configuration n → ℝ) :
    costPair W F (tensorDensity baseThermal) i j =
      ∫ z, eventLoss F i j z ∂(W.particle hij).law := by
  rw [costPair_eq W _ _ hij,costFlux_loss]

theorem ProductBarriers.event_bound (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (W : Rate) (hij : i ≠ j) :
    ∀ᵐ z ∂(W.particle hij).law, ‖eventLoss F i j z‖ ≤ lossEnvelope c C a A z.1 := by
  filter_upwards [(W.particle hij).ae_first h,(W.particle hij).ae_target h] with z hx hy
  rw [profile_target,profile_target,Rate.particle_target] at hy
  exact loss_envelope_bound hf hx hy

theorem ProductBarriers.event_integrable (h : ProductBarriers F c C a A)
    (hf : TwoGaussians f c C a A) (hm : AEStronglyMeasurable F volume)
    (hw : W.pair.Bounded K) (hij : i ≠ j) :
    Integrable (eventLoss F i j) (W.particle hij).law := by
  have h₁ := ((W.particle hij).source_meas hm).aemeasurable
  have h₂ := ((W.particle hij).target_meas hm).aemeasurable
  simp only [Rate.particle_target] at h₂
  exact ((W.bounded_particle hij hw).source hf.loss_integrable).mono'
    (((h₁.mul (h₁.div h₂).log).sub h₁).add h₂).aestronglyMeasurable (h.event_bound hf W hij)

theorem restricted_costPair (hp : 0 < r) (hs : Sector S R)
    (he : S.indicator F =ᵐ[volume] fun V => r*G V) (W : Rate) (hij : i ≠ j) :
    r * costPair W G (tensorDensity baseThermal) i j =
      ∫ z, (Prod.fst ⁻¹' S).indicator (eventLoss F i j) z ∂(W.particle hij).law := by
  rw [costPair_loss W hij,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(W.particle hij).ae_first he,(W.particle hij).ae_target he] with z hx hy
  rw [Rate.particle_target] at hy
  rw [eventLoss,← ell_scale _ _ hp,← hx,← hy]
  have hz : nextState i j z ∈ S ↔ z.1 ∈ S := hs.invariant _ _ _ _
  by_cases h : z.1 ∈ S
  · rw [indicator_of_mem h,indicator_of_mem (hz.mpr h),
      indicator_of_mem (show z ∈ Prod.fst ⁻¹' S from h)]
    rfl
  rw [indicator_of_notMem h,indicator_of_notMem (mt hz.mp h),
    indicator_of_notMem (show z ∉ Prod.fst ⁻¹' S from h)]
  simp [ell]

end FengWangKac.Boltzmann
