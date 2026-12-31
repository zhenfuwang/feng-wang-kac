import FengWangKac.BoltzmannSuperlevelReversal
import FengWangKac.BoltzmannGoodCut

/-! # Removing only the angular cutoff for an integrable collision increment -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

theorem angle_le (b : Angular) (γ ε : ℝ) (e : Event) :
    full (angleCut b ε) γ e ≤ full b γ e := by
  rcases e with ⟨p,σ⟩
  by_cases h : speed p = 0
  · simp [full,isotropic,h]
  rw [full_eq h,full_eq h]
  exact mul_le_mul_of_nonneg_left (angleCut_le _ _ _) (Real.rpow_nonneg (speed_nonneg _) _)

theorem rate_eq (hb : b.Folded) (γ : ℝ) (e : Event) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), full (angleCut b ε) γ e = full b γ e := by
  rcases e with ⟨p,σ⟩
  filter_upwards [eventually_good_cut hb,eventually_full hb 0 (p,σ)] with ε h he
  rw [← h.full_eq_cutoff] at he
  by_cases hx : speed p = 0
  · simp [full,isotropic,hx]
  rw [full_eq hx,full_eq hx,Real.rpow_zero,one_mul,one_mul] at he
  rw [full_eq hx,full_eq hx,he]

theorem angle_limit (hb : b.Folded) (hi : Integrable F (full b γ).law)
    (hm : Measurable F) :
    Tendsto (fun ε => ∫ e, full (angleCut b ε) γ e * F e ∂events) (𝓝[>] (0:ℝ))
      (𝓝 (∫ e, full b γ e * F e ∂events)) := by
  have hh : Integrable (fun e => full b γ e * F e) events :=
    (full b γ).pair.law_integrable.mp hi
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall fun ε =>
    ((full (angleCut b ε) γ).measurable.mul hm).aestronglyMeasurable) ?_ hh.norm ?_
  · filter_upwards with ε
    filter_upwards with e
    rw [norm_mul,norm_mul,Real.norm_of_nonneg ((full (angleCut b ε) γ).nonneg _),
      Real.norm_of_nonneg ((full b γ).nonneg _)]
    exact mul_le_mul_of_nonneg_right (angle_le _ _ _ _) (norm_nonneg _)
  filter_upwards with e
  exact tendsto_const_nhds.congr' ((rate_eq hb γ e).mono fun ε h =>
    congrArg (· * F e) h.symm)

theorem gate_limit (hf : Density f) (hb : b.Folded)
    (hi : Integrable (difference f) (full b γ).law) (M : ℝ) :
    Tendsto (fun ε => ∫ v, gate M f v * Q (full (angleCut b ε) γ) f f v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v, gate M f v * flux b γ f v)) := by
  have hm := gate_meas hf.measurable M
  have hu := gate_bound M f
  have h₀ : Measurable (fun e : Event => gate M f (before e).1) := hm.comp measurable_fst.fst
  have hj := hi.bdd_mul h₀.aestronglyMeasurable ⟨1,fun _ => hu _⟩
  have hp ε := cutoff_transfer hi (difference_meas hf.measurable) (angle_le b γ ε)
  rw [flux_eq,collision_test hi hm hu]
  simp_rw [fun ε => collision_test (hp ε) hm hu]
  exact angle_limit hb hj (h₀.mul (difference_meas hf.measurable))

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
