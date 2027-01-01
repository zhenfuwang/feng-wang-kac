import FengWangKac.BoltzmannFullRangeConvergence
import FengWangKac.BoltzmannTailRegularityRelaxation

/-! # Strong relaxation to the Maxwellian in every weighted spatial seminorm -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Smoothing
namespace FullRange
open Viscosity.ApproximationHeight
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {κ Λ : ℝ} {E J₀ : Set ℝ}

/-- Convergence in all polynomially weighted finite-difference estimates. -/
def Approaches (u : ℝ → Velocity → ℝ) (f : Velocity → ℝ) :=
  ∀ k d, ∀ ε > (0:ℝ), ∀ᶠ t in atTop, Shape k d ε (u t-f)

theorem Approaches.jets (h : Approaches u f) (k d : ℕ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, Jet k d (u t-f) ε :=
  (h k (d+1) ε hε).mono (fun _ ht => ht.jet)

theorem upgrade (hu : Uniform (Ici T) u) (he : TendstoUniformly u f atTop) :
    Approaches u f := by
  have ht (xs : List Velocity) (v : Velocity) :
      Tendsto (fun t => HigherOrder.branch xs (u t) v) atTop (𝓝 (HigherOrder.branch xs f v)) := by
    induction xs generalizing v with
    | nil => exact he.tendsto_at v
    | cons x xs ih => exact (ih (v+x)).sub (ih v)
  intro k d ε hε
  obtain ⟨M,hM,hm⟩ := hu (2*k) (d+1)
  have hf : Shape (2*k) (d+1) M f := fun xs hw hn v =>
    le_of_tendsto (ht xs v).abs ((eventually_ge_atTop T).mono fun t h => hm t h hw hn v)
  obtain ⟨δ,hδ,hd⟩ := weighted_control (add_nonneg hM hM) hε k d
  filter_upwards [eventually_ge_atTop T,Metric.tendstoUniformly_iff.mp he δ hδ] with t h₁ h₂
  refine hd (fun v => ?_) (shape_sub (hm t h₁) hf)
  simpa only [Pi.sub_apply,Real.dist_eq,abs_sub_comm] using (h₂ v).le

theorem thermal (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) :
    Approaches (version S φ) (equilibriumDensity f) := by
  obtain ⟨T,hT,_,hu,_⟩ := half_line h hb hc
  obtain ⟨_,_,_,_,_,_,_,he,_⟩ := TailRegularity.uniform_relaxation (version_limit h) hb hc
  obtain ⟨M,_,hm⟩ := hu 0 1
  refine upgrade hu (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_)
  filter_upwards [eventually_ge_atTop T,Metric.tendstoUniformly_iff.mp he ε hε] with t ht hh v
  have hf := (version_density h (by linarith : 0 ≤ t)).integrable
  have hv : Spatial.field (version S φ) t v = version S φ t v :=
    LocalMass.Interior.Bootstrap.Flow.Raw.continuous_value hf (hm t ht).continuous.continuousAt
  exact hv ▸ hh v

end FullRange
end FengWangKac.Boltzmann.Continuation.Partial.Smoothing
