import FengWangKac.BoltzmannHSEbaOscillation

/-! # Normalization of spatial cone averages -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}

def area (r : ℝ) := ∫ v, cone r v

def mean (r : ℝ) (f : Velocity → ℝ) (x : Velocity) := sample (cone r) f x / area r

def unitArea := (π*4/3)/16

theorem unitArea_pos : 0 < unitArea := by unfold unitArea; positivity

theorem cone_integrable (hr : 0 < r) : Integrable (cone r) := by
  have hi : IntegrableOn (cone r) (closedBall (0:Velocity) r) :=
    (probe_cone hr).cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0:Velocity) r)
  refine (hi.integrable_indicator measurableSet_closedBall).congr ?_
  refine ae_of_all _ fun v => ?_
  by_cases hv : v ∈ closedBall (0:Velocity) r
  · exact indicator_of_mem hv _
  rw [indicator_of_notMem hv]
  rw [mem_closedBall,dist_zero_right] at hv
  exact (cone_zero hr (le_of_not_ge hv)).symm

theorem area_lower (hr : 0 < r) : unitArea*r^3 ≤ area r := by
  have he : (∫ v in closedBall (0:Velocity) (r/2), (1:ℝ)/2) ≤ area r := by
    refine le_trans ?_ (setIntegral_le_integral (s := closedBall (0:Velocity) (r/2))
      (cone_integrable hr)
      (ae_of_all _ fun v => (cone_mem hr v).1))
    exact setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
      (cone_integrable hr).integrableOn measurableSet_closedBall fun v hv =>
      cone_lower hr (by rw [mem_closedBall,dist_zero_right] at hv; linarith)
  rw [setIntegral_const,smul_eq_mul,volume_velocity_ball _ (by positivity : 0 ≤ r/2)] at he
  exact le_trans (le_of_eq (by unfold unitArea; ring)) he

theorem area_pos (hr : 0 < r) : 0 < area r :=
  (mul_pos unitArea_pos (pow_pos hr _)).trans_le (area_lower hr)

theorem mean_nn (hf : Density f) (hr : 0 < r) (x : Velocity) : 0 ≤ mean r f x :=
  div_nonneg (sample_nn hf hr _) (area_pos hr).le

theorem mean_le (hf : Density f) (hr : 0 < r) (x : Velocity) :
    mean r f x ≤ 1 / area r :=
  div_le_div_of_nonneg_right ((le_abs_self _).trans
    (sample_unit hf (probe_cone hr) _)) (area_pos hr).le

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
