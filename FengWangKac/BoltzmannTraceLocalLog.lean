import FengWangKac.BoltzmannTraceLocalLogLevel

/-! # Testing the critical pressure on a sequence of radii approaching zero -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

variable (p₀ : Plan κ ν₀)

/-- The allowed logarithmic power is fixed before the solution and time are chosen. -/
def logPower (p₀ : Plan κ ν₀) := p₀.μ / depth p₀

theorem logPower_pos : 0 < logPower p₀ :=
  div_pos p₀.margin.positive (zero_lt_one.trans (depth_gt p₀))

def Slow (f : Velocity → ℝ) (κ α : ℝ) :=
  ∃ᶠ r in 𝓝[>] (0:ℝ), Budget f r κ ((-Real.log r)^α)

theorem log_limit : Tendsto (fun r => -Real.log r) (𝓝[>] (0:ℝ)) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

theorem Bounded.slow (h : InteriorTrace.Bounded f κ) (hα : 0 < α) : Slow f κ α := by
  obtain ⟨B,_,hb⟩ := h
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,
    ((tendsto_rpow_atTop hα).comp log_limit).eventually (eventually_ge_atTop B)] with r hr hh
  exact fun x => (hb _ (mem_Ioi.mp hr) x).trans hh

def parameter (p₀ : Plan κ ν₀) (r : ℝ) :=
  (-Real.log r)^(-(depth p₀)⁻¹)

theorem parameter_limit : Tendsto (parameter p₀) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  have hd := zero_lt_one.trans (depth_gt p₀)
  refine tendsto_nhdsWithin_iff.mpr ⟨(tendsto_rpow_neg_atTop (inv_pos.mpr hd)).comp log_limit,?_⟩
  filter_upwards [log_limit.eventually (eventually_gt_atTop 0)] with r hr
  exact Real.rpow_pos_of_pos hr _

theorem parameter_eq (hr : 0 < -Real.log r) :
    (parameter p₀ r)^(-depth p₀) = -Real.log r ∧
    (parameter p₀ r)^(-p₀.μ) = (-Real.log r)^(logPower p₀) := by
  have hd := zero_lt_one.trans (depth_gt p₀)
  unfold parameter logPower
  rw [← Real.rpow_mul hr.le,← Real.rpow_mul hr.le,neg_mul_neg,neg_mul_neg,
    inv_mul_cancel₀ hd.ne',Real.rpow_one,inv_mul_eq_div]
  exact ⟨rfl,rfl⟩

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
