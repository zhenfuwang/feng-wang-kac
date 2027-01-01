import FengWangKac.BoltzmannArrivalRim

/-! # A vanishing coefficient in the contribution of relative speeds above the cone scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

theorem forward_rim (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*r^A → ∀ w,
      Expected volume (rimPower (2*γ+2) r (u t) w) ((ε*r^(-A))^2) := by
  have hh : Tendsto (fun L : ℝ => L^(-2*A)*Fisher.information f) atTop (𝓝 0) := by
    simpa only [zero_mul,neg_mul] using
      (tendsto_rpow_neg_atTop (show 0 < 2*A by positivity)).mul_const (Fisher.information f)
  obtain ⟨L,hL,h₁⟩ := ((eventually_gt_atTop 0).and
    (hh.eventually (gt_mem_nhds (show 0 < ε^2/2 by positivity)))).exists
  obtain ⟨d,hd,h⟩ := forward_mass hl hs ha he hH hL (show 0 < ε^2/2 by positivity)
  refine ⟨d,hd,fun r hr t ht hτ w => ?_⟩
  have hm := h r hr t ht hτ w
  have ht' := hs.trans ht
  refine (rim_bound (hl.density t ht') ((inverse_of_limit hl ht').potential w)
    ha he hr.1 hL hm).trans ?_
  rw [mul_pow,mul_comm (ε^2)]
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

def factor (b : Angular) (f : Velocity → ℝ) :=
  4 * (Fisher.information f + 1) * ClassicalUpgrade.moment b

theorem fine (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*r^A →
      FarTurns b γ (u t) (2*r) (factor b f * (ε*r^(-A))) := by
  obtain ⟨d,hd,h⟩ := forward_rim hl hs ha he hH hε
  refine ⟨d,hd,fun r hr t ht hτ w => ?_⟩
  let L := ε*r^(-A)
  have h₀ := hr.1
  have hL : 0 < L := by unfold L; positivity
  refine ⟨fun y => 4*(Fisher.information f + 1)*L*y,⟨S.base.first.const_mul _,?_⟩,?_⟩
  · rw [integral_const_mul,factor,ClassicalUpgrade.moment]
    exact le_of_eq (by unfold L; ring)
  filter_upwards [angleMeasure_range S.base.folded] with y hy
  have hp := h r hr t ht hτ w
  have hp' : Expected volume (rimPower (2*γ+2) (2*r/2) (u t) w) (L^2) := by
    rwa [show 2*r/2 = r by ring]
  refine (rimBend_limit hl (hs.trans ht) hp' (by positivity) hy hL).trans (le_of_eq ?_)
  field_simp

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
