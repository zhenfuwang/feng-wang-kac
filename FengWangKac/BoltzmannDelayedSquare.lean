import FengWangKac.BoltzmannDelayedVariable

/-! # Small truncated square potentials on forward time intervals -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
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
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

open GradientChaos

theorem charge_square (hf : Density f) (hr : 0 < ρ)
    (hp : Expected volume (rimPower (2*γ+2) ρ f w) (K^2))
    (hm : Morrey.mass w ρ f ≤ ε^2*ρ^2) (he : γ+2 = -A) (hk : K = ε*ρ^(-A)) :
    Expected volume (fun v => GradientChaos.regularWeight γ ρ (w-v)^2 * f v) (2*K^2) := by
  have hl : Expected volume (Morrey.localPart w ρ f) (ε^2*ρ^2) :=
    ⟨hf.integrable.indicator measurableSet_closedBall,hm⟩
  have h₁ := (expectedReflection hp w).add (hl.scale (sq_nonneg (ρ^(γ+1))))
  refine (h₁.mono (P := fun v => GradientChaos.regularWeight γ ρ (w-v)^2 * f v) (((GradientChaos.continuous_weight γ hr).measurable.comp
    (measurable_const.sub measurable_id) |>.pow_const (2:ℕ)).mul hf.measurable)
    (fun v => mul_nonneg (sq_nonneg _) (hf.nonneg v)) ?_).trans ?_
  swap
  · rw [hk,show γ+1 = -A+(-1) by linarith,Real.rpow_add hr,
      Real.rpow_neg hr.le 1,Real.rpow_one]
    field_simp
    exact le_of_eq (by ring)
  intro v
  rw [rimPower,potential,sub_sub_cancel,rim]
  dsimp only
  unfold GradientChaos.regularWeight
  split
  · rename_i hh
    rw [max_eq_right hh,show 2*γ+2 = (γ+1)*2 by ring,
      Real.rpow_mul (norm_nonneg _),Real.rpow_two]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (indicator_nonneg (fun v _ => hf.nonneg v) _))
  rename_i hh
  have h := le_of_not_ge hh
  have hv : v ∈ Metric.closedBall w ρ := by rwa [Metric.mem_closedBall,dist_comm,dist_eq_norm]
  rw [max_eq_left h,Morrey.localPart,indicator_of_mem hv,zero_add]

theorem small_square (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ ρ ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*ρ^A → ∀ w,
      Expected volume (fun v => GradientChaos.regularWeight γ ρ (w-v)^2 * u t v)
        (2*(ε*ρ^(-A))^2) := by
  obtain ⟨d₁,h₁,hp⟩ := Arrival.forward_rim hl hs ha he hH hε
  obtain ⟨d₂,h₂,hm⟩ := Arrival.forward_mass hl hs ha he hH one_pos (sq_pos_of_pos hε)
  refine ⟨min d₁ d₂,lt_min h₁ h₂,fun ρ hr t ht hτ w => ?_⟩
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hr.2
  exact charge_square (hl.density t (hs.trans ht)) hr.1 (hp ρ ⟨hr.1,h₃⟩ t ht hτ w)
    (ε := ε) (by simpa only [one_mul] using hm ρ ⟨hr.1,h₄⟩ t ht hτ w) he rfl

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
