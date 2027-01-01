import FengWangKac.BoltzmannAdaptiveIncrement

/-! # Short temporal windows of superlevel excess -/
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
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

/-- Total excess on the terminal interval and absence of concentration on short
subintervals. The second condition only needs to hold on a sequence of widths. -/
structure Averages (u : ℝ → Velocity → ℝ) (κ ν₀ T X r₀ : ℝ) : Prop where
  radius : 0 < r₀
  pos : 0 < X
  total : ∀ r ∈ Ioc 0 r₀, ∀ s t : ℝ, T-r^ν₀ ≤ s → s ≤ t → t ≤ T →
    (∫ z in Ioc s t, Superlevel.tail (r^(κ-3)) (u z)) ≤ X*r^ν₀*r^κ
  short : ∀ δ > (0:ℝ), ∃ ρ ∈ Ioc (0:ℝ) δ, ∀ r ∈ Ioc 0 r₀, ∀ t : ℝ,
    T-r^ν₀ ≤ t-ρ*r^ν₀ → t ≤ T →
      (∫ z in Ioc (t-ρ*r^ν₀) t, Superlevel.tail (r^(κ-3)) (u z)) ≤ δ*r^ν₀*r^κ

theorem excess_int (hl : S.Limit φ u) (hs : 0 ≤ s) (hM : 0 < M) (t : ℝ) :
    IntegrableOn (fun z => Superlevel.tail M (u z)) (Ioc s t) :=
  ((Superlevel.continuity hl hs hM (continuousOn_const (c := M) (s := Icc s t))
    (fun _ _ => le_rfl)).integrableOn_Icc).mono_set Ioc_subset_Icc_self

theorem low (hl : S.Limit φ u) (hs : 0 ≤ s) (hst : s < t) (hM : 0 < M)
    (h : (∫ z in Ioc s t, Superlevel.tail M (u z)) ≤ X)
    (hX : X < B*(t-s)) :
    ∃ z ∈ Icc s t, Superlevel.tail M (u z) ≤ B := by
  by_contra! hn
  have h₁ := integral_mono_ae (integrableOn_const (C := B) measure_Ioc_lt_top.ne)
    (excess_int hl hs hM t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact (hn z (Ioc_subset_Icc_self hz)).le)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le hst.le,mul_comm] at h₁
  exact (h₁.trans h).not_gt hX

theorem small_sample (hf : Density f) (hr : 0 < r) (hK : π*4/3 ≤ K/4)
    (he : Superlevel.tail (r^(κ-3)) f ≤ K/4*r^κ) (x : Velocity) :
    sample (CapMass.cap r) f x ≤ K/2*r^κ := by
  refine (CapMass.sample_ball hf hr x).trans ((BalanceTail.ball hf
    (show 0 < r^(κ-3) by positivity) hr x).trans ?_)
  have hh : r^3 * r^(κ-3) = r^κ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    push_cast
    ring_nf
  rw [mul_assoc _ (r^3),hh]
  linarith only [he,mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hr.le κ)]

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
