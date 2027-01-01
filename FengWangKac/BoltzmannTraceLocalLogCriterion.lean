import FengWangKac.BoltzmannTraceLocalLog

/-! # A pressure-only logarithmic criterion at every positive time -/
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

theorem sufficient (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T)
    (h : Slow (u T) κ (logPower p₀)) :
    CriticalTrace.Trade (u T) κ p₀.n p₀.m := by
  intro ε hε
  have h₁ := (parameter_limit p₀).eventually (log_level p₀ hl hb he hk ht)
  have h₂ := (parameter_limit p₀).eventually
    (lift hl hb hk he ht p₀.margin p₀.positive p₀.slack hε)
  have h₃ := (parameter_limit p₀).eventually
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one))
  have h₄ := log_limit.eventually (eventually_gt_atTop 0)
  unfold Slow at h
  obtain ⟨r,hB,hr,hz,ha,hh,ht'⟩ := (h.and_eventually
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4))).and
      (h₄.and (h₃.and (h₁.and h₂))))).exists
  obtain ⟨h₅,h₆⟩ := parameter_eq p₀ hz
  rw [← h₆] at hB
  obtain ⟨a,ha',hb',hc⟩ := ht' (hh r hr h₅.le hB)
  have hd : 1 ≤ (parameter p₀ r)^(-p₀.μ) := (Real.rpow_zero _).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 (neg_nonpos.mpr p₀.margin.positive.le))
  exact ⟨a,ha',_,hd,hb',hc⟩

theorem bounded_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    InteriorTrace.Bounded (u T) κ ↔ LocallyBounded u T := by
  constructor
  · intro h
    obtain ⟨p⟩ := plan (show κ ∈ Ico (2:ℝ) 3 from
      ⟨hk,by linarith [S.soft.1,hb.exponent.1]⟩)
      (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hb.exponent.1,by linarith [S.soft.1]⟩)
    exact (Superlevel.regular_def ht).mp
      ((Superlevel.trade_at hl hb he hk ht p.exponents).mp
        (sufficient p hl hb he hk ht (Bounded.slow h (logPower_pos p))))
  intro h
  obtain ⟨j,hj,K,hK⟩ := (Superlevel.regular_power_iff hl hb he hk ht).mp h
  exact test_bounded (test_of_power hl ht.le hK (by linarith) hj 1)
    (hl.density _ ht.le) (by linarith)

theorem slow_at (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    Slow (u T) κ (logPower p₀) ↔ LocallyBounded u T := by
  exact ⟨fun h => (Superlevel.regular_def ht).mp
    ((Superlevel.trade_at hl hb he hk ht p₀.exponents).mp (sufficient p₀ hl hb he hk ht h)),
    fun h => Bounded.slow ((bounded_at hl hb he hk ht).mpr h) (logPower_pos p₀)⟩

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
