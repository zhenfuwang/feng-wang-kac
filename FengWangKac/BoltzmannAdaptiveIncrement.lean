import FengWangKac.BoltzmannAdaptivePower

/-! # A one-sided increment on intervals of truncated critical growth -/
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

theorem unit_pressure (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    pressure f r κ x ≤ r^(-κ) := by
  have h := integral_mono (cut_int hf hk hr x) (hf.integrable.const_mul (r^(-κ)))
    fun v => cut_inside hf hk hr (le_max_left _ _)
  rw [integral_const_mul,hf.mass,mul_one] at h
  exact h

theorem width (hν : 0 < ν₀) (κ r : ℝ) :
    ∃ Q : ℝ, 4096 ≤ Q ∧ Q^(-saving ν₀)*r^(-κ) ≤ 1 := by
  obtain ⟨Q,hQ,h⟩ := ((eventually_ge_atTop (4096:ℝ)).and
    ((tendsto_rpow_atTop (saving_pos hν)).eventually (eventually_ge_atTop (r^(-κ))))).exists
  have hp : 0 < Q := by linarith
  refine ⟨Q,hQ,?_⟩
  rw [Real.rpow_neg hp.le,inv_mul_le_iff₀ (by positivity),mul_one]
  exact h

theorem increment (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hν : ν₀ < 1) (hu : κ ≤ 3) (he : κ = -(γ+ν₀))
    (hs : 0 ≤ s) (ht : s ≤ T) (hm : ∀ t ∈ Icc s T, Growth (u t) κ K r)
    (hC : Slope n C) (hH : Tilt n H) (hn : 1 ≤ n)
    (hQ : 4096 ≤ Q) (hP : Q^(-saving ν₀)*r^(-κ) ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (y : Velocity) :
    evolution n (Q*r) r y u T ≤ evolution n (Q*r) r y u s +
      cost γ ν₀ κ G H C*K^2*r^κ/r^ν₀*(T-s) := by
  have ha := mul_pos (show 0 < Q by linarith) hr
  have hk : 0 < κ := by linarith [S.soft.2]
  apply CriticalBand.forward ht ((evolution_lip hl ha hr hn y).mono
    (show Icc s T ⊆ Ici 0 from fun _ h => hs.trans h.1))
  have hsub : Ioc s T ⊆ Ioi (0:ℝ) := fun _ h => hs.trans_lt h.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono
    (Measure.restrict_mono hsub le_rfl) (evolution_ae hl hb hν ha hr hn y)] with t h ht'
  obtain ⟨x,hx,hx'⟩ := ht'
  have hc := hm t (Ioc_subset_Icc_self h)
  have hq := (mul_le_mul_of_nonneg_left (unit_pressure hc.density hk hr x)
    (Real.rpow_nonneg (by linarith : 0 ≤ Q) (-saving ν₀))).trans hP
  have hz := shade_pos ha n x y
  have h₁ := motion hg ⟨hb.exponent.1,hν⟩ S.soft he hc hr hr' hu hQ hq hx hC hH
    (CapMass.test_int hl hb hν (hs.trans h.1.le) hr x)
  have h₂ := cost_pos S.soft hb.exponent.1 hg.size hC.size H κ
  rw [le_div_iff₀' (by positivity),hx',mul_left_comm]
  exact (mul_le_mul_of_nonneg_left h₁ hz.le).trans (mul_le_of_le_one_left
    (by positivity) (shade_le ha _ _ _))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
