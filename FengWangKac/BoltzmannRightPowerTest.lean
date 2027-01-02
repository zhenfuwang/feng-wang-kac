import FengWangKac.BoltzmannRightPowerPotential
import FengWangKac.BoltzmannRightCostBounded

/-! # Endpoint potential tests with subpolynomial growth on punctured intervals -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightPower
open RightEnd
variable {b₁ b₂ R₁ R₂ K₂ : ℝ}
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

def Test (u : ℝ → Velocity → ℝ) (s α q : ℝ) :=
  ∃ τ > (0:ℝ), ∃ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) ∧ IntegrableOn Z (Ioc s (s+τ)) ∧
    Physical u s τ α Z ∧ ∀ p > (0:ℝ), ∀ c > (0:ℝ),
      ∃ᶠ n : ℕ in atTop, integral s τ q n Z ≤ c*(n:ℝ)^p

theorem Test.of_integrable (hτ : 0 < τ) (hz : ∀ t, 0 ≤ Z₁ t)
    (hi : IntegrableOn Z₁ (Ioc s (s+τ))) (hh : Physical u s τ α Z₁)
    (hd : IntegrableOn (fun t => Z₁ t*(t-s)^(-q)) (Ioc s (s+τ))) :
    Test u s α q := by
  refine ⟨τ,hτ,Z₁,hz,hi,hh,fun p hp c hc => ?_⟩
  have ht := ((tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  apply Eventually.frequently
  filter_upwards [ht.eventually (eventually_ge_atTop
    (∫ t in Ioc s (s+τ), Z₁ t*(t-s)^(-q)))] with n hn
  refine le_trans (setIntegral_mono_set hd ?_
    (Ioc_subset_Ioc_left (le_add_of_nonneg_right (radius_pos n).le)).eventuallyLE) hn
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  exact mul_nonneg (hz _) (Real.rpow_nonneg (sub_nonneg.mpr ht'.1.le) _)

theorem kernel_int (s : ℝ) (hτ : 0 < τ) (hq : q < 1) :
    IntegrableOn (fun t => (t-s)^(-q)) (Ioc s (s+τ)) := by
  have hi : IntegrableOn (fun t : ℝ => t^(-q)) (Ioc 0 τ) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegral.integrableOn_Ioo_rpow_iff hτ).mpr (by linarith)
  have hh := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mpr hi).comp_sub_right s
  rw [zero_add,add_comm τ s] at hh
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (le_add_of_nonneg_right hτ.le)).mp hh

theorem regular_test (hl : S.Limit φ u) (hs : 0 < s) (h : LocallyBounded u s)
    (hδ : δ ∈ Ioo (0:ℝ) 1) (hq : q < 1) : Test u s (2+δ) q := by
  obtain ⟨d,hd,M,hM,hh⟩ := h
  let B := CapMass.budget (max 1 (π*4/3*M)) 3 (2+δ)
  have hB : 0 < B := CapMass.budget_pos (le_max_left _ _) (by linarith [hδ.2])
  refine Test.of_integrable (half_pos hd) (fun _ => hB.le)
    (integrableOn_const measure_Ioc_lt_top.ne) ?_ ((kernel_int s (half_pos hd) hq).const_mul B)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' : t ∈ Metric.ball s d := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr ht.1)]
    linarith only [hd,ht.2]
  exact RightCost.bounded_slice (hl.density t (hs.trans ht.1).le) (hh t ht') hM.le hδ

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
