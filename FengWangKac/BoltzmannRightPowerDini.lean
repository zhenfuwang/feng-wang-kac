import FengWangKac.BoltzmannRightPowerNecessary

/-! # Divergence on every punctured right neighborhood with a specified mass exponent -/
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

theorem integral_int (n : ℕ) (hq : 0 ≤ q) (hi : IntegrableOn Z₁ (Ioc s (s+d))) :
    IntegrableOn (fun t => Z₁ t*(t-s)^(-q)) (Ioc (s+MassTime.radius n) (s+d)) := by
  have hr := radius_pos n
  have hsub : Ioc (s+MassTime.radius n) (s+d) ⊆ Ioc s (s+d) :=
    Ioc_subset_Ioc_left (le_add_of_nonneg_right hr.le)
  refine ((weighted_int hr hq hi).mono_set hsub).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [weighted,max_eq_right (show MassTime.radius n ≤ t-s by linarith only [ht.1])]

theorem integral_mono (n : ℕ) (hq : 0 ≤ q) (hz : ∀ t, 0 ≤ Z₁ t)
    (hi : IntegrableOn Z₁ (Ioc s (s+τ))) (hd : d ≤ τ) :
    integral s d q n Z₁ ≤ integral s τ q n Z₁ := by
  apply setIntegral_mono_set (integral_int n hq hi) _
    (Ioc_subset_Ioc_right (add_le_add_left hd _)).eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mul_nonneg (hz _) (Real.rpow_nonneg
    (by linarith only [ht.1,radius_pos n] : 0 ≤ t-s) _)

theorem divergence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hq : q ∈ Ioc (0:ℝ) 1) :
    ∃ p > (0:ℝ), ∀ τ > (0:ℝ), ∃ c > (0:ℝ), ∀ s > (0:ℝ), ¬ LocallyBounded u s →
      ∀ᶠ n : ℕ in atTop, ∀ Z : ℝ → ℝ, (∀ t, 0 ≤ Z t) → IntegrableOn Z (Ioc s (s+τ)) →
        Mass u s τ (κ+ν₀-ν₀*q) Z → c*(n:ℝ)^p < integral s τ q n Z := by
  obtain ⟨p,hp,h⟩ := necessary hl hb he hk hq
  refine ⟨p,hp,fun τ hτ => ?_⟩
  obtain ⟨d,hd,c,hc,hn⟩ := h τ hτ
  refine ⟨c,hc,fun s hs hh => ?_⟩
  have hsub : Ioc s (s+d) ⊆ Ioc s (s+τ) := Ioc_subset_Ioc_right (add_le_add_left hd.2 _)
  filter_upwards [hn s hs hh] with n he'
  intro Z hz hi hm
  exact (he' Z hz (hi.mono_set hsub) (ae_mono (Measure.restrict_mono hsub le_rfl) hm)).trans_le
    (integral_mono n hq.1.le hz hi hd.2)

end RightPower
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
