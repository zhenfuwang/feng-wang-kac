import FengWangKac.BoltzmannHSEazLow

/-! # Strict improvement for spatial differences of cone integrals -/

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


namespace Layout
variable (Δ : Layout ν₀)

theorem gained_power (hr : 0 < r) (hu : r ≤ 1) (hM : 0 ≤ M)
    (hC : C ≤ r^(15*Δ.δ/4)) (hD : D ≤ r^(3+Δ.δ/4)) :
    C*(M*(Δ.coarseRadius r)^Δ.α) + D ≤ (M+1)*r^(3+Δ.δ/4) := by
  have he := Real.rpow_le_rpow_of_exponent_ge hr hu Δ.yield
  have hh := mul_le_mul_of_nonneg_right hC
    (show 0 ≤ M*(Δ.coarseRadius r)^Δ.α by unfold coarseRadius; positivity)
  rw [Real.rpow_add hr,Real.rpow_mul hr.le] at he
  unfold coarseRadius at hh ⊢
  linarith only [hh,hD,mul_le_mul_of_nonneg_left he hM]

theorem signed (H₀ : Setup u ν₀ X t) (hm : H₀.B ≤ M)
    (hg : Growth u X ν₀ Δ.α t M) (hS : Spatial u X ν₀ Δ.α t N) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ h : Velocity, ‖h‖ ≤ r →
      maximum X (gap r h) u t ≤ (M+1)*r^(3+Δ.δ/4) := by
  filter_upwards [Δ.budget H₀ hS,Δ.window_growth H₀ hg,Δ.separated,Δ.enlarged,
    (Δ.residual_low H₀ N).unit,(Δ.levy_low H₀).unit,
    eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds zero_lt_one)]
    with r hw hh hs he hC hD hu
  have hr := hs.positive
  have hK := hs.band
  have hη : 0 < Δ.inner r := by unfold inner; positivity
  have hz := reserve_power' H₀.size hr hu ⟨Δ.gain.1,Δ.gain.2.le⟩ hm
    ((show r ≤ 8*Δ.band r*r by nlinarith).trans he)
  have hp := hw.scale
  intro h hd
  exact (H₀.contact hs (Kind.double h hd) hη hw hz hh
    ⟨sub_le_self _ (by positivity),le_rfl⟩).trans
    (Δ.gained_power hr hu (zero_le_one.trans (H₀.size.trans hm)) hC hD)

theorem difference_bound (H₀ : Setup u ν₀ X t) (H₁ : Setup u ν₀ (X+1) t) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∀ r ∈ Ioc 0 R, ∀ h : Velocity, ‖h‖ ≤ r →
      maximum X (gap r h) u t ≤ C*r^(3+Δ.δ/4) := by
  obtain ⟨M,hM,hg⟩ := H₀.growth Δ.gain H₀.B
  obtain ⟨N,_,hS⟩ := H₁.spatial Δ.gain
  obtain ⟨R,hR,hR'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (Δ.signed H₀ hM hg hS)
  exact ⟨M+1,by linarith [H₀.size],R,hR,fun _ hr => hR' hr⟩

end Layout
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
