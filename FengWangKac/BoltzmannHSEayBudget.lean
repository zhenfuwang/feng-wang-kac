import FengWangKac.BoltzmannHSEayWindows

/-! # Pointwise local control supplies the varying pressure budget -/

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

theorem span_second (H₀ : Setup u ν₀ X t) (hg : Spatial u X ν₀ Δ.α t M)
    (hr : 0 < r) (hs : Separation (Δ.band r) (Δ.split r) (Δ.range r) r)
    (ha : 0 ≤ t-2*Δ.wait r*r^ν₀)
    (he : 2*Δ.wait r*r^ν₀ ≤ (Δ.range r*r)^ν₀) :
    (∫ a in Ioc (t-2*Δ.wait r*r^ν₀) t, envelope X (2+ν₀) (Δ.range r*r) (u a)) ≤
      Δ.bound M r * (2*Δ.wait r*r^ν₀) := by
  have hp : 0 < Δ.wait r := by unfold wait; positivity
  have ht : t-2*Δ.wait r*r^ν₀ ≤ t := sub_le_self _ (by positivity)
  have hI := Ioc_subset_Ioc ha (le_refl t)
  have hi := (H₀.env_int hs.long hr).mono_set hI
  calc
    _ ≤ ∫ _ in Ioc (t-2*Δ.wait r*r^ν₀) t, Δ.bound M r := by
      refine integral_mono_ae hi (integrableOn_const measure_Ioc_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a haa
      rw [Δ.bound_eq hr]
      exact hg.normalized (zero_le_one.trans H₀.high)
        (mul_pos (zero_lt_one.trans_le hs.long) hr)
        (Ioc_subset_Icc_self (hI haa)) ((sub_le_sub_left he t).trans haa.1.le) _
    _ = _ := by
      rw [setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le ht,sub_sub_cancel,mul_comm]

theorem budget (H₀ : Setup u ν₀ X t) (hg : Spatial u X ν₀ Δ.α t M) :
    ∀ᶠ r in 𝓝[>] (0:ℝ),
      H₀.Budget (Δ.range r) r (Δ.wait r) (Δ.bound M r) := by
  filter_upwards [Δ.span_small H₀.time,Δ.span_first H₀,Δ.span_fit,Δ.separated]
    with r ha hq he hs
  have hr := hs.positive
  exact ⟨by unfold wait; positivity,ha,hq,Δ.span_second H₀ hg hr hs ha he.2⟩

theorem window_growth (H₀ : Setup u ν₀ X t) (hg : Growth u X ν₀ Δ.α t M) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ∈ Icc (t-2*Δ.wait r*r^ν₀) t,
      mass X u (8*Δ.band r*r) a ≤ M*(Δ.coarseRadius r)^Δ.α := by
  filter_upwards [Δ.span_small H₀.time,Δ.span_fit,Δ.enlarged,Δ.separated] with r ha he hu hs
  intro a haa
  have ht := ha.trans haa.1
  have hp : 0 < 8*Δ.band r*r := by
    have hK := hs.band
    have hr := hs.positive
    positivity
  refine (height_mono (H₀.path.density a ht) hp hu H₀.high le_rfl).trans ?_
  exact hg _ (hp.trans_le hu) a ⟨ht,haa.2⟩ ((sub_le_sub_left he.1 t).trans haa.1)

end Layout
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
