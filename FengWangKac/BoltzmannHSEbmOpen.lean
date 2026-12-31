import FengWangKac.BoltzmannHSEbmEstimate

/-! # An open set of full temporal measure on every compact velocity ball -/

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


namespace Interior

theorem ae_of_right (V : Set ℝ)
    (he : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ τ > t, Ioo t τ ⊆ V) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ∈ V := by
  let E := Vᶜ
  have hh : ∀ᵐ t : ℝ ∂volume, t ∉ {x ∈ E | 𝓝[E ∩ Ioi x] x = ⊥} := by
    rw [ae_iff]
    simpa only [not_not] using (countable_setOf_isolated_right_within (s := E)).measure_zero
      (volume : Measure ℝ)
  filter_upwards [he,ae_restrict_of_ae hh] with t ht hn
  obtain ⟨τ,hτ,hi⟩ := ht
  by_contra! hv
  apply hn
  refine ⟨hv,empty_mem_iff_bot.mp ?_⟩
  have h₁ : Iio τ ∈ 𝓝[E ∩ Ioi t] t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hτ)
  refine mem_of_superset (inter_mem h₁ self_mem_nhdsWithin) ?_
  intro x hx
  exact (hx.2.1 (hi ⟨hx.2.2,hx.1⟩)).elim

theorem regular_right (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) (Δ : Layout ν₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ τ > t, Ioo t τ ⊆ RegularTimes u X (Δ.δ/4) := by
  have ha := (orders_fit hb.exponent.1 hu Δ).1
  filter_upwards [patch_ae hl hb hu hγ (by linarith : 1 ≤ X+2+1) ha Δ.gain.2]
    with t ht
  obtain ⟨τ,hτ,⟨H₀⟩⟩ := ht
  refine ⟨τ,hτ,fun a ha => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_between ha.1
  obtain ⟨C,hC,R,hR,hf⟩ := flat_uniform Δ H₀ hs
  have hp := H₀.start.trans hs.le
  exact ⟨s,τ,hp,⟨hs',ha.2⟩,parabolic hl hp hC.le hR
    (div_pos Δ.positive (by norm_num)) hf⟩

theorem regular_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), t ∈ RegularTimes u X (ν₀^2/4000000) := by
  let Δ := layout hb.exponent.1 hu
  have hd : Δ.δ/4 = ν₀^2/4000000 := by
    change ν₀^2/10^6/4 = _
    ring
  rw [← hd]
  exact ae_of_right _ (regular_right hl hb hu hγ hX Δ)

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
