import FengWangKac.BoltzmannHSEbiForward

/-! # Uniform local Morrey bounds to the right of almost every time -/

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

theorem future_setup (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 1 ≤ X) (ht : 0 ≤ t) :
    ∃ T > t, Nonempty (Setup u ν₀ X T) := by
  have he : Ioc t (t+1) ⊆ Ioi 0 := fun _ ha => ht.trans_lt ha.1
  have hm : volume (Ioc t (t+1)) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  obtain ⟨T,hT,hh⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_mono (Measure.restrict_mono he (le_refl volume)) (setup hl hb hu hγ hX))
  exact ⟨T,hT.1,hh⟩

theorem growth_right (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hc : LocalBound (u t) (X+3) C) (ha : α ∈ Ioo (0:ℝ) 3) :
    ∃ M ≥ (1:ℝ), ∃ τ > t, UniformGrowth u X α M t τ := by
  have hx : 1 ≤ X+1 := by linarith
  obtain ⟨T,hT,⟨H₀⟩⟩ := future_setup hl hb hu hγ (by linarith : 1 ≤ X+1+1) ht
  rw [show X+3 = X+1+2 by ring] at hc
  obtain ⟨M,hM,τ,hτ,hh⟩ := growth_forward H₀ hx ha hC ht hT hc
  rw [add_sub_cancel_right] at hh
  exact ⟨M,hM,τ,hτ.1,hh⟩

theorem growth_right_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∀ X ≥ (0:ℝ), ∀ α ∈ Ioo (0:ℝ) 3,
      ∃ M ≥ (1:ℝ), ∃ τ > t, UniformGrowth u X α M t τ := by
  filter_upwards [endpoint hl hb hu hγ,ae_restrict_mem measurableSet_Ioi] with t he ht
  intro X hx α ha
  obtain ⟨g,hg,_,hh⟩ := he
  obtain ⟨C,hC,hg'⟩ := hh (X+3) (by linarith)
  refine growth_right hl hb hu hγ hx (mem_Ioi.mp ht).le (zero_le_one.trans hC) ?_ ha
  filter_upwards [hg] with v hv
  exact fun he => hv ▸ (hg'.1 v he).2

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
