import FengWangKac.BoltzmannHSEccSignal

/-! # Uniform spatial oscillation of the flux at almost every time of a Hölder patch -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow
theorem oscillation_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hd : δ ∈ Ioc ν₀ (1/2))
    (hp : Parabolic u (X+5) δ C t τ) :
    ∃ N ≥ (0:ℝ), ∀ᵐ a ∂volume.restrict (Ioo t τ),
      Oscillation (flux b γ (u a)) X N radius (δ-ν₀) := by
  obtain ⟨B,hB,P,hP,hi,he⟩ := regular_data hl hb hu (by linarith : 1 ≤ X+1)
  obtain ⟨κ,hκ,hF⟩ := floor_on hl (X+1) hτ
  obtain ⟨G,hG⟩ := charges hb (by linarith)
  let M := max B (max C (1+Fisher.information f))
  have h₀ : B ≤ M := le_max_left _ _
  have h₁ : C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 1+Fisher.information f ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨N,hN,h₃⟩ := total_order ⟨hb.exponent.1,hu⟩ hd.2 G D B M κ 4 64
  refine ⟨N,hN,?_⟩
  have hm := Measure.restrict_mono (show Ioo t τ ⊆ Ioi 0 from fun _ h => ht.trans_lt h.1)
    (le_refl (volume : Measure ℝ))
  filter_upwards [ae_mono hm he,ae_restrict_mem measurableSet_Ioo] with a ha hw
  have h₄ := ht.trans hw.1.le
  rw [show X+5 = X+1+4 by ring] at hp
  have hf : Stock (u a) ν₀ (X+1) B (P a) M δ :=
    ⟨ha,h₀,⟨hb.exponent.1.trans hd.1,hd.2⟩,
      control_of_parabolic hp h₁ (zero_le_one.trans (hB.trans h₀)) (Ioo_subset_Icc_self hw),
      fun z => (translation_limit hl h₄ z).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))⟩
  exact oscillation hf hb hG hγ hd.1 hκ (hF _ ⟨h₄,hw.2.le⟩) (hl.difference_integrable h₄) h₃

end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
