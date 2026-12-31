import FengWangKac.BoltzmannHSEbhShrink

/-! # Closing the differential bound at every contact on a short scale -/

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

variable (H₀ : Setup u ν₀ (X+1) T)

theorem uniform_drift (hX : 1 ≤ X) (h : Powers ν₀ α δ) (hM : H₀.B ≤ M) :
    ∃ K ≥ (1:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ a ∈ Icc 0 T, Regular (u a) ν₀ (X+1) H₀.B (H₀.Q a) →
        Coarse (u a) X δ α M r → ∀ x, Top (rim X δ r) (smooth r) (u a) x →
        r^ν₀ * variation H₀.b H₀.γ (rim X δ r) (smooth r) (u a) x +
          H₀.drag K * watch X δ r (u a) ≤ H₀.drag K * (3*M*r^α/4) := by
  have hm := H₀.size.trans hM
  obtain ⟨K,hK,he⟩ := thresholds H₀ h (zero_lt_one.trans_le hm)
    (coefficient M α δ)
  refine ⟨K,hK,?_⟩
  filter_upwards [he,eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds
    (by norm_num : (0:ℝ) < 1))] with r hr hu
  obtain ⟨A,L,hs,hp⟩ := hr
  have hr := hs.positive
  intro a ha hf hc x hx
  have hZ := hc.cap hf.basic hX hr hu h.slack ⟨h.good.1,h.upper.le⟩ H₀.size hM
  have hC := zero_le_one.trans (coefficient_one hm h.good.1 h.slack)
  have hg := hc.growth hf.basic hX hr h.slack h.floor hm hx.inside
  have hd := smooth_drift H₀.angles H₀.angular H₀.identity
    (regular_rim hf hX hr hu h.slack) hZ hs H₀.reserve
    (floor_rim (H₀.lower a ha) hr hu h.slack) hx hg hC h.weight
    (H₀.path.difference_integrable ha.1)
  have hm' := hc.cone_bound hf.basic hX hr h.slack (by nlinarith : r ≤ 8*K*r) x
  rw [watch,hx.height_eq]
  refine hd.trans (le_trans ?_ hp)
  exact add_le_add_left (mul_le_mul_of_nonneg_left hm'
    (mul_nonneg (by norm_num) (H₀.echo_pos hK).le)) _

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
