import FengWangKac.BoltzmannHSEbjSigned

/-! # Combining the local growth interval and global endpoint data -/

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

structure Patch (u : ℝ → Velocity → ℝ) (ν₀ X α t τ : ℝ) where
  T : ℝ
  base : Setup u ν₀ X T
  M : ℝ
  big : base.B ≤ M
  start : 0 ≤ t
  finish : τ ≤ T
  broad : 2+ν₀ < α
  upper : α < 3
  growth : UniformGrowth u (X+1) α M t τ

theorem UniformGrowth.enlarge (hg : UniformGrowth u X α M t τ) (h : M ≤ N) :
    UniformGrowth u X α N t τ := by
  intro a ha x hx R hr he
  exact (hg _ ha _ hx _ hr he).trans (mul_le_mul_of_nonneg_right h (by positivity))

theorem patch_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 1 ≤ X)
    (ha : 2+ν₀ < α) (ha' : α < 3) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ τ > t, Nonempty (Patch u ν₀ X α t τ) := by
  filter_upwards [growth_right_ae hl hb hu hγ,ae_restrict_mem measurableSet_Ioi] with t hg ht
  have hp := mem_Ioi.mp ht
  obtain ⟨M,_,τ,hτ,hh⟩ := hg (X+1) (by linarith) α ⟨by linarith [hb.exponent.1],ha'⟩
  obtain ⟨T,hT,⟨H₀⟩⟩ := future_setup hl hb hu hγ hX (hp.trans hτ).le
  exact ⟨τ,hτ,⟨⟨T,H₀,max M H₀.B,le_max_right _ _,hp.le,hT.le,ha,ha',
    hh.enlarge (le_max_left _ _)⟩⟩⟩

namespace Patch
variable (H₀ : Patch u ν₀ X α t τ)

theorem size : 1 ≤ H₀.M := H₀.base.size.trans H₀.big

include H₀ in
theorem exponent : 0 < α := by linarith [H₀.broad,H₀.base.power_pos]

include H₀ in
theorem density (ha : a ∈ Icc t τ) : Density (u a) :=
  H₀.base.path.density _ (H₀.start.trans ha.1)

theorem bound (ha : a ∈ Icc t τ) (hr : 0 < r) (he : r ≤ R) :
    mass X u r a ≤ H₀.M * R^α := by
  have hf := H₀.density ha
  obtain ⟨x,hx⟩ := exists_top hf (probe_cone hr) H₀.base.high
  rw [mass,maximum,hx.height_eq,tapered]
  refine (mul_le_of_le_one_left (sample_nn hf hr _) (gate_le _ _)).trans ?_
  refine (cone_under hf hr x).trans ?_
  have hg := H₀.growth a ha x (by linarith [hx.inside]) r hr hr.le
  exact hg.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le he H₀.exponent.le)
    (zero_le_one.trans H₀.size))

theorem cap (ha : a ∈ Icc t τ) (hr : 0 < r) (hu : r ≤ 1) (he : r ≤ R) :
    Cap (u a) X r H₀.base.B (H₀.M * R^α) :=
  cap_of_height (H₀.density ha) hr H₀.base.high (H₀.bound ha hr he)
    (reserve_power' H₀.base.size hr hu ⟨H₀.exponent,H₀.upper.le⟩ H₀.big he)

end Patch

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
