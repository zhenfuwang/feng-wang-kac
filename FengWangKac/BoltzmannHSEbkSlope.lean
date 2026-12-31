import FengWangKac.BoltzmannHSEbkPatch

/-! # Uniform differential inequality for signed increments on a patch -/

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


namespace Patch
variable (H₀ : Patch u ν₀ X α t τ)

def priceAt (L A r : ℝ) :=
  signedPrice H₀.base.B H₀.M H₀.base.G α ν₀ L A r

def sourceAt := localSource H₀.base.B H₀.M H₀.base.G α ν₀

def balanceAt (L A r R : ℝ) :=
  H₀.priceAt L A r * (H₀.M*R^α) + H₀.sourceAt * r^(3+ν₀)

theorem balance_nn (hs : Separation K A L r) (hR : 0 < R) : 0 ≤ H₀.balanceAt L A r R := by
  have hr := hs.positive
  have hM := H₀.size
  have hp : 0 ≤ H₀.priceAt L A r :=
    signedPrice_nn hs H₀.base.size H₀.base.angular.size (zero_le_one.trans hM)
      H₀.base.small H₀.broad
  have hq : 0 ≤ H₀.sourceAt :=
    mul_nonneg (source_nn H₀.base.angular.size H₀.base.size)
      (allowance_nn H₀.base.size (zero_le_one.trans hM) H₀.base.small H₀.broad)
  unfold balanceAt
  positivity

theorem slope (hs : Separation K A L r) (hR : 8*K*r ≤ R) (hh : ‖h‖ ≤ r)
    (ha : a ∈ Icc t τ) (hf : Regular (u a) ν₀ X H₀.base.B (H₀.base.Q a))
    (hx : Top X (gap r h) (u a) x) :
    r^ν₀ * variation H₀.base.b H₀.base.γ X (gap r h) (u a) x +
      H₀.base.drag K * maximum X (gap r h) u a ≤
      H₀.balanceAt L A r R + H₀.base.echo K * (8/K) * (H₀.M*R^α) := by
  have hr := hs.positive
  have hK := hs.band
  have hu : r ≤ 1 := by linarith [hs.short,hs.unit]
  have hr' : r ≤ 8*K*r := by nlinarith
  have ht' := H₀.start.trans ha.1
  have hg := signed_drift H₀.base.angles H₀.base.angular H₀.base.identity hf
    (H₀.cap ha hr hu (hr'.trans hR)) hs H₀.base.reserve
    (H₀.base.lower a ⟨ht',ha.2.trans H₀.finish⟩) hx hh (H₀.growth a ha)
    (zero_le_one.trans H₀.size) H₀.broad (H₀.base.path.difference_integrable ht')
  have hm := (at_height hf.basic (probe_cone (hr.trans_le hr')) H₀.base.high x).trans
    (H₀.bound ha (hr.trans_le hr') hR)
  rw [maximum,hx.height_eq]
  exact hg.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (H₀.base.echo_pos hK).le (by positivity))) _)

theorem slope_ae (hs : Separation K A L r) (hR : 8*K*r ≤ R) (hh : ‖h‖ ≤ r)
    (h₀ : t ≤ s) (h₁ : a ≤ τ) :
    ∀ᵐ z ∂volume.restrict (Ioc s a),
      r^ν₀ * deriv (maximum X (gap r h) u) z + H₀.base.drag K * maximum X (gap r h) u z ≤
        H₀.balanceAt L A r R + H₀.base.echo K * (8/K) * (H₀.M*R^α) := by
  have hj := Measure.restrict_mono (show Ioc s a ⊆ Ioi 0 from
    fun _ hz => (H₀.start.trans h₀).trans_lt hz.1) (le_refl (volume : Measure ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hj H₀.base.regular,
    ae_mono hj (maximum_ae H₀.base.path (probe_gap hs.positive hh) H₀.base.high)]
      with z hz hf he
  obtain ⟨x,hx,hd⟩ := he
  rw [hd.deriv]
  exact H₀.slope hs hR hh ⟨h₀.trans hz.1.le,hz.2.trans h₁⟩ hf hx

end Patch
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
