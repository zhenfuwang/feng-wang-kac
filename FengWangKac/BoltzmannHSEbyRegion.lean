import FengWangKac.BoltzmannHSEbyTranslate

/-! # Hölder patches and the almost-everywhere scalar drift inequality -/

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
structure Region (u : ℝ → Velocity → ℝ) (ν₀ X δ t τ : ℝ) where
  T : ℝ
  base : Setup u ν₀ X T
  M : ℝ
  big : base.B ≤ M
  start : 0 ≤ t
  finish : τ ≤ T
  order : δ ∈ Ioc (0:ℝ) (1/2)
  control : ∀ a ∈ Icc t τ, Controlled (value (u a)) (X+4) M δ
  translates : ∀ a ∈ Icc t τ, Relaxation.TranslationBound (u a) M

theorem region (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 1 ≤ X)
    (ht : 0 ≤ t) (hτ : 0 ≤ τ) (hd : δ ∈ Ioc (0:ℝ) (1/2))
    (hp : Parabolic u (X+4) δ C t τ) :
    Nonempty (Region u ν₀ X δ t τ) := by
  obtain ⟨T,hT,⟨H₀⟩⟩ := future_setup hl hb hu hγ hX hτ
  let M := max H₀.B (max C (1+Fisher.information f))
  have h₀ : H₀.B ≤ M := le_max_left _ _
  have h₁ : C ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : 1+Fisher.information f ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨⟨T,H₀,M,h₀,ht,hT.le,hd,fun a ha => control_of_parabolic hp h₁
    (zero_le_one.trans (H₀.size.trans h₀)) ha,?_⟩⟩
  intro a ha z
  exact (translation_limit hl (ht.trans ha.1) z).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))

namespace Region

variable (H₀ : Region u ν₀ X δ t τ) (Δ : Plan ν₀)

def bill (r : ℝ) := Δ.bill H₀.base.G H₀.base.D H₀.base.B H₀.M δ H₀.base.κ r

include H₀ in
theorem density (ha : a ∈ Icc t τ) : Density (u a) :=
  H₀.base.path.density _ (H₀.start.trans ha.1)

theorem slope (hs : Separation (Δ.band r) (Δ.split r) (Δ.range r) r)
    (hh : ‖h‖ ≤ r) (ha : a ∈ Icc t τ)
    (hf : Regular (u a) ν₀ X H₀.base.B (H₀.base.Q a))
    (hx : Top X (gap r h) (u a) x) :
    r^ν₀ * variation H₀.base.b H₀.base.γ X (gap r h) (u a) x +
      H₀.base.drag (Δ.band r) * maximum X (gap r h) u a ≤ H₀.bill Δ r := by
  have ht := H₀.start.trans ha.1
  have hy : Stock (u a) ν₀ X H₀.base.B (H₀.base.Q a) H₀.M δ :=
    ⟨hf,H₀.big,H₀.order,H₀.control _ ha,H₀.translates _ ha⟩
  have he := drift hy hs H₀.base.angles H₀.base.angular H₀.base.identity H₀.base.reserve
    (H₀.base.lower a ⟨ht,ha.2.trans H₀.finish⟩) hx hh Δ.xi Δ.short
    (H₀.base.path.difference_integrable ht)
  rw [maximum,hx.height_eq]
  exact he.trans (le_abs_self _)

theorem slope_ae (hs : Separation (Δ.band r) (Δ.split r) (Δ.range r) r)
    (hh : ‖h‖ ≤ r) (h₀ : t ≤ s) (h₁ : a ≤ τ) :
    ∀ᵐ z ∂volume.restrict (Ioc s a),
      r^ν₀ * deriv (maximum X (gap r h) u) z +
        H₀.base.drag (Δ.band r) * maximum X (gap r h) u z ≤ H₀.bill Δ r := by
  have hj := Measure.restrict_mono (show Ioc s a ⊆ Ioi 0 from
    fun _ hz => (H₀.start.trans h₀).trans_lt hz.1) (le_refl (volume : Measure ℝ))
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono hj H₀.base.regular,
    ae_mono hj (maximum_ae H₀.base.path (probe_gap hs.positive hh) H₀.base.high)]
      with z hz hf he
  obtain ⟨x,hx,hd⟩ := he
  rw [hd.deriv]
  exact H₀.slope Δ hs hh ⟨h₀.trans hz.1.le,hz.2.trans h₁⟩ hf hx

end Region

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
