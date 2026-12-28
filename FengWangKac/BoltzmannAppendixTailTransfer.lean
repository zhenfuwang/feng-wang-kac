import FengWangKac.BoltzmannAppendixShiftedAverage

/-! # Exact tail and density identities on a shortened angular interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

theorem weighted_section (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hi : IntegrableOn H (Ioc 0 r) (regularAngles b ν₀ θ ε)) :
    IntegrableOn (fun s => grazingDensity β ν₀ θ ε s * H s) (Ioc 0 r) ∧
    (∫ s in Ioc 0 r, grazingDensity β ν₀ θ ε s * H s) =
      ∫ s in Ioc 0 r, H s ∂regularAngles b ν₀ θ ε := by
  have hm : Ioc (0:ℝ) r ⊆ Ioc 0 θ := Ioc_subset_Ioc_right hr
  have hj : IntegrableOn ((Ioc 0 r).indicator H) (Ioc 0 θ) (regularAngles b ν₀ θ ε) :=
    (hi.integrable_indicator measurableSet_Ioc).integrableOn
  obtain ⟨hk,hk'⟩ := hb.weighted_integral he hj
  simp only [← indicator_mul_right] at hk hk'
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset hm,
    integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset hm] at hk'
  rw [IntegrableOn,integrable_indicator_iff measurableSet_Ioc,
    IntegrableOn,Measure.restrict_restrict_of_subset hm] at hk
  exact ⟨hk,hk'⟩

theorem tail_section (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hs : s ∈ Ioc 0 r) :
    (regularAngles b ν₀ θ ε).real (Ioc s r) = angularTail β ν₀ θ ε r s := by
  have hm : Ioc s r ⊆ Ioc 0 θ := Ioc_subset_Ioc hs.1.le hr
  have hn : ∀ᵐ t ∂volume.restrict (Ioc s r), 0 ≤ grazingDensity β ν₀ θ ε t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => (hb.density_pos he (hm ht)).le
  have hh : (regularAngles b ν₀ θ ε).restrict (Ioc 0 θ) (Ioc s r) =
      regularAngles b ν₀ θ ε (Ioc s r) := by
    rw [Measure.restrict_apply measurableSet_Ioc,inter_eq_left.mpr hm]
  rw [Measure.real,← hh,hb.regular_restrict he,withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict_of_subset hm,
    ← ofReal_integral_eq_lintegral_ofReal ((hb.density_integrable he).mono_set hm) hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),angularTail]

theorem multiplier_positive (hb : PowerAngles b β ν₀ θ l D') :
    0 < multiplierPrice ν₀ l D' :=
  (div_pos hb.upper_pos hb.lower_pos).trans_le (le_max_left _ _)

theorem multiplier_small (hb : PowerAngles b β ν₀ θ l D') (he : 0 < ε)
    (hr : r ≤ θ) (hs : s ∈ Ioc 0 r) :
    tailMultiplier β ν₀ θ ε r s ∈ Icc 0 (multiplierPrice ν₀ l D' * r) := by
  have hh := multiplier_bound hb he hr hs
  exact ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (multiplier_positive hb).le)⟩

theorem multiplier_measurable (hb : PowerAngles b β ν₀ θ l D') (ε r : ℝ) :
    Measurable (tailMultiplier β ν₀ θ ε r) :=
  (tail_measurable hb ε r).div (hb.density_measurable ε)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
