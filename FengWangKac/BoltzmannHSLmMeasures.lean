import FengWangKac.BoltzmannHSLmTest

/-! # Velocity and pair laws of the limit, allowing vacuum -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



namespace Density

theorem of_slice (hf : LogSlice f c C a A L) : Density f :=
  ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩

theorem law (hf : Density f) (ψ : Velocity → ℝ) :
    (∫ v, ψ v ∂velocityLaw f) = ∫ v, ψ v * f v := by
  rw [velocityLaw,integral_withDensity_eq_integral_toReal_smul hf.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ (fun v => ?_))
  dsimp only
  rw [ENNReal.toReal_ofReal (hf.nonneg _),smul_eq_mul,mul_comm]

theorem probability (hf : Density f) : IsProbabilityMeasure (velocityLaw f) := by
  constructor
  rw [velocityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.mass,ENNReal.ofReal_one]

theorem pair_int (hf : Density f) : Integrable (product f f) :=
  hf.integrable.mul_prod hf.integrable

theorem pair_nonneg (hf : Density f) (p : Pair) : 0 ≤ product f f p :=
  mul_nonneg (hf.nonneg _) (hf.nonneg _)

theorem pair_mass (hf : Density f) : (∫ p, product f f p) = 1 := by
  rw [Measure.volume_eq_prod,integral_prod _ hf.pair_int]
  simp_rw [product,integral_const_mul,hf.mass,mul_one]
  exact hf.mass

theorem pair (hf : Density f) (G : Pair → ℝ) :
    Packets.meanPair G (velocityLaw f) (velocityLaw f) = ∫ p, G p * product f f p := by
  have hm := hf.measurable.ennreal_ofReal
  have hh : (velocityLaw f).prod (velocityLaw f) =
      volume.withDensity (fun p => ENNReal.ofReal (product f f p)) := by
    rw [velocityLaw,prod_withDensity hm hm,Measure.volume_eq_prod]
    congr 1
    funext p
    exact (ENNReal.ofReal_mul (hf.nonneg _)).symm
  have hG : Measurable (product f f) :=
    (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  rw [Packets.meanPair,hh,integral_withDensity_eq_integral_toReal_smul hG.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun p => by
    dsimp only
    rw [ENNReal.toReal_ofReal (hf.pair_nonneg p),smul_eq_mul,mul_comm])

end Density

namespace Scheme

variable (S : Scheme b γ f)

theorem densities (n : ℕ) (ht : 0 ≤ t) : Density (S.path n t) := by
  obtain ⟨_,_,_,_,_,h⟩ := S.slice n ht
  exact Density.of_slice h

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
