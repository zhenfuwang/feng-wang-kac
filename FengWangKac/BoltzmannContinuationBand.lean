import FengWangKac.BoltzmannContinuationDrift
import FengWangKac.BoltzmannSpreadBand

/-! # Mass of an angular band at the inverse height scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

theorem band_measure (hb : PowerAngles b β ν₀ (π/2) l D) (hδ : 0 < δ) (he : 2*δ ≤ π/2) :
    angleMeasure b (band δ) ≠ ⊤ ∧ l*(2*δ)^(-1-ν₀) * δ ≤ (angleMeasure b).real (band δ) := by
  have hm : MeasurableSet (band δ) := measurableSet_Ioc
  have hh : band δ ⊆ Icc δ (π/2) := fun _ hs => ⟨hs.1.le,hs.2.trans he⟩
  have he' : band δ ⊆ Ioc 0 (π/2) := fun _ hs => ⟨hδ.trans hs.1,hs.2.trans he⟩
  have hi := (Packets.rays_bounds hb pole hδ hm hh).2
  rw [Packets.rays_marginal b pole hm,band,Real.volume_Ioc] at hi
  have ht : angleMeasure b (band δ) ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hi
  have hl : ENNReal.ofReal (l*(2*δ)^(-1-ν₀)) * volume (band δ) ≤ angleMeasure b (band δ) := by
    rw [← Packets.rays_marginal b pole hm,Packets.rays_power hb pole hm he',← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hm] with s hs
    exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (he' hs).1 hs.2 (by linarith [hb.exponent.1] : -1-ν₀ ≤ 0))
      hb.lower_pos.le).trans (hb.lower s (he' hs)))
  have hx := ENNReal.toReal_mono ht hl
  have hp := hb.lower_pos
  rw [band,Real.volume_Ioc,show 2*δ-δ = δ by ring,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hδ.le] at hx
  exact ⟨ht,hx⟩

def bandCost (l A ν₀ : ℝ) := (l/2)*(2*A)^(-ν₀)

theorem bandCost_pos (hl : 0 < l) (hA : 0 < A) (ν₀ : ℝ) : 0 < bandCost l A ν₀ := by
  unfold bandCost
  positivity

theorem peak_band (hb : PowerAngles b β ν₀ (π/2) l D) (hA : 0 < A) (hM : 0 < M)
    (he : 2*(A/M) ≤ π/2) :
    angleMeasure b (band (A/M)) ≠ ⊤ ∧
    bandCost l A ν₀ * M^ν₀ ≤ (angleMeasure b).real (band (A/M)) := by
  obtain ⟨ht,hl⟩ := band_measure hb (div_pos hA hM) he
  refine ⟨ht,le_trans (le_of_eq ?_) hl⟩
  rw [bandCost,show -1-ν₀ = -ν₀-1 by ring,
    Real.rpow_sub (by positivity : 0 < 2*(A/M)),Real.rpow_one,
    show 2*(A/M) = 2*A/M by ring,Real.div_rpow (by positivity) hM.le,Real.rpow_neg hM.le,div_inv_eq_mul]
  field_simp

end Continuation

end FengWangKac.Boltzmann
