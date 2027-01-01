import FengWangKac.BoltzmannSpatialFloorGaussian

/-! # Retained collision gain under a quadratic ball bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}

variable {X₁ ν₁ Y₁ D₁ : ℝ}

theorem angle_gain (h : Touch f v d) (hf : Background f L) (hγ : VerySoft γ)
    (hd' : Density f) (hG : CapMass.Growth f 0 K 2) (hK : 1 ≤ K) (hg : Gain γ f v d η r) (hs : FoldAngle s) :
    (zone η).indicator (fun _ => r/2) s - 8*d*radial K*sin s^2 ≤ Decay.angularDrift γ f v s := by
  refine le_trans (sub_le_sub ?_ le_rfl) (drift_estimate h hf hγ hd' hG hK hs)
  by_cases he : s ∈ zone η
  · rw [indicator_of_mem he]
    exact div_le_div_of_nonneg_right (hg s he) zero_le_two
  rw [indicator_of_notMem he]
  exact div_nonneg (integral_nonneg (retained_nonneg hf v d s)) zero_le_two

theorem zone_gain (h : Touch f v d) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hd' : Density f) (hG : CapMass.Growth f 0 K 2) (hK : 1 ≤ K)
    (hz : angleMeasure b (zone η) ≠ ⊤ ∧ angularDensity l ν₀ * η ≤ (angleMeasure b).real (zone η))
    (hr : 0 ≤ r) (hg : Gain γ f v d η r) :
    angularDensity l ν₀ * η * r / 4 - fee b K*d ≤ softQ b γ f v := by
  have hd := (hf.density.pos v).le.trans h.value
  have hm := radial_pos hK
  obtain ⟨hi,hq⟩ := log_frame hf hb hγ v
  obtain ⟨hfin,hs⟩ := hz
  have hx := angleMeasure_expected b
  have hu := (integrableOn_const (C := r/2) hfin).integrable_indicator
    (show MeasurableSet (zone η) from measurableSet_Ioc)
  have ha := integral_mono_ae (hu.sub' (hx.integrable.const_mul (8*d*radial K))) hi
    ((angleMeasure_range hb).mono fun s hs => angle_gain h (Spread.background hf) hγ hd' hG hK hg hs)
  rw [integral_sub hu (hx.integrable.const_mul _),integral_const_mul,
    integral_indicator (show MeasurableSet (zone η) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at ha
  rw [hq,fee]
  linarith only [ha,mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ 8*d*radial K),
    mul_le_mul_of_nonneg_right hs hr]

theorem collision_gain (h : Touch f v d) (hf : LogSlice f c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hd' : Density f) (hG : CapMass.Growth f 0 K 2) (hK : 1 ≤ K) (hη : 0 < η) (he : η ≤ 1/4)
    (hr : 0 ≤ r) (hg : Gain γ f v d η r) :
    angularDensity l ν₀ * η * r / 4 - fee b K*d ≤ softQ b γ f v :=
  zone_gain h hf hb.folded hγ hd' hG hK (zone_measure hb hη he) hr hg

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
