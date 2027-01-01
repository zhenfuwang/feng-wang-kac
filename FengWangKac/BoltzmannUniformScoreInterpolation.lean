import FengWangKac.BoltzmannUniformScoreScale
import FengWangKac.BoltzmannPowerWeightPotential

/-! # Infinitesimal control of every polynomial Fisher weight by center dissipation -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace UniformScore
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
open Spatial
variable {d₀ c₀ C₀ a₀ A₀ L₁ X₀ R₀ ρ₀ α₁ β₁ : ℝ} {ξ ζ : Velocity} {j₀ : ℕ}

theorem small_scale (hP : 0 < P) (hν : 0 < ν₀) (hε : 0 < ε) :
    ∃ ρ ∈ Ioc (0:ℝ) (1/2), P*ρ^ν₀ ≤ ε := by
  let d := (ε/P)^(ν₀⁻¹)
  have hp : 0 < d := by unfold d; positivity
  refine ⟨min (1/2) d,⟨by positivity,min_le_left _ _⟩,?_⟩
  rw [mul_comm,← le_div_iff₀ hP]
  exact (Real.rpow_le_rpow (by positivity) (min_le_right _ d) hν.le).trans_eq
    (Real.rpow_inv_rpow (by positivity) hν.ne')

theorem weighted (j₀ : ℕ) (hf : LogSlice f c C a A L) (hc : 0 < c₀) (ha : 0 < A₀)
    (hl : ∀ v, bell c₀ A₀ v ≤ f v) (hγ : VerySoft γ)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hρ : ρ ∈ Ioc (0:ℝ) (1/2))
    (hk : ((2*(j₀+1)+3 : ℕ):ℝ) ≤ (n:ℝ)*ν₀) :
    PowerWeight.info j₀ f ≤ factor c₀ A₀ l ν₀ * 2^3 * ρ^ν₀ * Center.diss b γ f +
      remainder c₀ A₀ ρ * Relaxation.moment (momentIndex (2*(j₀+1)) n) f := by
  obtain ⟨hi,he,hj⟩ := decomposition hf hb.folded hγ
  have hw := Relaxation.weight_int hf (momentIndex_pos (2*(j₀+1)) n)
  rw [PowerWeight.info,← he,Relaxation.moment,← integral_const_mul,
    ← integral_const_mul,← integral_const_mul,← integral_add (hi.const_mul _) (hw.const_mul _)]
  refine integral_mono_ae ((PowerWeight.weighted_energy_int j₀ hf).const_mul _)
    ((hi.const_mul _).add (hw.const_mul _)) ?_
  filter_upwards [hj] with x hx
  refine le_trans (le_of_eq ?_) (scaled hf hc ha hl hγ hb hρ hk hx)
  rw [PowerWeight.weight_bracket,amplitude_energy hf,Fisher.score_norm]
  ring

/-- The constants are independent of the upper Gaussian and derivative bounds of the
smooth slice. The order of the ordinary moment depends only on the requested weight
and the angular exponent. -/
theorem interpolation (j₀ : ℕ) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ k : ℕ, ∀ {c₀ A₀ ε : ℝ}, 0 < c₀ → 0 < A₀ → 0 < ε →
      ∃ K ≥ (0:ℝ), ∀ {γ c C a A L : ℝ} {f : Velocity → ℝ},
        LogSlice f c C a A L → (∀ v, bell c₀ A₀ v ≤ f v) → VerySoft γ →
          PowerWeight.info j₀ f ≤ ε * Center.diss b γ f + K * Relaxation.moment k f := by
  have hν := hb.exponent.1
  obtain ⟨n,hn⟩ := exists_nat_gt (((2*(j₀+1)+3 : ℕ):ℝ)/ν₀)
  have hk := ((div_lt_iff₀ hν).mp hn).le
  refine ⟨momentIndex (2*(j₀+1)) n,?_⟩
  intro c₀ A₀ ε hc ha hε
  obtain ⟨ρ,hρ,he⟩ := small_scale
    (mul_pos (factor_pos hc hb.lower_pos A₀ ν₀) (by norm_num : (0:ℝ) < 2^3)) hν hε
  refine ⟨_,remainder_nonneg c₀ A₀ ρ,?_⟩
  intro γ c C a A L f hf hl hγ
  exact (weighted j₀ hf hc ha hl hγ hb hρ hk).trans
    (add_le_add (mul_le_mul_of_nonneg_right he
      (Center.diss_nonneg b γ hf.density)) le_rfl)

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
