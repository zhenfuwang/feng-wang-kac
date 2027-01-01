import FengWangKac.BoltzmannUniformScoreInterpolation
import FengWangKac.BoltzmannCompactChaosFloor
import FengWangKac.BoltzmannWeightedDissScheme
import FengWangKac.BoltzmannWeightedDissCenter
import FengWangKac.BoltzmannHSLpAdd

/-! # Absorption uniformly in the regularization parameter and time -/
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

open Fisher.PowerWeight PolynomialLimit
variable (j₀ : ℕ)

theorem dominated (S : Scheme b γ f) (n : ℕ) (ht : 0 ≤ t) :
    Center.diss b (exponent γ n) (S.path n t) ≤ 16*PolynomialLimit.dissipation j₀ S n t := by
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice n ht
  have hγ := S.kinetic n
  have hb := (S.first_law n).folded
  refine le_trans ?_ (Retained.center_bound j₀ hf hb hγ)
  have hi := (full b _).pair.law_integrable.mp (Center.cost_integrable hf S.base.folded hγ)
  have hj := (full (S.law n) _).pair.law_integrable.mp (Center.cost_integrable hf hb hγ)
  refine ((full b (exponent γ n)).pair.law_integral (Center.cost (S.path n t))).trans_le
    (le_trans ?_ ((full (S.law n) (exponent γ n)).pair.law_integral _).ge)
  apply integral_mono hi hj
  rintro ⟨p,σ⟩
  refine mul_le_mul_of_nonneg_right ?_ (Center.cost_nonneg hf.density _)
  change full b (exponent γ n) (p,σ) ≤ full (S.law n) (exponent γ n) (p,σ)
  rw [(S.adds n).rate_eq]
  exact le_add_of_nonneg_right (mul_nonneg (S.range n).1.le ((full S.extra _).nonneg _))

theorem absorption (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) (hε : 0 < ε) :
    ∃ K ≥ (0:ℝ), ∀ n t, 0 ≤ t →
      info j₀ (S.path n t) ≤ ε * PolynomialLimit.dissipation j₀ S n t + K := by
  obtain ⟨k,hk⟩ := interpolation j₀ hb
  obtain ⟨c₀,A₀,hl⟩ := CompactChaos.all_floor S hb
  have hx := hl 0 0 le_rfl
  obtain ⟨K,hK,hw⟩ := hk hx.amplitude hx.exponent
    (by positivity : 0 < ε/16)
  obtain ⟨M,hM,hm⟩ := S.moments k
  refine ⟨K*M,by positivity,fun n t ht => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  refine (hw hs (hl n t ht).lower (S.kinetic n)).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left (hm n t ht) hK))
  linarith only [mul_le_mul_of_nonneg_left (dominated j₀ S n ht) hε.le]

theorem charge_control (S : Scheme b γ f) :
    ∃ P > (0:ℝ), ∀ n t, 0 ≤ t →
      PowerWeight.charge j₀ (2*PowerWeight.price j₀ (S.law n) (exponent γ n)) 3 (S.path n t) ≤
        P * (1 + info j₀ (S.path n t)) := by
  obtain ⟨M,hM,hm⟩ := S.moments (2*(j₀+1))
  let P := 2*kernelCap j₀ S * (1 + Fisher.information f)^3 * (1 + M)^3
  have hP : 0 < P := by
    have := (PowerWeight.price_pos j₀ _ _).trans_le (price_bound j₀ S 0)
    have := Weighted.information_nonnegative f
    unfold P
    positivity
  refine ⟨P,hP,fun n t ht => ?_⟩
  have hp := PowerWeight.price_pos j₀ (S.law n) (exponent γ n)
  have hr := price_bound j₀ S n
  have hz := hp.trans_le hr
  have hi := Weighted.information_nonnegative (S.path n t)
  have hj := Weighted.information_nonnegative f
  have hm' := Relaxation.moment_nonneg (S.positive n ht) (2*(j₀+1))
  have hq := info_nonneg j₀ (S.path n t)
  have hf := S.information n ht
  have hy := hm n t ht
  unfold PowerWeight.charge P
  gcongr

end UniformScore
end FengWangKac.Boltzmann.Continuation.Viscosity
