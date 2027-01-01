import FengWangKac.BoltzmannScaleSumStatic

/-! # Passing the integrated scale estimate to the physical density -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScaleSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Fisher.LocalCap.Nested.Endpoint.Polynomial
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}

open PolynomialLimit WeightedEndpoint

theorem family_limit (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hk : j*3 ≤ k) (hk' : 0 < k) :
    ∃ R > (0:ℝ), ∀ t > 0, limitCost (k+21) S φ t ≠ ⊤ → ∀ X₀ n,
      Expected volume (family (u t) j ν₀ X₀ n) (R*WeightedEndpoint.major k S φ t) := by
  let p := (5+ν₀)/4
  have hn := hb.exponent.1
  have hp : 2+ν₀ < 2*p := by unfold p; linarith
  have hu' : 2*p < 3 := by unfold p; linarith
  obtain ⟨K,hK,hc⟩ := cutoff_exists
  obtain ⟨M,hM,hm⟩ := S.moments k
  obtain ⟨B,hB,hs⟩ := ScorePower.frequent k S hb hu.le
  have hr := remainder_nn hK hp
  have he := price_pos hn hp hu'
  have hg := coeff_pos hu' k
  refine ⟨coeff p k * (remainder K p ν₀ * M + 3*price p ν₀ * B),by positivity,?_⟩
  intro t ht hd X₀ n
  refine expected_frequently
    (V := fun i => family (S.path (φ i) t) j ν₀ X₀ n)
    (fun i => family_int (S.positive _ ht.le).integrable _ _ _ _)
    (fun i => ae_of_all _ (family_nn (fun v => ((S.positive _ ht.le).pos v).le) _ _ _ _))
    ?_ ((hs φ t ht hd).mono fun i hi => ?_)
  · filter_upwards [hl.pointwise t ht.le] with v hv
    refine tendsto_finset_sum _ fun a₀ _ => ?_
    unfold tested
    by_cases hx : v ∈ closedBall (X₀ a₀) (dy a₀)
    · simp only [indicator_of_mem hx]
      exact (hv.const_mul _).const_mul _
    simp only [indicator_of_notMem hx]
    exact tendsto_const_nhds
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ i) ht.le
  have h₀ : Expected volume (Relaxation.weight k (S.path (φ i) t)) M :=
    ⟨Relaxation.weight_int hf hk',hm _ _ ht.le⟩
  have h₁ : 1 ≤ WeightedEndpoint.major k S φ t := by
    unfold WeightedEndpoint.major
    linarith only [ENNReal.toReal_nonneg (a := limitCost (k+21) S φ t)]
  refine (static hf hn hp hu' hk hK hc h₀ hi X₀ n).le.trans ?_
  rw [mul_assoc (coeff _ _),add_mul,mul_assoc (3*_) B]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_right (mul_nonneg hr hM.le) h₁) le_rfl) hg.le

end ScaleSum
end FengWangKac.Boltzmann.Continuation.Viscosity
