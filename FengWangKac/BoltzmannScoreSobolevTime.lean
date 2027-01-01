import FengWangKac.BoltzmannScoreSobolevLimit

/-! # The time-integrated strong Sobolev endpoint for the physical density -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScoreSobolev
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow
open ScorePower
open scoped NNReal

open PolynomialLimit WeightedEndpoint

def spatialNorm (k : ℕ) (u : ℝ → Velocity → ℝ) (q t : ℝ) :=
  (∫ v, (Relaxation.weight k (u t) v)^q)^(q⁻¹)

theorem time_measurable (h : S.Limit φ u) (k : ℕ) (q : ℝ) :
    Measurable (spatialNorm k u q) := by
  have hm : Measurable bracket := by unfold bracket; fun_prop
  have hd := (((hm.comp measurable_snd).pow_const k).mul h.joint).pow_const q
  exact (hd.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.pow_const _

/-- The full spatial power 3/(1-nu) is available even for strictly supercritical
kinetic exponents. The time bound is uniform under translations of the interval. -/
theorem time (k : ℕ) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) :
    (∀ᵐ t ∂volume.restrict (Ioi 0), Integrable
      (fun v => (Relaxation.weight k (u t) v)^(critical ν₀))) ∧
    ∃ B > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Ioc s t)) (spatialNorm k u (critical ν₀)) (B*(1+(t-s))) := by
  obtain ⟨F,hF,h⟩ := limit k hl hb hu
  obtain ⟨K,hK,hk⟩ := UniformScore.major_intervals (order k) S hb
  have hx : ∀ᵐ t ∂volume.restrict (Ioi 0), Expected volume
      (fun v => (Relaxation.weight k (u t) v)^(critical ν₀))
      ((F*WeightedEndpoint.major (order k) S φ t)^(critical ν₀)) := by
    have hh (m : ℕ) : ∀ᵐ t ∂volume, t ∈ Ioc (0:ℝ) m → limitCost (order k+21) S φ t ≠ ⊤ :=
      (ae_restrict_iff' measurableSet_Ioc).mp (finite_cost _ S φ (Nat.cast_nonneg m))
    filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (ae_all_iff.mpr hh)]
      with t ht hh'
    obtain ⟨m,hm⟩ := exists_nat_ge t
    exact h t ht (hh' m ⟨ht,hm⟩)
  refine ⟨hx.mono (fun _ e => e.integrable),F*K,by positivity,?_⟩
  intro s t hs hst
  rw [mul_assoc]
  refine ((hk φ s t hs hst).scale hF.le).mono_ae (time_measurable hl k _) ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact Real.rpow_nonneg (integral_nonneg fun v => Real.rpow_nonneg
      (mul_nonneg (pow_nonneg (bracket_pos _).le _) ((hl.density r (hs.trans hr.1.le)).nonneg v)) _) _
  have hi : Ioc s t ⊆ Ioi 0 := fun _ e => hs.trans_lt e.1
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_mono (Measure.restrict_mono hi le_rfl) hx]
    with r hr he
  have hn (v) : 0 ≤ Relaxation.weight k (u r) v :=
    mul_nonneg (pow_nonneg (bracket_pos v).le _) ((hl.density r (hs.trans hr.1.le)).nonneg v)
  have hq := critical_pos hu
  unfold spatialNorm
  refine (Real.rpow_le_rpow (integral_nonneg fun v => Real.rpow_nonneg (hn v) _)
    he.le (inv_pos.mpr hq).le).trans_eq ?_
  exact Real.rpow_rpow_inv (mul_pos hF (major_pos _ _ _ _)).le hq.ne'

end ScoreSobolev
end FengWangKac.Boltzmann.Continuation.Viscosity
