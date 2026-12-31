import FengWangKac.BoltzmannIntegralLossSlope

/-! # A continuous moving level from an integrable majorant of the collision potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace IntegralLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}

/-- One nonnegative integrable majorant, common to all velocity centers.
No pointwise assumption is imposed at the right endpoint. -/
structure Majorant (u : ℝ → Velocity → ℝ) (γ s T : ℝ) (Z : ℝ → ℝ) : Prop where
  integrable : IntegrableOn Z (Ioc s T)
  nonneg : ∀ᵐ t ∂volume.restrict (Ioc s T), 0 ≤ Z t
  bound : ∀ᵐ t ∂volume.restrict (Ioc s T), Bound (u t) γ (Z t)

theorem Majorant.restrict (h : Majorant u γ s T Z) (hs : s ≤ s₀) (ht : T₀ ≤ T) :
    Majorant u γ s₀ T₀ Z := by
  have hp : Ioc s₀ T₀ ⊆ Ioc s T := Ioc_subset_Ioc hs ht
  exact ⟨h.integrable.mono_set hp,ae_mono (Measure.restrict_mono hp le_rfl) h.nonneg,
    ae_mono (Measure.restrict_mono hp le_rfl) h.bound⟩

theorem Majorant.cost (h : Majorant u γ s T Z) (ht : s < T)
    (he : ∀ z ∈ Ioc s T, ¬ Bound (u z) γ K) :
    K*(T-s) ≤ ∫ z in Ioc s T, Z z := by
  have hK : IntegrableOn (fun _ : ℝ => K) (Ioc s T) := integrableOn_const measure_Ioc_lt_top.ne
  have hg : ∀ᵐ z ∂volume.restrict (Ioc s T), K ≤ Z z := by
    filter_upwards [h.bound,ae_restrict_mem measurableSet_Ioc] with z hz hm
    by_contra! hw
    exact he z hm (fun v => (hz v).trans hw.le)
  have hw := integral_mono_ae hK.integrable h.integrable hg
  rwa [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,smul_eq_mul,mul_comm] at hw

theorem Majorant.ramp (h : Majorant u γ s T Z) (ht : s ≤ T)
    (hs : 4*b.betaTwo*(∫ y in Ioc s T, Z y) ≤ 1) :
    Ramp b γ u s T (fun t => 1+4*b.betaTwo*(∫ y in s..t, Z y)) := by
  have hp := b.second_pos
  have hi (y) (hy : y ∈ Icc s T) : IntervalIntegrable Z volume s y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1).mpr
      (h.integrable.mono_set (Ioc_subset_Ioc_right hy.2))
  have hi' := hi T (right_mem_Icc.mpr ht)
  have hc := intervalIntegral.continuousOn_primitive_interval' hi' left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  have hm : MonotoneOn (fun t => 1+4*b.betaTwo*(∫ y in s..t, Z y)) (Icc s T) := by
    intro r hr t ht' he
    dsimp only
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← sub_nonneg,intervalIntegral.integral_interval_sub_left (hi t ht') (hi r hr),
      intervalIntegral.integral_of_le he]
    exact integral_nonneg_of_ae (h.restrict hr.1 ht'.2).nonneg
  refine ⟨continuousOn_const.add (continuousOn_const.mul hc),?_,hm,?_⟩
  · intro t ht'
    constructor
    · simpa using hm (left_mem_Icc.mpr ht) ht' ht'.1
    refine (hm ht' (right_mem_Icc.mpr ht) ht'.2).trans ?_
    dsimp only
    rw [intervalIntegral.integral_of_le ht]
    linarith only [hs]
  intro r t K hr hrt ht' he
  rw [add_sub_add_left_eq_sub,← mul_sub,intervalIntegral.integral_interval_sub_left
    (hi t ⟨hr.trans hrt.le,ht'⟩) (hi r ⟨hr,hrt.le.trans ht'⟩),
    intervalIntegral.integral_of_le hrt.le,mul_assoc (4*b.betaTwo)]
  exact mul_le_mul_of_nonneg_left ((h.restrict hr ht').cost hrt he) (by positivity)

theorem Majorant.short (h : Majorant u γ s T Z) (ht : s ≤ T) (b : Angular) :
    ∃ d > (0:ℝ), ∀ r t, s ≤ r → r ≤ t → t ≤ T → t-r ≤ d →
      ∃ H, Ramp b γ u r t H := by
  have hi (y) (hy : y ∈ Icc s T) : IntervalIntegrable Z volume s y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1).mpr
      (h.integrable.mono_set (Ioc_subset_Ioc_right hy.2))
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hi T (right_mem_Icc.mpr ht)) left_mem_uIcc
  rw [uIcc_of_le ht] at hc
  have hp := b.second_pos
  obtain ⟨d,hd,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (1/(4*b.betaTwo)) (by positivity)
  refine ⟨d/2,half_pos hd,fun r t hr hrt ht' he => ⟨_,(h.restrict hr ht').ramp hrt ?_⟩⟩
  have h₁ : r ∈ Icc s T := ⟨hr,hrt.trans ht'⟩
  have h₂ : t ∈ Icc s T := ⟨hr.trans hrt,ht'⟩
  have hc' := hw t h₂ r h₁ (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hrt)]
    exact he.trans_lt (half_lt_self hd))
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left (hi t h₂) (hi r h₁),
    intervalIntegral.integral_of_le hrt] at hc'
  exact (le_div_iff₀' (by positivity : 0 < 4*b.betaTwo)).mp ((le_abs_self _).trans hc'.le)

end IntegralLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
