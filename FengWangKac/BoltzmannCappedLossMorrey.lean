import FengWangKac.BoltzmannCappedLossLocal

/-! # An integrable critical Morrey coefficient suffices without a smallness assumption -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CappedLoss
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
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

open LocalMass LocalMass.Interior LocalMass.Kato
open MassTime (radius_pos radius_one twice)
variable {P₂ : ℕ → ℝ → ℝ} {W₂ : ℕ → ℝ}

open Partial Partial.Smoothing

/-- A common majorant of the dyadic mass divided by radius to the power
minus gamma. We impose no smallness condition on its integral. -/
def MorreyTest (u : ℝ → Velocity → ℝ) (γ T : ℝ) : Prop :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ Z, Bills u γ s T (fun _ => Z)

theorem MorreyTest.left (h : MorreyTest u γ T) (b : Angular) (hγ : VerySoft γ) :
    LeftTest b γ u T := by
  obtain ⟨s,hs,Z,h⟩ := h
  have hi (y) (hy : y ∈ Icc s T) : IntervalIntegrable Z volume s y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy.1).mpr
      ((h.integrable 0).mono_set (Ioc_subset_Ioc_right hy.2))
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hi T (right_mem_Icc.mpr hs.2.le)) left_mem_uIcc
  rw [uIcc_of_le hs.2.le] at hc
  obtain ⟨d,hd,hw⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) _ (threshold_pos b hγ)
  let r := max s (T-d/2)
  have hr : r ∈ Ico s T :=
    ⟨le_max_left _ _,max_lt hs.2 (sub_lt_self _ (half_pos hd))⟩
  have ht := right_mem_Icc.mpr hs.2.le
  have he : r ∈ Icc s T := ⟨hr.1,hr.2.le⟩
  have hw' := hw T ht r he (by
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.2.le)]
    linarith only [show T-d/2 ≤ r from le_max_right _ _,hd])
  rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left (hi T ht) (hi r he),
    intervalIntegral.integral_of_le hr.2.le] at hw'
  refine ⟨r,⟨hs.1.trans hr.1,hr.2⟩,_,h.restrict hr.1 le_rfl,
    _,(le_abs_self _).trans_lt hw',fun n => ⟨n,le_rfl,?_⟩⟩
  simp [sumCost,mul_comm]

theorem morrey_of_height (hl : S.Limit φ u) (hs : s ∈ Ico (0:ℝ) T) (hM : 0 ≤ M)
    (hm : ∀ t ∈ Ioc s T, ∀ᵐ v ∂volume, u t v ≤ M) :
    MorreyTest u γ T := by
  refine ⟨s,hs,fun _ => π*4/3*M,fun _ => integrableOn_const measure_Ioc_lt_top.ne,
    fun _ => ae_of_all _ (fun _ => by positivity),fun i => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hf := hl.density _ (hs.1.trans ht.1.le)
  intro x
  have hr := radius_pos i
  have hh := integral_mono_ae (hf.integrable.integrableOn (s := closedBall x (MassTime.radius i)))
    (integrableOn_const (C := M) measure_closedBall_lt_top.ne) (ae_restrict_of_ae (hm t ht))
  rw [setIntegral_const,smul_eq_mul,volume_velocity_ball x hr.le] at hh
  refine hh.trans ?_
  rw [mul_right_comm _ _ M,← Real.rpow_natCast]
  push_cast
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr (radius_one i)
    (by linarith only [S.soft.1])) (by positivity)

theorem morrey_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2) :
    (∀ T > 0, MorreyTest u γ T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  refine ⟨fun hh => of_left hl hf hb hg hd hc (fun T ht => (hh T ht).left b S.soft),?_⟩
  rintro ⟨q,hq,_,ha⟩ T ht
  obtain ⟨B,hB⟩ := (hq T ht).2
  refine morrey_of_height hl ⟨le_rfl,ht⟩ (le_max_left (0:ℝ) B) (fun y hy => ?_)
  exact (ha y hy.1.le).mono fun v hv => hv.trans_le
    ((hB y (Ioc_subset_Icc_self hy) v).trans (le_max_right _ _))

theorem left_iff (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2) :
    (∀ T > 0, LeftTest b γ u T) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t :=
  ⟨of_left hl hf hb hg hd hc,fun h T ht =>
    ((morrey_iff hl hf hb hg hd hc).mpr h T ht).left b S.soft⟩

theorem left_chaos (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (hc : γ+ν₀ ≤ -2)
    (h : ∀ T > 0, LeftTest b γ u T) :
    UniformChaos (particles hf.slice hb.folded S.soft) u :=
  chaos hl hf hb hg hd hc ((global_iff hl hf hb hg hd hc).mpr
    (of_left hl hf hb hg hd hc h))

end CappedLoss
end FengWangKac.Boltzmann.Continuation.Viscosity
