import FengWangKac.BoltzmannLocalDrift

/-! # Recovery of the time primitive by testing against arbitrary measurable sets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Uniformization.Local
open JointEntropyPair Sharp Sharp.Rosenthal Sums

variable {n j : ℕ} {W : Rate} {a A c C B D d K L M R T r s t : ℝ}
variable {u : ℝ → Velocity → ℝ} {f g ψ : Velocity → ℝ} {v w : Velocity}
variable {P J : Pair → ℝ} {p : Pair} {μ ν : Measure Velocity}
variable {ρ : ℕ → Measure Velocity} {F : ℕ → Velocity → ℝ}
variable {H : Set Velocity} {S : Set Pair} {σ : Direction}

namespace Path

variable (h : Path W L f u T c C a A)
include h

theorem tested_integral (hw : Clock W L) (ht : t ∈ Icc 0 T)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * ∫ r in (0:ℝ)..t, Q W (u r) (u r) v) =
      ∫ v, ψ v * (u t v - u 0 v) := by
  have hi := h.tested hw ht hm hu
  let F (r : ℝ) (v : Velocity) := ψ v * Q W (u r) (u r) v
  have hg : IntervalIntegrable (fun r => ∫ v, F r v) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr hi.integral_prod_left
  have hd (r : ℝ) (hr : r ∈ Icc 0 t) :=
    (h.derivative hw (t := r) ⟨hr.1,hr.2.trans ht.2⟩ hm hu).mono
      (Icc_subset_Icc_right ht.2)
  have he : (∫ r in (0:ℝ)..t, ∫ v, F r v) =
      (∫ v, ψ v * u t v) - ∫ v, ψ v * u 0 v := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (fun r hr => (hd r hr).continuousWithinAt) ?_ hg
    exact fun r hr => (hd r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  have hj (s) (hs : s ∈ Icc 0 T) : Integrable (fun v => ψ v * u s v) :=
    (h.curve.density s hs).integrable.bdd_mul hm.aestronglyMeasurable ⟨B,hu⟩
  rw [intervalIntegral.integral_of_le ht.1,integral_integral_swap (f := F) hi,
    ← integral_sub (hj t ht) (hj 0 (left_mem_Icc.mpr h.time.le))] at he
  simpa only [F,intervalIntegral.integral_of_le ht.1,integral_const_mul,mul_sub] using he

theorem fixed_integral (hw : Clock W L) (ht : t ∈ Icc 0 T) :
    ∀ᵐ v ∂volume, u t v = u 0 v + ∫ r in (0:ℝ)..t, Q W (u r) (u r) v := by
  have hi : Integrable (fun v => ∫ r in (0:ℝ)..t, Q W (u r) (u r) v) := by
    simp_rw [intervalIntegral.integral_of_le ht.1]
    exact (h.rate_int hw ht).integral_prod_right
  have hj := (h.curve.density t ht).integrable.sub
    (h.curve.density 0 (left_mem_Icc.mpr h.time.le)).integrable
  suffices he : (fun v => ∫ r in (0:ℝ)..t, Q W (u r) (u r) v) =ᵐ[volume]
      (fun v => u t v - u 0 v) by
    filter_upwards [he] with v hv
    exact (add_eq_of_eq_sub' hv).symm
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi hj ?_
  intro H hm _
  have hs := h.tested_integral hw ht (Matching.mark_meas hm) (Packets.mark_norm H)
  have he (φ : Velocity → ℝ) : (∫ v, Matching.mark H v * φ v) = ∫ v in H, φ v := by
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ H <;> simp [hv,Matching.mark]
  rwa [he,he] at hs

end Path

end Uniformization.Local

end FengWangKac.Boltzmann
