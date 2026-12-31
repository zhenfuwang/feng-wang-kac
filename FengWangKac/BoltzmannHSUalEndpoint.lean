import FengWangKac.BoltzmannHSUalMean

/-! # Almost everywhere differentiability in the endpoint velocity space -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {I α Q₀ q p x y z F G r₀ : ℝ}
variable {X : Spin}
variable {P : Spin × Velocity → ℝ}
open Fisher.Temporal.Dual

variable {Z Φ : ℝ → ℝ}

open Fisher.LocalCap

theorem derivative_when [Fact (1 ≤ ENNReal.ofReal p)]
    (H : S.Limit φ u) (ht : 0 ≤ t) (hp : 1 ≤ p) (hu : p ≤ 3)
    (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K)
    (hd : HasDerivWithinAt (primitiveCost b γ p u) (cost b γ p u t) (Ici 0) t) :
    HasDerivWithinAt (fun r => point p (u r)) (point p (flux b γ (u t))) (Ici 0) t := by
  let l := 𝓝[Ici 0 \ {t}] t
  have h₁ : ∀ᶠ r in l, Integrable (secant u t r) ∧
      Integrable (fun v => |secant u t r v| ^ p) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨secant_int H ht hr.1,(secant_power H ht hr.1 hp h hr.2).integrable⟩
  have h₂ (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ r in l, (∫ v, |secant u t r v| ^ p) ≤ (∫ v, |flux b γ (u t) v|^p) + ε := by
    have hz := hasDerivWithinAt_iff_tendsto_slope.mp hd
    filter_upwards [hz.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)),self_mem_nhdsWithin]
      with r hr hr'
    exact (secant_budget H ht hr'.1 hp h hr'.2).le.trans hr.le
  have hp' : 0 < p := by linarith
  have hi := flux_integrable (H.difference_integrable ht)
  have h₃ := (h _ ht).integrable
  have h₄ := attained_integral hp' hi h₃ h₁ h₂ (secant_l1 H ht)
  have h₅ := ((Real.continuousAt_rpow_const 0 p⁻¹
    (Or.inr (inv_nonneg.mpr hp'.le))).tendsto).comp h₄
  simp only [Real.zero_rpow (inv_pos.mpr hp').ne',Function.comp_def] at h₅
  rw [hasDerivWithinAt_iff_tendsto_slope,tendsto_iff_dist_tendsto_zero]
  refine h₅.congr' ?_
  filter_upwards [h₁,self_mem_nhdsWithin] with r hr hr'
  rw [point_slope H ht hr'.1 hp hu,dist_point hp' (lp_class hp le_rfl hr.1 hr.2)
    (lp_class hp le_rfl hi h₃)]

theorem derivative_window [Fact (1 ≤ ENNReal.ofReal p)]
    (H : S.Limit φ u) (hp : 1 ≤ p) (hu : p ≤ 3)
    (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ p) K) (hT : 0 < T) :
    ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) T),
      HasDerivAt (fun r => point p (u r)) (point p (flux b γ (u t))) t := by
  have hi : IntervalIntegrable (cost b γ p u) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr (cost_int H le_rfl h T)
  have ha := hi.ae_hasDerivAt_integral
  rw [uIcc_of_le hT.le] at ha
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae ha] with t ht hd
  have hh := hd (Ioo_subset_Icc_self ht) 0 (left_mem_Icc.mpr hT.le)
  exact (derivative_when H ht.1.le hp hu h hh.hasDerivWithinAt).hasDerivAt (Ici_mem_nhds ht.1)

theorem endpoint_derivative (H : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) :
    let p := 3/(-1-γ)
    letI := normed (endpoint_range S.soft).1
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      HasDerivAt (fun r => point p (u r)) (point p (flux b γ (u t))) t := by
  letI := normed (endpoint_range S.soft).1
  obtain ⟨hp,hu⟩ := endpoint_range S.soft
  have hi (n : ℕ) := (ae_restrict_iff' measurableSet_Ioo).mp
    (derivative_window H hp hu (fun t ht => endpoint H ht hb hc)
      (show 0 < (n:ℝ)+1 by positivity))
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hi] with t ht ht'
  obtain ⟨n,hn⟩ := exists_nat_gt t
  exact ht n ⟨ht',by linarith⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
