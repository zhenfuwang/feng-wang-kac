import FengWangKac.BoltzmannHSUajUpgrade

/-! # Lp temporal derivatives from strong continuity of the kinetic flux -/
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

theorem secant_l1 (H : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun r => velocityL1 (secant u t r) (flux b γ (u t)))
      (𝓝[Ici 0 \ {t}] t) (𝓝 0) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (StrongLimit.derivative H ht)
  rw [tendsto_iff_dist_tendsto_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hn : 0 ≤ r := hr.1
  have he : _root_.slope (fun z => embed (u z)) t r = embed (secant u t r) := by
    rw [slope_def_module]
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (r-t)⁻¹ (embed (u r) - embed (u t)),
      Lp.coeFn_sub (embed (u r)) (embed (u t)),ae_embed (H.density r hn).integrable,
      ae_embed (H.density t ht).integrable,ae_embed (secant_int H ht hn)] with v h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
    rfl
  rw [he,dist_embed (secant_int H ht hn) (flux_integrable (H.difference_integrable ht))]

theorem density_class (H : S.Limit φ u) (ht : 0 ≤ t) (hp : 1 ≤ p) (hu : p ≤ 3) :
    MemLp (u t) (ENNReal.ofReal p) := by
  have hd := H.density t ht
  refine lp_class hp hu hd.integrable ?_
  simp only [abs_of_nonneg (hd.nonneg _),show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (H.cubic ht).integrable

theorem point_slope [Fact (1 ≤ ENNReal.ofReal p)] (H : S.Limit φ u)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 1 ≤ p) (hu : p ≤ 3) :
    _root_.slope (fun z => point p (u z)) s t = point p (secant u s t) := by
  have hf := density_class H hs hp hu
  have hg := density_class H ht hp hu
  have hh : MemLp (secant u s t) (ENNReal.ofReal p) :=
    (hg.sub hf).const_mul (t-s)⁻¹
  rw [slope_def_module]
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (t-s)⁻¹ (point p (u t) - point p (u s)),
    Lp.coeFn_sub (point p (u t)) (point p (u s)),ae_point hg,ae_point hf,ae_point hh]
    with v h₁ h₂ h₃ h₄ h₅
  rw [h₁,h₅,Pi.smul_apply,h₂,Pi.sub_apply,h₃,h₄]
  rfl

theorem derivative_of_power [Fact (1 ≤ ENNReal.ofReal p)]
    (H : S.Limit φ u) (ht : 0 ≤ t) (hp : 1 ≤ p) (hu : p ≤ 3) (hpq : p < q)
    (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ q) K) :
    HasDerivWithinAt (fun r => point p (u r)) (point p (flux b γ (u t))) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h₁ : ∀ᶠ r in 𝓝[Ici 0 \ {t}] t, Integrable (secant u t r) ∧
      Expected volume (fun v => |secant u t r v| ^ q) K := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨secant_int H ht hr.1,secant_power H ht hr.1 (hp.trans hpq.le) h hr.2⟩
  refine (upgrade hp hpq (flux_integrable (H.difference_integrable ht)) (h _ ht) h₁
    (secant_l1 H ht)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (point_slope H ht hr.1 hp hu).symm

theorem continuous_of_power [Fact (1 ≤ ENNReal.ofReal p)]
    (H : S.Limit φ u) (hp : 1 ≤ p) (hpq : p < q)
    (h : ∀ r, 0 ≤ r → Expected volume (fun v => |flux b γ (u r) v| ^ q) K) :
    ContinuousOn (fun r => point p (flux b γ (u r))) (Ici 0) := by
  intro t ht
  refine upgrade hp hpq (flux_integrable (H.difference_integrable ht)) (h _ ht) ?_
    (StrongLimit.flux_zero H ht)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨flux_integrable (H.difference_integrable hr),h _ hr⟩

end FengWangKac.Boltzmann.Continuation.Viscosity.FluxSpace
