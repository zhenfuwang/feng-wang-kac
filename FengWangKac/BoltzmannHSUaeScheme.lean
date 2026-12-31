import FengWangKac.BoltzmannHSUaeIntervals
import FengWangKac.BoltzmannSoftReference

/-! # Removal of the auxiliary thermal density at each approximation index -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



def window (T : ℝ) := (volume.restrict (Ioo 0 T)).prod (volume : Measure Velocity)

def action (q u : ℝ → Velocity → ℝ) (z : ℝ × Velocity) :=
  |rateChange (q z.1) (u z.1) z.2|

theorem action_meas {q : ℝ → Velocity → ℝ}
    (hq : Measurable (Function.uncurry q)) (hu : Measurable (Function.uncurry u)) :
    Measurable (action q u) := (((hq.pow_const 2).div hu).abs)

theorem window_time (T : ℝ) : ∀ᵐ z ∂window T, z.1 ∈ Ioo (0:ℝ) T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)

theorem frozen_energy (H : Motion b γ u g T δ K R)
    (hm : Measurable (Function.uncurry (freeze u T))) :
    Expected (window T)
      (action (velocity b γ (freeze u T)) (regularize (freeze u T) g δ)) (integratedCost R T) := by
  have hr : Measurable (Function.uncurry (regularize (freeze u T) g δ)) :=
    (measurable_const.mul hm).add (measurable_const.mul (H.measurable.comp measurable_snd))
  refine Temporal.joint (action_meas (measurable_softQ b γ hm) hr)
    (fun _ => abs_nonneg _) H.integrated ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have he (v : Velocity) :
      action (velocity b γ (freeze u T)) (regularize (freeze u T) g δ) (t,v) =
        rateChange (velocity b γ u t) (regularize u g δ t) v := by
    simp only [action,velocity,regularize,freeze_eq _ (Ioo_subset_Icc_self ht)]
    exact abs_of_nonneg (rate_nonneg (H.positive' ht) _ _)
  simp only [he]
  exact ⟨H.rate_int ht,le_rfl⟩

theorem remove_regularization (hm : Measurable (Function.uncurry (freeze u T)))
    (h : ∀ᶠ δ : ℝ in 𝓝[>] 0, Motion b γ u g T δ K R) :
    Expected (window T) (action (velocity b γ u) u) (integratedCost R T) := by
  obtain ⟨x,hx⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hx.eventually h)
  have hh (k) := hn (k+n) (by omega)
  have hl : Tendsto (fun k => x (k+n)) atTop (𝓝 0) :=
    (hx.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat n)
  refine expected_limit (fun k => frozen_energy (hh k) hm)
    (fun _ _ => abs_nonneg _) ?_
  filter_upwards [window_time T] with z hz
  have ho : 0 < u z.1 z.2 := ((hh 0).positive hz).pos z.2
  have he : Tendsto (fun k => mix (x (k+n)) (u z.1) g z.2) atTop (𝓝 (u z.1 z.2)) := by
    simpa only [sub_zero,one_mul,zero_mul,add_zero] using
      ((tendsto_const_nhds (x := (1:ℝ))).sub hl |>.mul_const (u z.1 z.2)).add
        (hl.mul_const (g z.2))
  simp only [action,regularize,velocity,freeze_eq _ (Ioo_subset_Icc_self hz)]
  exact (tendsto_const_nhds.div he ho.ne').abs

theorem scheme_energy (S : Scheme b γ f) (hT : 0 < T) :
    ∃ K > (0:ℝ), ∀ n, Expected (window T)
      (action (velocity (S.law n) (exponent γ n) (S.path n)) (S.path n)) K := by
  obtain ⟨R,hR,h⟩ := scheme_motion S hT
  refine ⟨integratedCost R T,integratedCost_pos hR hT,fun n => ?_⟩
  obtain ⟨_,_,h₀⟩ := h n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T hT.le
  exact remove_regularization hu.curve.measurable h₀

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
