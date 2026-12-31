import FengWangKac.BoltzmannHSUaqRough

/-! # Expected first-particle displacement under rough collision laws -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open Fluctuation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
theorem rough_kinetic (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H)
    (v : Velocity) : Expected volume (fun w => speed (v,w)^γ * speed (v,w)*h w) (1+H) := by
  have h₀ : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  have hm := hh.measurable
  refine (h₀.add (hi v)).mono (by unfold speed relative; fun_prop)
    (fun w => mul_nonneg (mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (speed_nonneg _))
      (hh.nonneg w)) (fun w => ?_)
  rw [show speed (v,w) = speed (w,v) from speed_swap (w,v)]
  simpa only [add_mul,one_mul] using
    mul_le_mul_of_nonneg_right (speed_shift hγ (w-v)) (hh.nonneg w)

open TimeScore

theorem radial_cost (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H) (hH : 0 ≤ H) :
    Expected (radialPairs γ) (fun p => speed p * product h h p) (1+H) := by
  rw [radial_expected,Measure.volume_eq_prod]
  have hm : Measurable (product h h) :=
    (hh.measurable.comp measurable_fst).mul (hh.measurable.comp measurable_snd)
  have h₀ : Expected volume h 1 := ⟨hh.integrable,hh.mass.le⟩
  refine Temporal.joint ((continuous_speed.measurable.pow_const γ).mul
    (continuous_speed.measurable.mul hm))
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (mul_nonneg
      (speed_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))))
    ((h₀.scale (by positivity : 0 ≤ 1+H)).trans (mul_one _).le) (ae_of_all _ fun v => ?_)
  rw [mul_comm]
  convert (rough_kinetic hh hγ hi v).scale (hh.nonneg v) using 1
  funext w
  simp only [product]
  ring

def displacement (h : Velocity → ℝ) (e : Event) :=
  ‖(before e).1 - (after e).1‖ * product h h (before e)

theorem displacement_meas (hm : Measurable h) : Measurable (displacement h) :=
  (measurable_fst.fst.sub after_meas.fst).norm.mul
    ((hm.comp before_meas.fst).mul (hm.comp before_meas.snd))

theorem displacement_nn (hh : Density h) (e : Event) : 0 ≤ displacement h e :=
  mul_nonneg (norm_nonneg _) (mul_nonneg (hh.nonneg _) (hh.nonneg _))

theorem displacement_bound (hh : Density h) (hγ : VerySoft γ) (hi : InverseBound h H)
    (hH : 0 ≤ H) (hb : FirstMoment b) :
    Expected (full b γ).law (displacement h) ((1+H)*moment b) := by
  have hm := displacement_meas hh.measurable
  refine sample_expected hb γ hm (displacement_nn hh) (fun s hs => ?_)
  have hx := (orbit_cost (radial_cost hh hγ hi hH) 0).scale hs.1.le
  have hμ : Measurable (fun z : Spin × Velocity => eventAt z.2 s z.1) :=
    sample_measurable.comp ((measurable_snd.prodMk measurable_const).prodMk measurable_fst)
  refine (hx.trans (mul_comm _ _).le).mono_ae (hm.comp hμ)
    (ae_of_all _ fun _ => displacement_nn hh _) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
  have hp : 0 ≤ product h h (before (eventAt z.2 s z.1)) :=
    mul_nonneg (hh.nonneg _) (hh.nonneg _)
  exact (mul_le_mul_of_nonneg_right (sample_shift z hz hs) hp).trans_eq
    (by rw [sample_before,mul_assoc])

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
