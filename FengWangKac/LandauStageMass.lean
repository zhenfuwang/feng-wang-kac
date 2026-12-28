import FengWangKac.LandauStageTest

/-! # Conservation of mass on the stopped trajectory -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

open WeakTimeMass MomentGrowth

theorem Flow.mass (h : Flow S u σ) (hi : InitialDensity a (u 0))
    (hu : ∃ A > 0, ∃ α > 0, ∀ t, 0 ≤ t → ∀ v, u t v ≤ A * exp (-α * ‖v‖ ^ 2))
    (T : ℝ) (hT : 0 ≤ T) (hTS : T ≤ S) :
    (∫ v, u T v) = 1 := by
  rcases hT.eq_or_lt with rfl | hT
  · exact hi.mass
  obtain ⟨A,hA,α,hα,hg⟩ := hu
  have hc := h.continuous_mass hα hg
  obtain ⟨C,_,hb⟩ := action_bound (fluxCutoff_smooth 2) baseCutoff_compact
    (show 0 ≤ A * exp (α / 3) / (α / 3) by positivity)
    (show 0 < 2 * (α / 3) by positivity)
  let G := fun v : Velocity => A * exp (-α * ‖v‖ ^ 2)
  have hint : Integrable G := (gaussian_integrable_velocity hα).const_mul A
  have hl : truncatedMass u T 0 = truncatedMass u 0 0 := by
    refine WeakTimeMass.limit hc hT.le (C := C) (K := ∫ v, G v) (fun r hr hr' => ?_)
    refine scalar_change hT (time_section hc T r) ?_
    intro s hs'
    have hg' := hg s hs'.1.le
    have hw := weight_of_upper (h.slice s hs'.1.le) (h.nonneg s hs'.1.le) hA hα hg'
    refine ⟨_,h.compact_test (hs'.2.le.trans hTS) hs'.1 hw (MomentGrowth.cutoff_smooth r) (massCutoff_compact hr),?_⟩
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hint.const_mul _)
    filter_upwards with v
    rw [norm_mul,Real.norm_of_nonneg (h.nonneg s hs'.1.le v),mul_comm (u s v)]
    exact mul_le_mul (hb _ hw v _ (h.factor s hs'.1 v) r hr hr') (hg' v)
      (h.nonneg s hs'.1.le v) (by positivity)
  simpa only [truncatedMass,massCutoff_zero,one_mul,hi.mass] using hl

theorem mass (Z : Extraction a B T f) (ht : t ∈ Ico 0 Z.τ) : (∫ v, Z.u t v) = 1 := by
  obtain ⟨S,hS,he⟩ := exists_between ht.2
  obtain ⟨W⟩ := restrict Z (ht.1.trans_lt hS) he
  rw [← W.agree t hS.le]
  exact W.flow.mass W.density W.upper t ht.1 hS.le

theorem Run.mass (W : Run Z S) (t : ℝ) (ht : 0 ≤ t) : (∫ v, W.u t v) = 1 := by
  obtain ⟨s,hs,he⟩ := W.values t ht
  rw [he]
  exact Stage.mass Z hs

end Stage

end Landau

end FengWangKac
