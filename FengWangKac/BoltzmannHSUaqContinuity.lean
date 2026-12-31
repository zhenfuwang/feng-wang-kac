import FengWangKac.BoltzmannHSUaqStable
import FengWangKac.BoltzmannGainTest

/-! # Strong continuity of bounded collision tests in the one-particle law -/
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
theorem pair_product_error (hg : Density g) (hh : Density h) :
    Expected volume (fun p : Pair => |product g g p - product h h p|) (2*velocityL1 g h) := by
  let d := fun v => |g v-h v|
  have hd : Integrable d := (density_difference hg hh).integrable
  have h₁ : Integrable (product d g) := hd.mul_prod hg.integrable
  have h₂ : Integrable (product h d) := hh.integrable.mul_prod hd
  have h₃ : Expected volume (product d g) (velocityL1 g h) := by
    refine ⟨h₁,?_⟩
    unfold product
    rw [Measure.volume_eq_prod,integral_prod_mul,hg.mass,mul_one]
    exact le_rfl
  have h₄ : Expected volume (product h d) (velocityL1 g h) := by
    refine ⟨h₂,?_⟩
    unfold product
    rw [Measure.volume_eq_prod,integral_prod_mul,hh.mass,one_mul]
    exact le_rfl
  have hm (f : Velocity → ℝ) (hf : Measurable f) : Measurable (product f f) :=
    (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  rw [two_mul]
  refine (h₃.add h₄).mono ((hm g hg.measurable).sub (hm h hh.measurable)).abs
    (fun _ => abs_nonneg _) (fun p => ?_)
  change |g p.1 * g p.2 - h p.1 * h p.2| ≤ d p.1 * g p.2 + h p.1 * d p.2
  rw [show g p.1*g p.2-h p.1*h p.2 =
    (g p.1-h p.1)*g p.2+h p.1*(g p.2-h p.2) by ring]
  refine (abs_add_le _ _).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hg.nonneg _),abs_of_nonneg (hh.nonneg _)]

theorem flow_difference (hw : W.pair.Bounded R) (ha : UnitTest ψ)
    (hg : Density g) (hh : Density h) :
    ‖flow W g ψ - flow W h ψ‖ ≤ R * (2 * velocityL1 g h) := by
  have hi := pair_product_error hg hh
  have hu := (source_bound hw hi.integrable (fun _ => abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hi.le hw.nonneg)
  rw [flow,flow,← integral_sub (flow_int hw hg.integrable hg.integrable ha)
    (flow_int hw hh.integrable hh.integrable ha)]
  refine (norm_integral_le_of_norm_le (hw.source hi.integrable)
    (ae_of_all _ fun e => ?_)).trans hu
  rw [← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (impact_bound ha e)).trans_eq
    (Real.norm_eq_abs _)

theorem flow_limit (hw : W.pair.Bounded R) (ha : UnitTest ψ)
    (hg : ∀ i, Density (seq i)) (hh : Density h)
    (hl : Tendsto (fun i => velocityL1 (seq i) h) atTop (𝓝 0)) :
    Tendsto (fun i => flow W (seq i) ψ) atTop (𝓝 (flow W h ψ)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun i => flow_difference hw ha (hg i) hh)
    (by simpa only [mul_zero] using (hl.const_mul 2).const_mul R)

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
