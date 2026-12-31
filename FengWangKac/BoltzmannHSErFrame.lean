import FengWangKac.BoltzmannHSEqTranslate

/-! # Signed bilinear angular decomposition -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
def hit (f g : Velocity → ℝ) (v : Velocity) (p : Impact) :=
  mirrorSum (product f g) (v,p.1) p.2

theorem hit_meas (hf : Continuous f) (hg : Continuous g) (v : Velocity) :
    Measurable (hit f g v) := by
  have hp : Continuous (product f g) := (hf.comp continuous_fst).mul (hg.comp continuous_snd)
  have he := (mirror_event_meas (F := product f g) hp.measurable).comp (fixFirst_meas v)
  simpa only [hit,Function.comp_def,Function.uncurry_apply_pair,fixFirst] using he

theorem hit_int (hf : Second 8 f L) (hg : Second 8 g M) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) :
    Integrable (fun p => partnerRate b γ v p * hit f g v p) (volume.prod surface) := by
  have hm := (measurable_partnerRate b γ v).mul (hit_meas hf.continuous hg.continuous v)
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun w => hf.flux_int (k := 4) hg hb (fun _ => le_rfl) (v,w),?_⟩
  refine ((radial_int (k := 4) le_rfl hγ v).integrable.const_mul
    (L*M*tail 4 v*(10*b.betaTwo))).mono'
    hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact hf.flux_average (k := 4) hg hb hγ (fun _ => le_rfl) (v,w)

def exchange (f g : Velocity → ℝ) (v : Velocity) (s : ℝ) (X : Spin) :=
  f (v+kick s X) * g (partner v X - kick s X) - f v * g (partner v X)

def pairAngle (γ : ℝ) (f g : Velocity → ℝ) (v : Velocity) (s : ℝ) :=
  ∫ X, exchange f g v s X + exchange f g v (-s) X ∂spinLaw γ

theorem hit_draw (f g : Velocity → ℝ) (v : Velocity) (s : ℝ) (hj : 0 < J.1) :
    hit f g v (draw v s J) = exchange f g v s J + exchange f g v (-s) J := by
  rw [hit,mirrorSum,reflected_draw v s hj,draw_outgoing v s hj]
  have he := draw_outgoing v (-s) hj
  rw [draw_partner] at he
  rw [draw_partner,he]
  rfl

theorem pairAngle_eq (γ : ℝ) (f g : Velocity → ℝ) (v : Velocity) (s : ℝ) :
    (∫ X, hit f g v (impactMap v (X,s)) ∂spinLaw γ) = pairAngle γ f g v s := by
  refine integral_congr_ae ?_
  filter_upwards [spinLaw_pos γ] with X hx
  exact hit_draw f g v s hx

theorem frame (hf : Second 8 f L) (hg : Second 8 g M) (hb : b.Folded)
    (hγ : VerySoft γ) (v : Velocity) :
    Integrable (pairAngle γ f g v) (angleMeasure b) ∧
    2 * Decay.collision (full b γ) f g v = ∫ s, pairAngle γ f g v s ∂angleMeasure b := by
  have hm := hit_meas hf.continuous hg.continuous v
  have hi := hit_int hf hg hb hγ v
  have hj := (impact_integrable b γ v hm).mpr hi
  have he := impact_integral b γ v hm
  rw [integral_prod_symm _ hj,integral_prod _ hi] at he
  simp_rw [pairAngle_eq] at he
  have hu := hj.integral_prod_right
  simp_rw [pairAngle_eq] at hu
  refine ⟨hu,?_⟩
  rw [he,Decay.collision]
  simp_rw [Decay.paired,integral_const_mul]
  rw [← mul_assoc,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
  rfl


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
