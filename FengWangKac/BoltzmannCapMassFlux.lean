import FengWangKac.BoltzmannCapMassLower
import FengWangKac.BoltzmannHSUaqShift
import FengWangKac.BoltzmannHSEarDerivative

/-! # Identification of the collision drift for viscosity limits -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

open Comparison

theorem test_int (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hν : ν₀ < 1) (ht : 0 ≤ t) (hr : 0 < r) (x : Velocity) :
    Integrable (test (u t) x r) (full b γ).law := by
  have hf := hl.density t ht
  have hh := inverse_of_limit hl ht
  have hI : 0 ≤ Fisher.information f :=
    (integral_nonneg (fun v => mul_nonneg (inverse_nn (v-0)) (hf.nonneg v))).trans
      (hh 0).le
  have hd := displacement_bound hf S.soft hh hI (Appendix.ClassicalUpgrade.firstMoment hb hν)
  have hm : Measurable (test (u t) x r) :=
    ((product_measurable hf).comp measurable_fst).mul (move_meas (probe_cap hr) x)
  refine (hd.integrable.const_mul (2/r)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun e => ?_)
  have h₀ : 0 ≤ product (u t) (u t) e.1 := mul_nonneg (hf.nonneg _) (hf.nonneg _)
  rw [test,Real.norm_eq_abs,abs_mul,abs_of_nonneg h₀]
  have he := (probe_cap hr).lip ((after e).1-x) ((before e).1-x)
  rw [sub_sub_sub_cancel_right,norm_sub_rev] at he
  exact (mul_le_mul_of_nonneg_left he h₀).trans_eq (by unfold displacement before; ring)

theorem flux_test (hi : Integrable (test f x r) (full b γ).law)
    (hd : Integrable (Viscosity.difference f) (full b γ).law) (hr : 0 < r) :
    sample (cap r) (flux b γ f) x = motion b γ f x r := by
  let F := fun p q : Pair => cap r (p.1-x)*(product f f q-product f f p)
  let H := fun p q : Pair => product f f p*(cap r (q.1-x)-cap r (p.1-x))
  have hm : Measurable (fun v => cap r (v-x)) :=
    (probe_cap hr).cont.measurable.comp (measurable_id.sub measurable_const)
  have hu (v) : ‖cap r (v-x)‖ ≤ 1 := (Real.norm_eq_abs _).trans_le ((probe_cap hr).bound _)
  have ha : Measurable (fun a : Event => cap r ((before a).1-x)) := hm.comp measurable_fst.fst
  have hF : Integrable (fun a => F (before a) (after a)) (full b γ).law :=
    hd.bdd_mul ha.aestronglyMeasurable ⟨1,fun _ => hu _⟩
  have hH : Integrable (fun a => H (before a) (after a)) (full b γ).law := hi
  rw [sample,flux_eq,collision_test hd hm hu]
  have h₁ : (∫ a, F (before a) (after a) ∂(full b γ).law) =
      ∫ a, full b γ a * F (before a) (after a) ∂events := (full b γ).pair.law_integral _
  change (∫ a, full b γ a * F (before a) (after a) ∂events) =
    ∫ a, H (before a) (after a) ∂(full b γ).law
  exact h₁.symm.trans (LocalMass.balance hF hH (fun p q => by unfold F H; ring))

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
