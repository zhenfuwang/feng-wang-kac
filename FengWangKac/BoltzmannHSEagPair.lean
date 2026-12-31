import FengWangKac.BoltzmannHSEagAction

/-! # Absolute integrability of tested collisions -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

theorem from_abs {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {V : Y → ℝ}
    (hm : Measurable V) (hi : Integrable (fun y => |V y|) μ) : Integrable V μ :=
  hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

theorem Charges.action_int (hb : Charges b ν₀ G) (hp : Probe r ψ)
    (γ : ℝ) (x : Velocity) (p : Pair) :
    Integrable (action b γ ψ x p) surface :=
  by
    have hi := (hb.action_expected hp γ x p).integrable
    refine from_abs ?_ hi
    have hm := (action_meas b γ hp x).comp
      (show Measurable (fun σ : Direction => (p,σ)) from measurable_const.prodMk measurable_id)
    simp only [Function.comp_def,Function.uncurry] at hm
    exact hm

def tested (b : Angular) (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (p : Pair) :=
  product f f p * effect b γ ψ x p

def eventsTest (b : Angular) (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (a : Event) :=
  product f f a.1 * action b γ ψ x a.1 a.2

theorem product_measurable (hf : Density f) : Measurable (product f f) :=
  (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)

theorem tested_meas (hf : Density f) (b : Angular) (γ : ℝ) (hp : Probe r ψ)
    (x : Velocity) : Measurable (tested b γ ψ f x) :=
  (product_measurable hf).mul (effect_meas b γ hp x)

theorem eventsTest_meas (hf : Density f) (b : Angular) (γ : ℝ) (hp : Probe r ψ)
    (x : Velocity) : Measurable (eventsTest b γ ψ f x) :=
  ((product_measurable hf).comp measurable_fst).mul (action_meas b γ hp x)

theorem tested_eq (b : Angular) (γ : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) (p : Pair) :
    tested b γ ψ f x p = ∫ σ, eventsTest b γ ψ f x (p,σ) ∂surface := by
  rw [tested,effect,← integral_const_mul]
  rfl

theorem eventsTest_int (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x : Velocity) :
    Integrable (eventsTest b γ ψ f x) events := by
  have hm := eventsTest_meas hf.basic b γ hp x
  refine from_abs hm ?_
  have hG := zero_le_one.trans hb.size
  have hi := (hf.fee_joint hγ).scale (div_nonneg hG hp.radius.le)
  apply (Fisher.Temporal.joint hm.abs (fun _ => abs_nonneg _) hi ?_).integrable
  filter_upwards with p
  have he := (hb.action_expected hp γ x p).scale (hf.basic.pair_nonneg p)
  simp only [eventsTest,abs_mul,abs_of_nonneg (hf.basic.pair_nonneg _)]
  exact he.trans (le_of_eq (by ring))

theorem tested_int (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x : Velocity) :
    Integrable (tested b γ ψ f x) := by
  simp_rw [show tested b γ ψ f x =
      fun p => ∫ σ, eventsTest b γ ψ f x (p,σ) ∂surface from funext (tested_eq b γ ψ f x)]
  exact (eventsTest_int hb hγ hf hp x).integral_prod_left

theorem along_partner (hb : Charges b ν₀ G) (hγ : γ = -2-2*ν₀)
    (hf : Slice f ν₀ X B P) (hp : Probe r ψ) (x w : Velocity) :
    Integrable (fun v => f v * effect b γ ψ x (v,w)) := by
  have hm : Measurable (fun v => effect b γ ψ x (v,w)) :=
    (effect_meas b γ hp x).comp (measurable_id.prodMk measurable_const)
  have hi := (hf.fee_expected hγ w).integrable.const_mul (G/r)
  refine hi.mono' (hf.basic.measurable.mul hm).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf.basic.nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hb.effect_bound hp γ x _) (hf.basic.nonneg v)).trans_eq ?_
  rw [show fee γ (w,v) = fee γ (v,w) from congrArg (· ^ (γ+1)) (norm_sub_rev w v)]
  ring

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
