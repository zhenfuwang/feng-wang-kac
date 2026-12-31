import FengWangKac.BoltzmannHSLrPrices

/-! # Invariant translated velocity pairs along every spherical orbit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


def radialPairs (γ : ℝ) : Measure Pair :=
  volume.withDensity (fun p => ENNReal.ofReal (speed p ^ γ))

theorem radialPairs_meas (γ : ℝ) :
    Measurable (fun p => ENNReal.ofReal (speed p ^ γ)) :=
  (continuous_speed.measurable.pow_const γ).ennreal_ofReal

theorem radialPairs_preserving (γ : ℝ) :
    MeasurePreserving (fun p : Pair => (p.1+p.2,p.2))
      ((powerLaw γ).prod volume) (radialPairs γ) := by
  have hh : MeasurePreserving (fun p : Pair => (p.1+p.2,p.2))
      (volume.prod volume) (volume.prod volume) := measurePreserving_add_prod _ _
  have hz : Measurable (fun z : Velocity => ENNReal.ofReal (‖z‖^γ)) :=
    (measurable_id.norm.pow_const _).ennreal_ofReal
  refine ⟨hh.measurable,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hh.measurable,radialPairs,lintegral_withDensity_eq_lintegral_mul _
    (radialPairs_meas γ) hF,powerLaw,prod_withDensity_left hz,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z : Pair => ENNReal.ofReal (‖z.1‖^γ)) from hz.comp measurable_fst)
      (show Measurable (fun p : Pair => F (p.1+p.2,p.2)) from hF.comp hh.measurable)]
  refine Eq.trans ?_ (hh.lintegral_comp ((radialPairs_meas γ).mul hF))
  apply lintegral_congr
  intro p
  simp only [Pi.mul_apply,speed,relative,add_sub_cancel_right]

def orbit (s : ℝ) (z : Spin × Velocity) : Pair :=
  (z.2 + kick s z.1,partner z.2 z.1 - kick s z.1)

theorem orbit_meas : Measurable (Function.uncurry orbit) := by
  have hc : Continuous (Function.uncurry orbit) := by
    unfold Function.uncurry orbit
    fun_prop
  exact hc.measurable

theorem orbit_zero (z : Spin × Velocity) : orbit 0 z = (z.2,partner z.2 z.1) := by
  simp [orbit,kick]

theorem orbit_preserving (γ s : ℝ) :
    MeasurePreserving (orbit s) ((spinLaw γ).prod volume) (radialPairs γ) := by
  have hm : Measurable (Function.uncurry fun x : Spin =>
      fun v : Velocity => v + (-(spoke x 0) - kick s x)) := by
    apply Continuous.measurable
    unfold Function.uncurry
    fun_prop
  have hp := (spinLaw_preserving γ s).skew_product (μc := volume) (μd := volume) hm
    (ae_of_all _ fun x => (measurePreserving_add_right volume (-(spoke x 0)-kick s x)).map_eq)
  have he := (radialPairs_preserving γ).comp hp
  convert he using 1
  funext z
  simp only [orbit,Function.comp_apply,kick,partner]
  congr 1 <;> module

def orbitChange (s : ℝ) (f : Velocity → ℝ) (z : Spin × Velocity) :=
  product f f (orbit s z) - product f f (orbit 0 z)

theorem orbitChange_eq (s : ℝ) (f : Velocity → ℝ) (z : Spin × Velocity) :
    orbitChange s f z = Decay.spinChange f z.2 s z.1 := by
  rw [orbitChange,orbit_zero]
  rfl

end Continuation.Viscosity
end FengWangKac.Boltzmann
