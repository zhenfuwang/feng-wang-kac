import FengWangKac.BoltzmannHSUauLine
import FengWangKac.BoltzmannHSUajDerivative

/-! # Measurability and normalization for the family of translated tests -/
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

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
def zoom (g : Velocity → ℝ) (y v : Velocity) := g (y-v)

structure Localizer (g : Velocity → ℝ) (K L : ℝ) : Prop where
  meas : Measurable g
  probe : ∀ y, SmoothProbe (zoom g y) K L

theorem kernel_localizer (n : ℕ) (hd : 0 < δ) :
    ∃ K, Localizer (kernel (n+1) δ) K (scale (n+1) δ) := by
  obtain ⟨K,h⟩ := smooth_probe_kernel n hd
  exact ⟨K,(kernel_smooth _ _).continuous.measurable,h⟩

theorem Localizer.nonneg (hg : Localizer g K L) : 0 ≤ K := (hg.probe 0).nonneg

theorem Localizer.range (hg : Localizer g K L) (hh : Density h) (y : Velocity) :
    spread g h y ∈ Icc (0:ℝ) L := (hg.probe y).scalar_range hh

theorem joint_spread (Λ₀ : DeFinetti Y I) (hm : Measurable g) :
    Measurable (fun z : Velocity × Sample => spread g (Λ₀.f z.2) z.1) := by
  have hp : Measurable (fun z : (Velocity × Sample) × Velocity => g (z.1.1-z.2)) :=
    hm.comp (measurable_fst.fst.sub measurable_snd)
  have hq : Measurable (fun z : (Velocity × Sample) × Velocity => Λ₀.f z.1.2 z.2) :=
    Λ₀.joint.comp (measurable_fst.snd.prodMk measurable_snd)
  exact ((hp.mul hq).stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem joint_motion (Λ₀ : DeFinetti Y I) (hm : Measurable g) :
    Measurable (fun z : (Velocity × Sample) × Event =>
      motion (Λ₀.f z.1.2) (zoom g z.1.1) z.2) := by
  have hx : Measurable (fun z : (Velocity × Sample) × Event =>
      impact (zoom g z.1.1) z.2) :=
    (hm.comp (measurable_fst.fst.sub (after_meas.fst.comp measurable_snd))).sub
      (hm.comp (measurable_fst.fst.sub (before_meas.fst.comp measurable_snd)))
  exact hx.mul ((Λ₀.joint.comp (measurable_fst.snd.prodMk
    (before_meas.fst.comp measurable_snd))).mul
    (Λ₀.joint.comp (measurable_fst.snd.prodMk (before_meas.snd.comp measurable_snd))))

theorem joint_flow (Λ₀ : DeFinetti Y I) (W : Rate) (hm : Measurable g) :
    Measurable (fun z : Velocity × Sample => flow W (Λ₀.f z.2) (zoom g z.1)) := by
  letI : SFinite events := Measure.prod.instSFinite (μ := (volume : Measure Pair)) (ν := surface)
  simp only [flow_raw]
  exact (((W.measurable.comp measurable_snd).mul (joint_motion Λ₀ hm)).stronglyMeasurable.integral_prod_right'
      (ν := events)).measurable

theorem joint_observable (Λ₀ : DeFinetti Y I) (hm : Measurable g) (hf : Measurable f)
    (hχ : Continuous (Function.uncurry χ)) :
    Measurable (fun z : Velocity × Sample => χ (f z.1) (spread g (Λ₀.f z.2) z.1)) :=
  hχ.measurable.comp ((hf.comp measurable_fst).prodMk (joint_spread Λ₀ hm))

theorem average_meas (Λ₀ : DeFinetti Y I) (hm : Measurable g) (hf : Measurable f)
    (hχ : Continuous (Function.uncurry χ)) :
    Measurable (fun y => average Λ₀ (zoom g y) (χ (f y))) :=
  ((joint_observable Λ₀ hm hf hχ).stronglyMeasurable.integral_prod_right'
    (ν := Λ₀.μ)).measurable

theorem response_meas (Λ₀ : DeFinetti Y I) (W : Rate) (hm : Measurable g) (hf : Measurable f)
    (hχ : Continuous (Function.uncurry χ)) :
    Measurable (fun y => response Λ₀ (zoom g y) W (χ (f y))) :=
  (((joint_observable Λ₀ hm hf hχ).mul (joint_flow Λ₀ W hm)).stronglyMeasurable.integral_prod_right'
      (ν := Λ₀.μ)).measurable

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
