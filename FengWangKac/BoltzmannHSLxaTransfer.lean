import FengWangKac.BoltzmannHSLxaUpper

/-! # Continuity of thermal entropy and quadratic moments under uniform site costs -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {R₁ : Ω → Velocity → ℝ} {S₁ : ℕ → Ω → Velocity → ℝ}
variable {J₁ : Ω → ℝ} {J₂ : ℕ → Ω → ℝ}

open Continuation
variable {seq : ℕ → Velocity → ℝ}
variable {T₀ M₀ : ℝ} {w₀ : Velocity} {J₀ : ℕ → ℝ}

theorem site_entropy_limit (hδ : 0 < δ) (hT : 0 < T₀) (w : Velocity)
    (hg : ∀ n, Site (seq n) (J₀ n) δ) (hb : ∀ n, siteCost (seq n) (J₀ n) δ ≤ M)
    (hf : Density f₁) (ht : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (f₁ v))) :
    Tendsto (fun n => velocityEntropy (seq n) (thermal T₀ w)) atTop
      (𝓝 (velocityEntropy f₁ (thermal T₀ w))) := by
  let G := thermal T₀ w
  have hp := thermal_density hT w
  obtain ⟨K,hK,hm⟩ := site_budget
  suffices h : Transfer volume (fun n v => seq n v + G v)
      (fun n => siteWeight (seq n) δ) (fun n v => seq n v * log (seq n v / G v))
      (fun v => f₁ v + G v) (siteWeight f₁ δ) (fun v => f₁ v * log (f₁ v / G v))
      (1+1) (K*M) from h.integral_limit
  refine ⟨fun n => (hg n).density.integrable.add'' hp.integrable,?_,
    fun n => (hm (seq n) (J₀ n) δ (hg n)).trans (mul_le_mul_of_nonneg_left (hb n) hK.le),
    fun n => (hg n).weight_nonneg,fun n => (hg n).entropy_integrable hδ hT w,?_,?_,
    hf.integrable.add'' hp.integrable,?_⟩
  · intro n
    rw [integral_add (hg n).density.integrable hp.integrable,(hg n).density.mass,hp.mass]
  · intro ε hε
    obtain ⟨A,_,ha⟩ := thermal_price hδ hε hT w
    exact ⟨A,fun n v => ha v _ ((hg n).density.nonneg v)⟩
  · filter_upwards [ht] with v hv
    refine ⟨hv.add_const _,(hv.mul hv.sqrt).add (hv.const_mul _),?_⟩
    have he (x : ℝ) : x * log (x / G v) = log x * x - x * log (G v) := by
      by_cases hx : x = 0
      · simp [hx]
      rw [log_div hx (hp.pos v).ne']
      ring
    simp_rw [he]
    exact ((entropy_continuous _).tendsto.comp hv).sub (hv.mul_const _)
  rw [integral_add hf.integrable hp.integrable,hf.mass,hp.mass]

theorem Site.test (hg : Site g₁ I δ) (hδ : 0 < δ) (hp : QuadraticTest j₁ K) :
    Integrable (fun v => j₁ v * g₁ v) := by
  obtain ⟨A,_,ha⟩ := quadratic_price hδ one_pos K
  refine ((hg.density.integrable.const_mul A).add'' hg.moment).mono'
    (hp.measurable.mul hg.density.measurable).aestronglyMeasurable (ae_of_all _ fun v => ?_)
  rw [norm_mul,Real.norm_of_nonneg (hg.density.nonneg v)]
  have hl := (hp.bound v).trans (ha v)
  rw [one_mul] at hl
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hl (hg.density.nonneg v)

theorem site_test_limit (hδ : 0 < δ)
    (hg : ∀ n, Site (seq n) (J₀ n) δ) (hb : ∀ n, siteCost (seq n) (J₀ n) δ ≤ M)
    (hf : Density f₁) (ht : ∀ᵐ v ∂volume, Tendsto (fun n => seq n v) atTop (𝓝 (f₁ v)))
    (hp : QuadraticTest j₁ K) :
    Integrable (fun v => j₁ v * f₁ v) ∧
    Tendsto (fun n => ∫ v, j₁ v * seq n v) atTop (𝓝 (∫ v, j₁ v * f₁ v)) := by
  suffices h : Transfer volume seq (fun n v => bracket v^(2+δ) * seq n v)
      (fun n v => j₁ v * seq n v) f₁ (fun v => bracket v^(2+δ) * f₁ v)
      (fun v => j₁ v * f₁ v) 1 M from ⟨h.integrable,h.integral_limit⟩
  refine ⟨fun n => (hg n).density.integrable,fun n => (hg n).density.mass,
    fun n => (hg n).moment_le.trans (hb n),fun n => (hg n).moment_nonneg,
    fun n => (hg n).test hδ hp,?_,?_,hf.integrable,hf.mass⟩
  · intro ε hε
    obtain ⟨A,_,ha⟩ := quadratic_price hδ hε K
    refine ⟨A,fun n v => ?_⟩
    rw [abs_mul,abs_of_nonneg ((hg n).density.nonneg v),← Real.norm_eq_abs,
      ← mul_assoc ε,← add_mul]
    exact mul_le_mul_of_nonneg_right ((hp.bound v).trans (ha v)) ((hg n).density.nonneg v)
  exact ht.mono fun _ hv => ⟨hv,hv.const_mul _,hv.const_mul _⟩

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
