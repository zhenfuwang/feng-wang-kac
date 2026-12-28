import FengWangKac.LandauStageGradient

/-! # Conjugation of the differentiated equation on a finite interval -/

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

namespace Flow
variable {g : ℝ → Velocity → ℝ}

/-- Multiplication by the solution transfers the differentiated quotient
to the equation with reaction term. -/
theorem higher_product (h : Flow S u σ) (ht : 0 < t) (hts : t ≤ S)
    (hg : ContDiff ℝ (1 + 1) (g t)) (dg : DifferentiableAt ℝ (fun s => g s v) t) :
    higherOperator (σ t v) (8 * π * u t v) (fun s x => u s x * g s x) t v =
      u t v * scoreOperator (σ t v) (logGradient (u t) v) g t v := by
  have h1 := h.space t ht
  have h2 := h.time t ht v
  have hb : frameBilinear (σ t v) (_root_.gradient (u t) v) (_root_.gradient (g t) v) =
      u t v * frameBilinear (σ t v) (logGradient (u t) v) (_root_.gradient (g t) v) := by
    rw [gradient_eq_density_smul_logGradient (h1.differentiable (by simp)) (h.pos t ht.le)]
    simp only [frameBilinear, real_inner_smul_left, Finset.mul_sum, mul_assoc]
  unfold higherOperator scoreOperator
  rw [deriv_fun_mul h2 dg, frameLaplacian_mul h1 hg, hb, h.equation t ht hts]
  ring

theorem higher_conjugate (h : Flow S u σ) (ht : 0 < t) (hts : t ≤ S)
    (hp : ∀ x, 0 < u t x)
    (hg : ContDiff ℝ (1 + 1) (g t)) (dg : DifferentiableAt ℝ (fun s => g s v) t) :
    higherOperator (σ t v) (8 * π * u t v) g t v =
      u t v * scoreOperator (σ t v) (logGradient (u t) v)
        (fun s x => g s x / u s x) t v := by
  have hsp := hg.div (h.space t ht) fun x => (hp x).ne'
  have htime := dg.div (h.time t ht v) (hp v).ne'
  have hh := h.higher_product (g := fun s x => g s x / u s x) ht hts hsp htime
  have hs : (fun x => u t x * (g t x / u t x)) = g t :=
    funext fun x => mul_div_cancel₀ _ (hp x).ne'
  have hh' : (fun s => u s v * (g s v / u s v)) =ᶠ[𝓝 t] fun s => g s v := by
    filter_upwards [(h.time t ht v).continuousAt.eventually_ne (hp v).ne'] with s hs'
    exact mul_div_cancel₀ _ hs'
  simp only [higherOperator, hs, hh'.deriv_eq, mul_div_cancel₀ _ (hp v).ne'] at hh
  exact hh

/-- The exact identity for a single ordered derivative, valid also for a
general test g with two spatial derivatives and one time derivative. -/
theorem higher_quotient (h : Flow S u σ) (ht : 0 < t) (hts : t ≤ S)
    (hp : ∀ x, 0 < u t x)
    (hg : ContDiff ℝ (1 + 1) (g t)) (dg : DifferentiableAt ℝ (fun s => g s v) t) :
    higherOperator (σ t v) (8 * π * u t v) (fun s x => g s x ^ 2 / u s x) t v =
      -2 / u t v * frameQuadratic (σ t v) (higherTheta (u t) (g t) v) +
      2 / u t v * g t v * higherOperator (σ t v) (8 * π * u t v) g t v := by
  let q := fun s x => g s x / u s x
  have hs : ContDiff ℝ (1 + 1) (q t) := hg.div (h.space t ht) fun x => (hp x).ne'
  have hd : DifferentiableAt ℝ (fun s => q s v) t := dg.div (h.time t ht v) (hp v).ne'
  have hsp : ContDiff ℝ (1 + 1) (fun x => g t x ^ 2 / u t x) :=
    (hg.pow 2).div (h.space t ht) fun x => (hp x).ne'
  have htime : DifferentiableAt ℝ (fun s => g s v ^ 2 / u s v) t :=
    (dg.pow 2).div (h.time t ht v) (hp v).ne'
  have he : (fun s x => g s x ^ 2 / u s x / u s x) = fun s x => q s x ^ 2 :=
    funext fun s => funext fun x => by rw [div_div, ← sq, ← div_pow]
  have hq : frameQuadratic (σ t v) (higherTheta (u t) (g t) v) =
      u t v ^ 2 * frameQuadratic (σ t v) (_root_.gradient (q t) v) := by
    rw [higherTheta_eq ((h.space t ht).differentiable (by simp))
      (hg.differentiable (by simp)) hp v]
    simp only [frameQuadratic, real_inner_smul_left, mul_pow, Finset.mul_sum, q]
  rw [h.higher_conjugate (g := fun s x => g s x ^ 2 / u s x) ht hts hp hsp htime,
    he, scoreOperator_square (g := q) hs hd, hq, h.higher_conjugate (g := g) ht hts hp hg dg]
  unfold q
  have := (hp v).ne'
  field_simp
  ring

end Flow

end Stage

end Landau

end FengWangKac
