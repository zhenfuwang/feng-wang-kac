import FengWangKac.BernsteinQuotient

/-!
# The squared quotient for higher derivatives

For a classical positive solution, multiplication by the density
conjugates the score operator to the linear equation with reaction
coefficient 8π f. Applying this twice gives the exact identity in
Lemma 2.8 before estimating any derivative commutators.
-/

noncomputable section
open Real Filter
open scoped ContDiff InnerProductSpace Topology

namespace FengWangKac

/-- The parabolic operator with the reaction coefficient frozen at the point. -/
def higherOperator (S : DiffusionFrame) (b : ℝ) (g : ℝ → Velocity → ℝ)
    (t : ℝ) (v : Velocity) :=
  deriv (fun s => g s v) t - frameLaplacian S (g t) v - b * g t v

/-- The weighted gradient of g/f in Lemma 2.8. -/
def higherTheta (f g : Velocity → ℝ) (v : Velocity) :=
  gradient g v - g v • logGradient f v

variable {u g : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
  {v : Velocity} {t : ℝ}

private theorem grad_density {f : Velocity → ℝ} (hf : DifferentiableAt ℝ f v) (hp : 0 < f v) :
    gradient f v = f v • logGradient f v := by
  unfold logGradient logDensity gradient
  rw [fderiv.log hf hp.ne', map_smulₛₗ]
  simp [hp.ne']

theorem higherTheta_eq {f h : Velocity → ℝ}
    (hf : Differentiable ℝ f) (hh : Differentiable ℝ h) (hp : ∀ x, 0 < f x) (x : Velocity) :
    higherTheta f h x = f x • gradient (fun y => h y / f y) x := by
  have he : (fun y => f y * (h y / f y)) = h := funext fun y => mul_div_cancel₀ _ (hp y).ne'
  have hd : DifferentiableAt ℝ (fun y => h y / f y) x := by
    simp only [div_eq_mul_inv]
    exact (hh x).mul ((hf x).inv (hp x).ne')
  have hgrad := velocity_gradient_mul (hf x) hd
  rw [he, grad_density (hf x) (hp x), smul_smul, div_mul_cancel₀ _ (hp x).ne'] at hgrad
  exact sub_eq_iff_eq_add.mpr hgrad

theorem scoreOperator_square (hg : ContDiff ℝ (1 + 1) (g t))
    (dg : DifferentiableAt ℝ (fun s => g s v) t) (S : DiffusionFrame) (p : Velocity) :
    scoreOperator S p (fun s x => g s x ^ 2) t v =
      2 * g t v * scoreOperator S p g t v - 2 * frameQuadratic S (gradient (g t) v) := by
  have h := scoreOperator_mul (f := g) (g := g) hg hg dg dg S p
  rw [frameBilinear_self] at h
  simp only [sq]
  rw [h]
  ring

namespace IsClassicalLandauSolution

/-- Multiplication by the solution transfers the differentiated quotient
to the equation with reaction term. -/
theorem higher_product (h : IsClassicalLandauSolution u σ) (ht : 0 < t) (hp : 0 < u t v)
    (hg : ContDiff ℝ (1 + 1) (g t)) (dg : DifferentiableAt ℝ (fun s => g s v) t) :
    higherOperator (σ t v) (8 * π * u t v) (fun s x => u s x * g s x) t v =
      u t v * scoreOperator (σ t v) (logGradient (u t) v) g t v := by
  have h1 := h.space t ht
  have h2 := h.time t ht v
  have hb : frameBilinear (σ t v) (gradient (u t) v) (gradient (g t) v) =
      u t v * frameBilinear (σ t v) (logGradient (u t) v) (gradient (g t) v) := by
    rw [grad_density (h1.differentiable (by simp) v) hp]
    simp only [frameBilinear, real_inner_smul_left, Finset.mul_sum, mul_assoc]
  unfold higherOperator scoreOperator
  rw [deriv_fun_mul h2 dg, frameLaplacian_mul h1 hg, hb, h.equation t ht]
  ring

theorem higher_conjugate (h : IsClassicalLandauSolution u σ) (ht : 0 < t)
    (hp : ∀ x, 0 < u t x)
    (hg : ContDiff ℝ (1 + 1) (g t)) (dg : DifferentiableAt ℝ (fun s => g s v) t) :
    higherOperator (σ t v) (8 * π * u t v) g t v =
      u t v * scoreOperator (σ t v) (logGradient (u t) v)
        (fun s x => g s x / u s x) t v := by
  have hsp := hg.div (h.space t ht) fun x => (hp x).ne'
  have htime := dg.div (h.time t ht v) (hp v).ne'
  have hh := h.higher_product (g := fun s x => g s x / u s x) ht (hp v) hsp htime
  have hs : (fun x => u t x * (g t x / u t x)) = g t :=
    funext fun x => mul_div_cancel₀ _ (hp x).ne'
  have hh' : (fun s => u s v * (g s v / u s v)) =ᶠ[𝓝 t] fun s => g s v := by
    filter_upwards [(h.time t ht v).continuousAt.eventually_ne (hp v).ne'] with s hs'
    exact mul_div_cancel₀ _ hs'
  simp only [higherOperator, hs, hh'.deriv_eq, mul_div_cancel₀ _ (hp v).ne'] at hh
  exact hh

/-- The exact identity for a single ordered derivative, valid also for a
general test g with two spatial derivatives and one time derivative. -/
theorem higher_quotient (h : IsClassicalLandauSolution u σ) (ht : 0 < t)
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
      u t v ^ 2 * frameQuadratic (σ t v) (gradient (q t) v) := by
    rw [higherTheta_eq ((h.space t ht).differentiable (by simp))
      (hg.differentiable (by simp)) hp v]
    simp only [frameQuadratic, real_inner_smul_left, mul_pow, Finset.mul_sum, q]
  rw [h.higher_conjugate (g := fun s x => g s x ^ 2 / u s x) ht hp hsp htime,
    he, scoreOperator_square (g := q) hs hd, hq, h.higher_conjugate (g := g) ht hp hg dg]
  unfold q
  have := (hp v).ne'
  field_simp
  ring

end IsClassicalLandauSolution
end FengWangKac
