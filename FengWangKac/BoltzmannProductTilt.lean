import FengWangKac.BoltzmannTilt

/-! # Uniform estimate for a product tilt at a fixed sign configuration -/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped InnerProductSpace Topology ENNReal

namespace FengWangKac.Boltzmann.Sums
open Sharp.Rosenthal Sharp.Ghost

variable {n N : ℕ} {A B C D a b c d s t r p q : ℝ}
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
variable {G : Set (Fin n → α)} {H : α × α → ℝ} {g : α → ℝ}

def tiltRate (N : ℕ) (b a A : ℝ) := b*(A/a) + N*b^2*curvature a A

theorem ExpWeight.product_tilt (h : ExpWeight μ g a A) (x : Mask n)
    (hb : 0 ≤ b) (hc : b*n ≤ a/2) :
    Integrable (tiltExp g b x) (law μ n) ∧
    (∫ X, tiltExp g b x X ∂law μ n) ≤ exp (tiltRate n b a A * spin x ^ 2) := by
  let t := fun i => b*spin x*sign i x
  have ht (i) : |t i| ≤ a/2 := by
    unfold t
    rw [abs_mul,abs_mul,sign_abs,abs_of_nonneg hb,mul_one]
    exact (mul_le_mul_of_nonneg_left (abs_spin x) hb).trans hc
  have hi (i) : Integrable (fun y => exp (t i*g y)) μ :=
    h.tilt_finite ((le_abs_self _).trans ((ht i).trans (half_le_self h.pos.le)))
  have he : tiltExp g b x = fun X => ∏ i, exp (t i * g (X i)) :=
    funext (tiltExp_eq g b x)
  rw [he]
  refine ⟨Integrable.fintype_prod (μ := fun _ => μ) (f := fun i y => exp (t i * g y)) hi,?_⟩
  rw [law,integral_fintype_prod_eq_prod (fun i y => exp (t i*g y))]
  refine (prod_le_prod (fun i _ => integral_nonneg fun _ => (exp_pos _).le)
    (fun i _ => h.tilt_bound (ht i))).trans ?_
  rw [← exp_sum,exp_le_exp,tiltRate]
  unfold t
  rw [tilt_sum]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left h.mean hb) le_rfl) (sq_nonneg _)

def doubleTilt (g : α → ℝ) (b : ℝ) (x : Mask n) (z : Copies n α) :=
  tiltExp g b x z.1 * tiltExp g b x z.2

theorem ExpWeight.double_tilt (h : ExpWeight μ g a A) (x : Mask n)
    (hb : 0 ≤ b) (hc : b*n ≤ a/2) :
    Integrable (doubleTilt g b x) (doubleLaw μ n) ∧
    (∫ z, doubleTilt g b x z ∂doubleLaw μ n) ≤ exp (2*tiltRate n b a A * spin x ^ 2) := by
  obtain ⟨hi,he⟩ := h.product_tilt x hb hc
  refine ⟨hi.mul_prod hi,?_⟩
  unfold doubleTilt doubleLaw
  rw [integral_prod_mul,← sq, mul_assoc, two_mul,exp_add,← sq]
  exact pow_le_pow_left₀ (integral_nonneg (fun _ => (exp_pos _).le)) he 2

end FengWangKac.Boltzmann.Sums
