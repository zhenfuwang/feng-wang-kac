import FengWangKac.BoltzmannHessianSupport
import FengWangKac.BoltzmannFisherTransfer

/-! # Simultaneous translations of the two particles in a cutoff collision -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open Appendix
open Appendix.Regularized Appendix.Regularized.Transport

variable {v w ξ η : Velocity} {f g : Velocity → ℝ}
variable {A B C D K L M R T a c p r t s δ ε ρ τ γ θ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {q q' : Pair} {x : Event} {i : Fin 3}
variable {E : Axes} {h : coeff} {ℓ : Covector} {e : Velocity → Axes} {k : Velocity → coeff}

/-- The supporting expression evaluated on a simultaneous translation of a
two-particle product, divided by the value of the product. -/
def centerEval (p : ℝ) (E : Axes) (h : coeff) (ℓ : Covector)
    (f : Velocity → ℝ) (q : Pair) :=
  ∑ i, (p * h i ^ (p-1) *
    (2*ℓ (E i)*pairSlope f q.1 q.2 (E i) (E i) - ℓ (E i)^2 -
      pairBend f q.1 q.2 (E i) (E i) (E i) (E i)) -
    (p-1)*h i^p)

/-- The frame, coefficients and score are all evaluated at the first incoming
velocity and kept fixed when the product is differentiated. -/
def centerEvent (p : ℝ) (e : Velocity → Axes) (k : Velocity → coeff)
    (f : Velocity → ℝ) (x : Event) :=
  let v := (before x).1
  product f f (after x) *
    centerEval p (e v) (k v) (Appendix.Regularized.slope f v) f (after x) -
  product f f (before x) *
    centerEval p (e v) (k v) (Appendix.Regularized.slope f v) f (before x)

theorem observation_translate (ξ : Velocity) : observation (translate ξ) = ξ := rfl

theorem incoming_translate (ξ : Velocity) : Transport.incoming (translate ξ) = ξ := by
  rw [Transport.incoming_eq,translate]
  simp

theorem fired_translate (θ : ℝ) (ξ : Velocity) : fired θ (translate ξ) = ξ := by
  simp only [fired,Transport.impulse,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    observation_eq,longitudinal_eq,lateral_eq,translate,smul_zero,add_zero]

theorem returned_translate (θ : ℝ) (ξ : Velocity) : returned θ (translate ξ) = ξ := by
  rw [returned,ContinuousLinearMap.sub_apply,incoming_translate]
  simp only [Transport.impulse,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    longitudinal_eq,lateral_eq,translate,smul_zero,add_zero,sub_zero]

theorem center_first (hf : Datum f C a L) (v ξ : Velocity) (hx : 0 < X.1) (θ : ℝ) :
    let u := after (hit v X θ)
    let w := before (hit v X θ)
    fixed (scattering f θ) ξ (node v X) =
      product f f u * pairSlope f u.1 u.2 ξ ξ -
      product f f w * pairSlope f w.1 w.2 ξ ξ := by
  have hd (P Q : Projection) := (rayProduct_smooth hf.smooth P Q).differentiable (by norm_num)
  have h₁ := hf.smooth.differentiable (by norm_num)
  dsimp only
  rw [hit_after _ hx,hit_before,fixed,scattering,baseline,field_sub (hd _ _) (hd _ _),
    Pi.sub_apply,ContinuousLinearMap.sub_apply,relative_first h₁ hf.density.pos,
    relative_first h₁ hf.density.pos]
  simp only [rayProduct,fired_at,returned_at,observation_at,incoming_at,
    fired_translate,returned_translate,incoming_translate,product,observation_translate]

theorem center_second (hf : Datum f C a L) (v ξ : Velocity) (hx : 0 < X.1) (θ : ℝ) :
    let u := after (hit v X θ)
    let w := before (hit v X θ)
    fixed (fixed (scattering f θ) ξ) ξ (node v X) =
      product f f u * pairBend f u.1 u.2 ξ ξ ξ ξ -
      product f f w * pairBend f w.1 w.2 ξ ξ ξ ξ := by
  have he := rayProduct_smooth hf.smooth
  dsimp only
  rw [hit_after _ hx,hit_before,fixed,fixed_derivative (scattering_smooth hf.smooth θ),
    scattering,baseline,field_sub_second (he _ _) (he _ _),Pi.sub_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,
    relative_second hf.smooth hf.density.pos,relative_second hf.smooth hf.density.pos]
  simp only [rayProduct,fired_at,returned_at,observation_at,incoming_at,
    fired_translate,returned_translate,incoming_translate,product,observation_translate]

end Fisher.Hessian
end FengWangKac.Boltzmann
