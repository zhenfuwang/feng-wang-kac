import FengWangKac.BoltzmannHSUdAngle

/-! # Power-law damping of third differences for the full collision operator -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Continuation

def damping (c A : ℝ) (v : Velocity) (h δ M U : ℝ) :=
  floor c A v * (mass*U - 8192*(h/δ)*(M*h^2)*polynomialMass)

theorem cube_half (x y z : Velocity) (f : Velocity → ℝ) (v : Velocity) :
    2 * cube x y z (fun w => (1/2:ℝ)*f w) v = cube x y z f v := by
  simp only [cube,inc]
  ring

theorem angle_bound (hf : Data f M C a) (ht : TwoGaussians f c B r A)
    (m : Mesh x y z h) (hm : ∀ w, cube x y z f w ≤ cube x y z f v)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hν : ν₀ ∈ Ioo (0:ℝ) 2) (hδ : 2*h ≤ δ) :
    2 * cube x y z (fun w => (1/2:ℝ)*Decay.angularDrift γ f w s) v ≤
      (price γ*M^2*h^(2-ν₀/2))*angular ν₀ s -
        (band δ).indicator (fun _ => damping c A v h δ M (cube x y z f v)) s := by
  rw [cube_half x y z (fun w => Decay.angularDrift γ f w s),le_sub_iff_add_le]
  refine (add_le_add le_rfl ?_).trans
    ((radial_bound hf m hm hγ hs).trans (error_bound hν m.scale hs M γ))
  by_cases hi : s ∈ band δ
  · rw [indicator_of_mem hi]
    exact loss_lower hf ht m hm hγ hs hδ hi.1.le
  rw [indicator_of_notMem hi]
  exact integral_nonneg (loss_nonneg hf.background.nonneg hm s)

def angularPrice (b : Angular) (ν₀ γ M : ℝ) :=
  price γ*M^2*(∫ s, angular ν₀ s ∂angleMeasure b)

theorem angularPrice_nonneg (hb : b.Folded) (ν₀ γ M : ℝ) :
    0 ≤ angularPrice b ν₀ γ M := by
  refine mul_nonneg (mul_nonneg (price_nonneg _) (sq_nonneg _)) (integral_nonneg_of_ae ?_)
  filter_upwards [angleMeasure_range hb] with s hs
  have := hs.1
  unfold angular
  positivity

theorem collision_bound (hf : Data f M C a) (ht : TwoGaussians f c B r A)
    (m : Mesh x y z h) (hm : ∀ w, cube x y z f w ≤ cube x y z f v)
    (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hδ : 2*h ≤ δ) (he : 2*δ ≤ π/2) :
    2*cube x y z (Decay.collision (full b γ) f f) v ≤
      angularPrice b ν₀ γ M*h^(2-ν₀/2) -
        (angleMeasure b).real (band δ)*damping c A v h δ M (cube x y z f v) := by
  have hi := through_cube (through_angle hf.second hγ hb.folded) x y z
  have hh := m.scale.1
  have ht₁ := (band_measure hb (show 0 < δ by linarith) he).1
  have hh' := (integrableOn_const (C := damping c A v h δ M (cube x y z f v)) ht₁).integrable_indicator
    (show MeasurableSet (band δ) from measurableSet_Ioc)
  have hu := (angular_int hb).const_mul (price γ*M^2*h^(2-ν₀/2))
  have hx := integral_mono_ae ((hi.int v).const_mul 2) (hu.sub' hh')
    ((angleMeasure_range hb.folded).mono fun _ hs =>
      angle_bound hf ht m hm hγ hs hb.exponent hδ)
  rw [integral_const_mul,integral_sub hu hh',integral_const_mul,
    integral_indicator (show MeasurableSet (band δ) from measurableSet_Ioc),setIntegral_const,
    smul_eq_mul] at hx
  rw [hi.eq]
  exact hx.trans_eq (by unfold angularPrice; ring)

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
