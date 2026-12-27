import FengWangKac.BoltzmannSubsetGaussian

/-! # From a joint Laplace bound to sharp Gaussian moments for every subset -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

def JointTransform (ν : Measure (Configuration n)) (C B : ℝ) :=
  ∀ Ξ, Expected ν (laplaceTest Ξ) (C * exp (B*totalKinetic Ξ/2))

theorem gaussian_partial (hs : 0 < s) (hb : 2*B*s < 1) (I : Finset (Fin n)) :
    Expected (law ((thermal_density (by positivity : 0 < 2*s) 0).law : Measure Velocity) n)
      (fun Ξ => exp (B*totalKinetic (masked I Ξ)/2)) (gaussianFactor B s ^ I.card) := by
  let μ := ((thermal_density (by positivity : 0 < 2*s) 0).law : Measure Velocity)
  have he : (∫ Ξ, exp (B*totalKinetic (masked I Ξ)/2) ∂law μ n) =
      gaussianFactor B s ^ I.card := by
    simp only [mask_energy,partialEnergy,mul_sum,sum_div,exp_sum]
    rw [partial_product I (fun _ ξ => exp (B*‖ξ‖^2/2))]
    have he' : (∫ ξ, exp (B*‖ξ‖^2/2) ∂μ) = gaussianFactor B s := by
      have h : 2*(2*s)*(B/2) < 1 := by linarith only [hb]
      simp_rw [show ∀ ξ : Velocity, B*‖ξ‖^2/2 = B/2*‖ξ‖^2 by intro ξ; ring]
      unfold μ
      rw [thermal_energy (by positivity : 0 < 2*s) h,gaussianFactor,gaussianFactor,
        show 2*(2*s)*(B/2) = 2*B*s by ring]
    simp only [he',prod_const]
  exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (pow_pos (gaussianFactor_pos hb) _).ne'),he.le⟩

theorem JointTransform.energy [SFinite ν] (h : JointTransform ν C B) (hC : 0 ≤ C)
    (hs : 0 < s) (hb : 2*B*s < 1) (I : Finset (Fin n)) :
    Expected ν (fun V => exp (s*partialEnergy I V)) (C*gaussianFactor B s ^ I.card) := by
  have hm : Measurable (Function.uncurry (fun V Ξ => laplaceTest (masked I Ξ) V)) :=
    (laplace_joint.comp (((continuous_masked I).comp continuous_snd).prodMk
      continuous_fst)).measurable
  have hv := average_expected hm (fun _ _ => (exp_pos _).le)
    (fun Ξ => h (masked I Ξ)) ((gaussian_partial hs hb I).scale hC)
  simpa only [gaussian_mask hs] using hv

theorem gaussianFactor_pow (hb : 2*B*s < 1) (k : ℕ) :
    gaussianFactor B s ^ k = (1-2*B*s)^(-(3*(k:ℝ))/2) := by
  rw [gaussianFactor,← Real.rpow_mul_natCast (sub_pos.mpr hb).le]
  congr 1
  ring

end FengWangKac.Boltzmann
