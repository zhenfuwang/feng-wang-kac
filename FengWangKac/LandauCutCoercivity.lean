import FengWangKac.LandauCutTransverse

/-! # Uniform coercivity from the density on a single fixed ball -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

theorem radius_bound (he : ε ∈ Ioc (0:ℝ) 1) (hw : ‖w‖ ≤ 1) (x : Velocity) :
    radius ε (x-w) ≤ 3*bracket x := by
  have hx := bracket_ge_one x
  have hq : ‖x-w‖ ≤ 2*bracket x := by
    linarith [norm_le_bracket x,norm_sub_le x w]
  have hr := pow_le_pow_left₀ (norm_nonneg _) hq 2
  have hε := pow_le_pow_left₀ he.1.le he.2 2
  nlinarith [radius_sq ε (x-w)]

def ellipticity (c : ℝ) := size (1/4) * c / (3^3 * 4^2)

theorem ellipticity_pos (hc : 0 < c) : 0 < ellipticity c := by
  have := size_pos (by norm_num : 0 < (1/4:ℝ))
  unfold ellipticity
  positivity

theorem coercive (he : ε ∈ Ioc (0:ℝ) 1) (hf : Data R B f)
    (hc : 0 < c) (hl : ∀ y, ‖y‖ ≤ 1 → c ≤ f y) (x p : Velocity) :
    ellipticity c / bracket x^3 * ‖p‖^2 ≤ bilinear ε f x p p := by
  obtain ⟨y,hy⟩ := transverse_ball x p
  have hh := bracket_pos x
  have hi := bilinear_int he.1 hf.support hf.smooth.continuous x p p
  have hp (w) : 0 ≤ kernel ε p p (x-w) * f w := by
    rw [kernel_diag]
    exact mul_nonneg (mul_nonneg (scalar_pos he.1 _).le (sq_nonneg _)) (hf.nonneg w)
  have hb : volume.real (closedBall y (1/4)) = size (1/4) := by
    simp only [size,domain,Measure.real,EuclideanSpace.volume_closedBall_fin_three]
  let A := ((3*bracket x)^3)⁻¹ * (‖p‖/4)^2 * c
  calc
    _ = volume.real (closedBall y (1/4)) * A := by
      rw [hb]
      unfold ellipticity A
      field_simp
    _ = ∫ _w in closedBall y (1/4), A := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ w in closedBall y (1/4), kernel ε p p (x-w) * f w := by
      refine setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
        hi.integrableOn measurableSet_closedBall ?_
      intro w hw
      obtain ⟨h₁,h₂⟩ := hy w hw
      have hd := radius_pos he.1 (x-w)
      rw [kernel_diag,scalar]
      unfold A
      gcongr
      · exact radius_bound he h₁ x
      · exact hl _ h₁
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ hp)

end Cut

end Landau

end FengWangKac
