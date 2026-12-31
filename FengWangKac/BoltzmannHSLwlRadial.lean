import FengWangKac.BoltzmannHSLwkParticles
import FengWangKac.SharpLowerHardy

/-! # Particle Hardy tests around moving centers -/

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

variable {U : Configuration n → Velocity}

open FisherHardy

def Independent (i : Fin n) (U : Configuration n → Velocity) :=
  ∀ (V : Configuration n) (v : Velocity), U (Function.update V i v) = U V

def radial (U : Configuration n → Velocity) (i : Fin n) (m : ℕ) (V : Configuration n) :=
  field (scale m) (U V) (V i)

def probe (U : Configuration n → Velocity) (i : Fin n) (m : ℕ) (V : Configuration n) :=
  taper n m V • radial U i m V

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

theorem radial_regular (hu : ContDiff ℝ 1 U) (i : Fin n) (m : ℕ) :
    ContDiff ℝ 1 (radial U i m) := by
  have hd := (contDiff_apply ℝ Velocity i (n := 1)).sub hu
  have hs := scale_pos m
  exact (((hd.norm_sq ℝ).add contDiff_const).inv (fun _ => by positivity)).smul hd

theorem probe_regular (hu : ContDiff ℝ 1 U) (i : Fin n) (m : ℕ) :
    ContDiff ℝ 1 (probe U i m) ∧ HasCompactSupport (probe U i m) :=
  ⟨((taper_regular n m).of_le (by norm_num)).smul (radial_regular hu i m),by
    refine HasCompactSupport.of_support_subset_isCompact
      (show IsCompact (tsupport (taper n m)) from taper_compact n m) ?_
    intro V hV
    apply subset_tsupport
    intro hz
    exact hV (by simp [probe,hz])⟩

theorem radial_divergence (he : Independent i U) (m : ℕ) (V : Configuration n) :
    ‖radial U i m V‖^2 ≤ particleDivergence (radial U i m) i V := by
  have h : particleDivergence (radial U i m) i V =
      velocityDivergence (field (scale m) (U V)) (V i) := by
    simp only [particleDivergence,particleGradient,radial,he V,
      Function.update_self,velocityDivergence]
  rw [h]
  exact (norm_field_sq (scale_pos m) _ _).trans (divergence_lower (scale_pos m) _ _)

theorem taper_gradient_bound (i : Fin n) :
    ∃ B ≥ (0:ℝ), ∀ m V, ‖particleGradient (taper n m) i V‖ ≤ scale m * B := by
  have hf : ContDiff ℝ 2 (bump n) := (bump n).contDiff
  have hd := hf.differentiable (by norm_num)
  obtain ⟨B,hb⟩ := (compact_particleGradient hd (bump n).hasCompactSupport i).exists_bound_of_continuous
    (block_continuous hf i)
  refine ⟨B,(norm_nonneg _).trans (hb 0),fun m V => ?_⟩
  unfold taper
  rw [gradient_dilate hd,norm_smul,Real.norm_of_nonneg (scale_pos m).le]
  exact mul_le_mul_of_nonneg_left (hb _) (scale_pos m).le

theorem probe_bound (hu : ContDiff ℝ 1 U) (he : Independent i U) :
    ∃ B ≥ (0:ℝ), ∀ m V, ‖probe U i m V‖^2 ≤
      particleDivergence (probe U i m) i V + B*√(scale m) := by
  obtain ⟨B,hB,hb⟩ := taper_gradient_bound i
  refine ⟨B,hB,fun m V => ?_⟩
  have hs := scale_pos m
  have ht := taper_range m V
  have hu' : scale m * ‖radial U i m V‖ ≤ √(scale m) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow]
    have h : ‖radial U i m V‖^2 ≤ (scale m)⁻¹ :=
      (norm_field_sq hs _ _).trans (radius_le hs _ _)
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq ?_
    field_simp
  have hx : -⟪particleGradient (taper n m) i V,radial U i m V⟫_ℝ ≤ B*√(scale m) := by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right (hb m V) (norm_nonneg _)).trans ?_))
    rw [mul_comm (scale m),mul_assoc]
    exact mul_le_mul_of_nonneg_left hu' hB
  have h₁ := mul_le_mul (show taper n m V ^ 2 ≤ taper n m V by
      rw [sq]; exact mul_le_of_le_one_right ht.1 ht.2)
    (radial_divergence he m V) (sq_nonneg _) ht.1
  unfold probe
  rw [particleDivergence_smul ((taper_regular n m).differentiable (by norm_num) V)
    ((radial_regular hu i m).differentiable le_rfl V),norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  linarith only [h₁,hx]

theorem probe_limit (U : Configuration n → Velocity) (i : Fin n) (V : Configuration n) :
    Tendsto (fun m => ‖probe U i m V‖^2) atTop (𝓝 ((‖V i - U V‖^2)⁻¹)) := by
  by_cases hv : V i = U V
  · simp [probe,radial,field,hv]
  let x := V i - U V
  have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hv)
  have hl : Tendsto (fun m => ‖x‖^2 + scale m) atTop (𝓝 (‖x‖^2)) := by
    simpa only [add_zero,scale] using
      (tendsto_const_nhds (x := ‖x‖^2)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := ((hl.inv₀ (pow_ne_zero 2 hx)).smul (tendsto_const_nhds (x := x))).norm.pow 2
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (‖x‖^2)⁻¹),
    show ((‖x‖^2)⁻¹ * ‖x‖)^2 = (‖x‖^2)⁻¹ by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [taper_eventually V] with m hm
  rw [probe,hm,one_smul]
  rfl

end ParticleFI
end FengWangKac.Boltzmann
