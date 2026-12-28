import FengWangKac.LandauWalkBalance
import FengWangKac.LandauWalkCompact
import FengWangKac.LandauWalkLinearity

/-! # Quadratic growth of full jets under spatially varying symmetric jumps -/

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
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}

theorem local_word (he : f =ᶠ[𝓝 x] g) (I : Word) :
    partialD I f =ᶠ[𝓝 x] partialD I g := by
  induction I with
  | nil => exact he
  | cons i I ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih] with y hy
    change partialD I f =ᶠ[𝓝 y] partialD I g at hy
    exact congrArg (fun L : Velocity →L[ℝ] ℝ => L (basis i)) hy.fderiv_eq

theorem local_bundle (he : f =ᶠ[𝓝 x] g) (n : ℕ) :
    bundle n f x = bundle n g x := by
  ext I
  exact (local_word he I.val).eq_of_nhds

def Stationary (W : Field) (R : ℝ) : Prop := ∀ w x, R < ‖x‖ → W (w,x) = 0

theorem fixed (he : Stationary W R) (hx : R < ‖x‖) (f : Velocity → ℝ) (r : ℝ)
    (w : Velocity) : centered W f r w x = f x := by
  simp only [centered,shift,jump,he w x hx,smul_zero,add_zero]
  ring

/-- No positive lower bound on the jump amplitude is needed. -/
theorem stability (hW : ContDiff ℝ ∞ W) (he : Stationary W R) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Velocity → ℝ) (M : ℝ), ContDiff ℝ ∞ f →
      (∀ y, ‖bundle n f y‖ ≤ M) → ∀ r w x, |r| ≤ 1 → ‖w‖ ≤ R →
      ‖bundle n (centered W f r w) x‖ ≤ (1+C*r^2)*M := by
  obtain ⟨A,hA,ha⟩ := pullback hW n
  obtain ⟨C,hC,hb⟩ := compact_control hA R
  refine ⟨(C^2+2*C)/2,by positivity,?_⟩
  intro f M hf hm r w x hr hw
  by_cases hx : ‖x‖ ≤ R
  · obtain ⟨hp,hd⟩ := hb r w x hr hw hx
    rw [centered_bundle hW hf,ha f hf,ha f hf,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)]
    refine (mul_le_mul_of_nonneg_left (balanced _ _ _ _ (hm (jump W (r,w,x)))
      (hm (jump W (-r,w,x))) hp hd) (by norm_num : 0 ≤ (2:ℝ)⁻¹)).trans ?_
    exact le_of_eq (by ring)
  have ht : centered W f r w =ᶠ[𝓝 x] f := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hx))] with y hy
    exact fixed he hy f r w
  rw [local_bundle ht]
  exact (hm x).trans (le_mul_of_one_le_left ((norm_nonneg _).trans (hm x))
    (le_add_of_nonneg_right (by positivity)))

end Walk

end Landau

end FengWangKac
