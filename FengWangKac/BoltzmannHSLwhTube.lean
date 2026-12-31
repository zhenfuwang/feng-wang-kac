import FengWangKac.BoltzmannHSLwgStep
import FengWangKac.DiagonalEnergyGradient
import FengWangKac.CollisionIntegrability

/-! # Smooth compact data and radial removal of pair coincidences -/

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

open Fisher
variable {x₀ y₀ u₁ u₂ : SphereFunction} {α : ℝ} {z₀ : Directions}

variable {Ψ : Velocity → ℝ} {X₀ Y₀ : Fin 3 → SphereFunction}

variable {B : Configuration n} {ρ : ℝ} {k : Fin 3}

/-- Smooth nonnegative test data for the shifted Fisher functional. -/
structure Core (F : Configuration n → ℝ) : Prop where
  regular : ContDiff ℝ 2 F
  compact : HasCompactSupport F
  pos : ∀ V, 0 ≤ F V

theorem Core.mem (hf : Core F) : MemLp F 2 volume :=
  hf.regular.continuous.memLp_of_hasCompactSupport hf.compact

def Core.state (hf : Core F) : State n := hf.mem.toLp F

theorem Core.ae (hf : Core F) : ⇑hf.state =ᵐ[volume] F := hf.mem.coeFn_toLp

theorem Core.integrable (hf : Core F) (ha : 0 < a) : Integrable (density a F) :=
  density_integrable hf.regular hf.compact hf.pos ha

theorem Core.derivative (hf : Core F) : Differentiable ℝ F :=
  hf.regular.differentiable (by norm_num)

theorem Core.response (hf : Core F) (hb : First b) (hh : 0 < h) (γ : ℝ)
    (hij : i ≠ j) (hw : Away i j F) :
    Core (response (fullStep b) h γ i j hf.regular.continuous) :=
  ⟨response_smooth (full_resolvent hb) hh γ hij hf.regular hw,
    response_support _ _ _ hij _ hf.compact,
    response_nonneg (full_resolvent hb) hh _ _ _ _ hf.pos⟩

open DiagonalEnergy

theorem Core.tube (hf : Core F) (i j : Fin n) (m : ℕ) : Core (factor i j m * F) :=
  ⟨((factor_smooth i j m).of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))).mul
      hf.regular,
    hf.compact.mul_left,
    fun V => mul_nonneg (factor_range i j m V).1 (hf.pos V)⟩

theorem tube_away (i j : Fin n) (m : ℕ) (F : Configuration n → ℝ) :
    Away i j (factor i j m * F) := by
  refine ⟨DiagonalEnergy.radius m,radius_pos m,fun V hV => ?_⟩
  rw [Pi.mul_apply,factor,bernsteinCutoff_one (radius_pos m) (show ‖V i-V j‖ ≤ _ from hV.le),
    sub_self,zero_mul]

theorem SymmetricPair.tube (he : SymmetricPair i j F) (m : ℕ) :
    SymmetricPair i j (factor i j m * F) := by
  intro V
  rw [Pi.mul_apply,Pi.mul_apply,he]
  simp only [factor,bernsteinCutoff,radialProfile,Function.comp_apply,Equiv.swap_apply_left,
    Equiv.swap_apply_right,norm_sub_rev (V j) (V i)]

theorem tube_gradient (hf : Core F) (i j : Fin n) (m : ℕ)
    (V : Configuration n) (hv : factor i j m V = 1) (ℓ : Fin n) :
    particleGradient (factor i j m * F) ℓ V = particleGradient F ℓ V := by
  have hm : IsLocalMax (factor i j m) V :=
    Eventually.of_forall fun W => (factor_range i j m W).2.trans_eq hv.symm
  have hd := (factor_smooth i j m).differentiable (by simp) V
  rw [particleGradient_mul hd (hf.derivative V),hv,one_smul,
    particleGradient_eq hd,hm.fderiv_eq_zero]
  simp

theorem tube_density_eventually (hf : Core F) (hij : i ≠ j) (a : ℝ) :
    ∀ᵐ V ∂volume, ∀ᶠ m in atTop, density a (factor i j m * F) V = density a F V := by
  filter_upwards [ae_velocities_ne hij] with V hV
  filter_upwards [factor_eventually_one hV] with m hm
  simp only [density,blockSum,tube_gradient hf i j m V hm,Pi.mul_apply,hm,one_mul]

end ParticleFI
end FengWangKac.Boltzmann
