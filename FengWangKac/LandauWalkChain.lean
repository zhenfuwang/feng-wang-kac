import FengWangKac.LandauWalkJet
import FengWangKac.OrderedInitialNorm

/-! # Spatial differentiation of variable, signed jumps -/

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
variable {H H' : (Velocity → ℝ) → Params → ℝ}

def atSpace (F : Params → E) (r : ℝ) (w x : Velocity) := F (r,w,x)

theorem atSpace_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Params → E} (hF : ContDiff ℝ ∞ F) (r : ℝ) (w : Velocity) :
    ContDiff ℝ ∞ (atSpace F r w) :=
  hF.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

def dx (i : Fin 3) (F : Params → ℝ) (θ : Params) :=
  D (basis i) (atSpace F θ.1 θ.2.1) θ.2.2

theorem dx_smooth (hF : ContDiff ℝ ∞ F) (i : Fin 3) : ContDiff ℝ ∞ (dx i F) := by
  suffices dx i F = D ((0:ℝ),(0:Velocity),basis i) F by rw [this]; exact smooth_D hF _
  funext ⟨r,w,x⟩
  have ha := (hasFDerivAt_const (𝕜 := ℝ) r x).prodMk
    ((hasFDerivAt_const w x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  change fderiv ℝ (F ∘ (fun y => (r,w,id y))) x (basis i) = _
  rw [((hF.differentiable (by simp) _).hasFDerivAt.comp x ha).fderiv]
  rfl

def jac (W : Field) (i j : Fin 3) (θ : Params) :=
  ⟪D ((0:Velocity),basis i) W θ.2, basis j⟫_ℝ

theorem jac_smooth (hW : ContDiff ℝ ∞ W) (i j : Fin 3) : ContDiff ℝ ∞ (jac W i j) :=
  ((smooth_D hW _).comp contDiff_snd).inner ℝ contDiff_const

theorem shift_D (hW : ContDiff ℝ ∞ W) (i : Fin 3) (r : ℝ) (w x : Velocity) :
    D (basis i) (shift W r w) x = basis i + r • D ((0:Velocity),basis i) W (w,x) := by
  have ha := (hasFDerivAt_const (𝕜 := ℝ) w x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have hb := ((hW.differentiable (by simp) _).hasFDerivAt.comp x ha).const_smul r
  have hc := (hasFDerivAt_id (𝕜 := ℝ) x).add hb
  change fderiv ℝ (id + r • (W ∘ (fun y => (w,id y)))) x (basis i) = _
  rw [hc.fderiv]
  rfl

theorem chain (hW : ContDiff ℝ ∞ W) (hf : ContDiff ℝ ∞ f) (i : Fin 3) (θ : Params) :
    dx i (f ∘ jump W) θ = D (basis i) f (jump W θ) +
      θ.1 * ∑ j, jac W i j θ * D (basis j) f (jump W θ) := by
  rcases θ with ⟨r,w,x⟩
  change fderiv ℝ (f ∘ shift W r w) x (basis i) = _
  rw [fderiv_comp x (hf.differentiable (by simp) _)
    ((shift_smooth hW r w).differentiable (by simp) _),ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (jump W (r,w,x)) (D (basis i) (shift W r w) x) = _
  rw [shift_D hW,map_add,map_smul,← OrderedInitial.expansion (D ((0:Velocity),basis i) W (w,x)),
    map_sum]
  simp only [map_smul,smul_eq_mul]
  rfl

end Walk

end Landau

end FengWangKac
