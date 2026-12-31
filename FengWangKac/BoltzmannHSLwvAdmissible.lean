import FengWangKac.BoltzmannHSLwuDefs
import FengWangKac.BoltzmannHSLlMix

/-! # Compact smooth perturbations of a positive thermal density -/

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

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n} {φ ψ : ℕ → ℕ}
variable {U : ∀ k, ℝ → Configuration k → ℝ}

open Continuation.Viscosity Sums

variable {A₁ : ∀ k, Configuration k → ℝ}

open Appendix Fisher Fisher.LocalCap
variable {f₁ g₁ j₁ d₁ : Velocity → ℝ}

theorem thermal_input :
    Datum (thermal 1 0) (thermalScale 1) (1/(2*1)) (2*(1/(2*1))) :=
  Continuation.Damping.thermal_datum one_pos

theorem compact_datum (hf : Datum f₀ C₀ a L) (hg : PositiveDensity g₁)
    (hs : ContDiff ℝ 2 g₁) (hδ : 0 < δ)
    (hk : HasCompactSupport (fun v => g₁ v - δ * f₀ v)) :
    ∃ C L, Datum g₁ C a L := by
  let B := fun v => log δ + logDensity f₀ v
  let H := fun v => logDensity g₁ v - B v
  have hb : ContDiff ℝ 2 B := contDiff_const.add hf.logarithm
  have hsg : ContDiff ℝ 2 (logDensity g₁) := hs.log fun v => (hg.pos v).ne'
  have hd : ContDiff ℝ 2 H := (hs.log fun v => (hg.pos v).ne').sub hb
  have hc : HasCompactSupport H := by
    refine hk.mono (fun v hv => ?_)
    simp only [Function.mem_support,H,B,logDensity,ne_eq,sub_eq_zero] at hv ⊢
    intro hv'
    exact hv (hv' ▸ Real.log_mul hδ.ne' (hf.density.pos v).ne')
  obtain ⟨M,hm⟩ := test_bound hd hc
  have ha := hf.amplitude
  have hder : fderiv ℝ H = fun v => fderiv ℝ (logDensity g₁) v -
      fderiv ℝ (logDensity f₀) v := by
    funext v
    unfold H
    rw [fderiv_fun_sub (hsg.differentiable (by simp) v) (hb.differentiable (by simp) v)]
    unfold B
    rw [fderiv_const_add]
  refine ⟨exp M * (δ*C₀),M+L,hg,hs,by positivity,hf.decay,add_nonneg hm.nonneg hf.nonneg,?_,?_,?_⟩
  · intro v
    have he : exp (H v) * (δ*f₀ v) = g₁ v := by
      rw [show H v = log (g₁ v) - log (δ*f₀ v) from by
        rw [log_mul hδ.ne' (hf.density.pos v).ne']; rfl,exp_sub,exp_log (hg.pos _),
        exp_log (mul_pos hδ (hf.density.pos _))]
      exact div_mul_cancel₀ _ (mul_pos hδ (hf.density.pos _)).ne'
    rw [← he]
    refine (mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hm.value v)))
      (mul_le_mul_of_nonneg_left (hf.upper v) hδ.le)
      (mul_pos hδ (hf.density.pos _)).le (exp_pos _).le).trans_eq ?_
    unfold bell
    ring
  · intro v
    rw [add_mul]
    have hv := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (logDensity g₁) v)
      (fderiv ℝ (logDensity f₀) v) 0
    rw [sub_zero,sub_zero,← congrFun hder v] at hv
    exact hv.trans (add_le_add ((hm.first v).trans (le_mul_of_one_le_right hm.nonneg
      (bracket_ge_one _))) (hf.first _))
  intro v
  have hx := hm.second v
  rw [hder,fderiv_fun_sub ((hsg.fderiv_right
    (m := 1) (by norm_num)).differentiable le_rfl v)
    ((hf.logarithm.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl v)] at hx
  rw [add_mul]
  have hv := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (fderiv ℝ (logDensity g₁)) v)
    (fderiv ℝ (fderiv ℝ (logDensity f₀)) v) 0
  rw [sub_zero,sub_zero] at hv
  exact hv.trans (add_le_add (hx.trans (le_mul_of_one_le_right hm.nonneg
    (by rw [bracket_sq]; exact le_add_of_nonneg_right (sq_nonneg _)))) (hf.second _))

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
