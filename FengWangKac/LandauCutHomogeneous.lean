import FengWangKac.LandauCutEntry

/-! # Homogeneity of each regularized kernel derivative under joint dilation -/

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

theorem dilation_derivative (hg : ContDiff ℝ ∞ g) (c : ℝ) (i : Fin 3) :
    D (basis i) (fun x => g (c • x)) = fun x => c * D (basis i) g (c • x) := by
  funext x
  have h := (hg.differentiable (by simp) _).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c)
  change fderiv ℝ (g ∘ (c • (id : Velocity → Velocity))) x (basis i) = _
  rw [h.fderiv]
  simp [D]

theorem dilation_word (hg : ContDiff ℝ ∞ g) (c : ℝ) (I : Word) :
    partialD I (fun x => g (c • x)) =
      fun x => c^I.length * partialD I g (c • x) := by
  induction I with
  | nil => simp
  | cons i I ih =>
    have hd := smooth hg I
    have hs : ContDiff ℝ ∞ (fun x => partialD I g (c • x)) :=
      hd.comp (contDiff_const.smul contDiff_id)
    rw [cons,ih]
    change partialD [i] (fun x => _ * partialD I g (c • x)) = _
    rw [scale_word hs]
    simp only [cons,nil,dilation_derivative hd,List.length_cons,pow_succ,mul_assoc]

theorem radius_scale (hc : 0 < c) (ε : ℝ) (x : Velocity) :
    radius ε (c • x) = c * radius (ε/c) x := by
  have h : 0 ≤ radius ε (c • x) := sqrt_nonneg _
  have h' : 0 ≤ radius (ε/c) x := sqrt_nonneg _
  apply (sq_eq_sq₀ h (mul_nonneg hc.le h')).mp
  rw [mul_pow,radius_sq,radius_sq,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  field_simp

theorem kernel_scale (hc : 0 < c) (ε : ℝ) (p q : Velocity) :
    (fun z => kernel ε p q (c • z)) = fun z => c⁻¹ * kernel (ε/c) p q z := by
  funext z
  rw [kernel,kernel,scalar,scalar,radius_scale hc,mul_pow,mul_inv_rev]
  simp only [map_smul,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right]
  field_simp

theorem kernel_word_scale (he : 0 < ε) (hc : 0 < c) (p q z : Velocity) (I : Word) :
    c^(I.length+1) * partialD I (kernel ε p q) (c • z) =
      partialD I (kernel (ε/c) p q) z := by
  have h := congrArg (partialD I) (kernel_scale hc ε p q)
  rw [dilation_word (kernel_smooth he _ _),scale_word
    (kernel_smooth (div_pos he hc) p q)] at h
  have h' := congrFun h z
  dsimp only at h'
  rw [pow_succ,mul_comm _ c,mul_assoc,h',mul_inv_cancel_left₀ hc.ne']

end Cut

end Landau

end FengWangKac
