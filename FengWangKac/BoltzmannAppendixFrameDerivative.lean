import FengWangKac.BoltzmannAppendixRayField

/-! # The angular divergence identity along each of the two plane rotations -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}

def turnNode (v : Velocity) (r : ℝ) (i : Bool) (t : ℝ) (F : Frame) : RayPoint :=
  (v,r • axisAt i F t,r • sideAt i F t)

def turnRate (r : ℝ) (i : Bool) (t : ℝ) (F : Frame) : RayPoint :=
  (0,r • tangentAt i F t,r • sideRate i F t)

theorem turn_derivative (v : Velocity) (r : ℝ) (i : Bool) (F : Frame) (t : ℝ) :
    HasDerivAt (fun s => turnNode v r i s F) (turnRate r i t F) t :=
  (hasDerivAt_const _ _).prodMk (((axis_derivative i F t).const_smul r).prodMk
    ((side_derivative i F t).const_smul r))

def angularCorrection (Φ : RayField) (v ξ : Velocity) (r : ℝ) (i : Bool) (F : Frame) :=
  -⟪ξ,ray F⟫_ℝ * Φ (node v (r,F)) +
    ⟪ξ,plane i F⟫_ℝ * fderiv ℝ Φ (node v (r,F)) (turnRate r i 0 F)

theorem angular_zero (hΦ : RegularField Φ) (v ξ : Velocity) (hr : 0 < r) (i : Bool) :
    (∫ F, angularCorrection Φ v ξ r i F ∂uniformFrame) = 0 := by
  have hx : Continuous (Function.uncurry (turnNode v r i)) :=
    continuous_const.prodMk ((continuous_const.smul (axisAt_continuous i)).prodMk
      (continuous_const.smul (sideAt_continuous i)))
  have hx' : Continuous (Function.uncurry (turnRate r i)) :=
    continuous_const.prodMk ((continuous_const.smul (tangentAt_continuous i)).prodMk
      (continuous_const.smul (sideRate_continuous i)))
  have hn (t : ℝ) (_ : t ∈ (univ : Set ℝ)) (F : Frame) :
      (turnNode v r i t F).2.1 ≠ 0 := by
    rw [← norm_ne_zero_iff,turnNode]
    simp only [norm_smul,axis_unit,mul_one,ne_eq,norm_eq_zero]
    exact hr.ne'
  have hh := field_average (X := turnNode v r i) (X' := turnRate r i)
    (W := fun t F => tangentAt i F t) (W' := fun t F => -axisAt i F t) hΦ
    (show (univ : Set ℝ) ∈ 𝓝 (0:ℝ) from univ_mem) hn hx hx'
    (tangentAt_continuous i) (axisAt_continuous i).neg
    (fun t _ F => turn_derivative _ _ _ _ t) (fun t _ F => auxiliary_derivative i F t) ξ
  have he (t : ℝ) :
      (∫ F, ⟪ξ,tangentAt i F t⟫_ℝ * Φ (turnNode v r i t F) ∂uniformFrame) =
        ∫ F, ⟪ξ,plane i F⟫_ℝ * Φ (node v (r,F)) ∂uniformFrame :=
    rotation_average i t (fun e w u => ⟪ξ,u⟫_ℝ * Φ (v,r • e,r • w))
  have h₀ (F : Frame) : turnNode v r i 0 F = node v (r,F) := by
    simp [turnNode,node]
  simp only [he,h₀,axisAt_zero,tangentAt_zero,inner_neg_right] at hh
  exact hh.unique (hasDerivAt_const _ _)

theorem field_continuous (hΦ : RegularField Φ) (v : Velocity) (hr : 0 < r) :
    Continuous (fun F : Frame => Φ (node v (r,F))) ∧
      Continuous (fun F : Frame => fderiv ℝ Φ (node v (r,F))) := by
  have hc : Continuous (fun F : Frame => node v (r,F)) :=
    (node_continuous v).comp (continuous_const.prodMk continuous_id)
  have hp (F : Frame) := hΦ _ (node_ne v (z₀ := (r,F)) hr)
  exact ⟨continuous_iff_continuousAt.mpr fun F => (hp F).continuousAt.comp
      (f := fun F : Frame => node v (r,F)) hc.continuousAt,
    continuous_iff_continuousAt.mpr fun F =>
      ((hp F).fderiv_right (m := 0) (by norm_num)).continuousAt.comp
        (f := fun F : Frame => node v (r,F)) hc.continuousAt⟩

theorem angular_int (hΦ : RegularField Φ) (v ξ : Velocity) (hr : 0 < r) (i : Bool) :
    Integrable (angularCorrection Φ v ξ r i) uniformFrame := by
  apply frame_integrable
  obtain ⟨he,hf⟩ := field_continuous hΦ v hr
  have hd : Continuous (fun F : Frame => turnRate r i 0 F) := by
    cases i <;> simp only [turnRate,tangentAt_zero,sideRate,axisAt_zero] <;>
      simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  exact (((continuous_const.inner (𝕜 := ℝ) ray_continuous).neg.mul he).add
    ((continuous_const.inner (𝕜 := ℝ) (plane_continuous i)).mul (hf.clm_apply hd)))

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
